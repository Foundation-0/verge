"""
Cross-library M3 factoring scanner for compiled Lean 4 libraries (M3 + DI-1).

Runs a generated Lean 4 metaprogram against one or more compiled Lake projects. The
metaprogram lives in an isolated temporary directory, imports the root modules from the
projects' `.lake/build/lib/lean` directories with their Lake dependency search paths. Lake may
update its configuration cache; the scanner builds sources only if requested. It looks for
repeated sub-proofs, extracts them as lemmas inside its own environment, lets the Lean kernel
re-check every rewritten proof and measures the change of an explicit node count.

Definitions (used under these names in the report, in tests/test_lean_motif_scanner.py and in
results/m3-motif-scanner):

  size(e)     number of distinct subexpressions of the kernel expression `e` after every
              `mdata` wrapper has been removed. Subexpressions are compared as Lean compares
              expressions (binder names and binder annotations are ignored). This is a count
              of kernel expression nodes, not a proof size in a propositional proof system.
              For a term without `mdata` it is the number `verge.lean_axiom_auditor` reports
              as `expr_dag_nodes`; with `mdata` it can be smaller (the auditor keeps two
              parents apart that differ only in an `mdata` wrapper below them).
  cost K      for a set of theorems, the sum of size(type) + size(value). For a library it is
              taken over the user-authored theorems: theorems of the target modules that
              have a source range (the separation used by `verge.lean_axiom_auditor`).
              The statement is charged because a new lemma has to be stated.
  instance    a proof subterm (a subterm whose type is a proposition) of a theorem's value,
              taken with the binders above it opened, i.e. with free variables. The same
              instance may be shared by several places of the proof; it counts once.
              A let-bound variable is opened like a lambda-bound one (only its type is kept).
              The report counts the instances of a motif under the name `occurrences`.
  motif       the closed term obtained from an instance by lambda-abstracting, in context
              order, exactly the free variables it depends on, closed under the dependencies
              of their types. Universe parameters are renamed in order of appearance.
              Two instances belong to the same motif iff the two closed terms are equal as
              Lean expressions (alpha-equivalence). The body of a proof lambda that uses the
              bound variable has the motif of the lambda itself and is not listed separately.
  extraction  for a motif `m` with instances in declarations T1..Tn: add a theorem
              `L : (type of m) := m` and replace every instance by `L` applied to the
              instance's variables. The statement of `L` is the beta-normal form of the type
              inferred for the leading instance (the earliest one in the order of the
              report), closed over the same variables.
  Delta_K     K before the extraction minus K after it, measured on the rewritten
              declarations plus the lemma. Only measured values are reported as results.
  DI-1 gate   for every rewritten declaration, axioms(new) is a subset of axioms(original);
              the axioms of the lemma are a subset of the union of the axioms of the
              declarations it was extracted from.
  status      present only on reports with no eligible theorems (k_before = 0, e.g. every
              target module excluded): "no_eligible_theorems", with k_after = 0, no motifs
              and delta_k_total = 0. Whenever k_before > 0 the report fails closed if
              k_after <= 0.
  tactic-noise diagnostic (opt-in, scan_motifs(flag_tactic_noise=True) / --flag-tactic-noise):
              every accepted motif additionally carries motif_head_constants (the sorted
              distinct kernel head constants of the motif and its statement),
              likely_kernel_tactic_noise and domain_head_ratio (exact rational p/q). The
              diagnostic is descriptive metadata only: scoring, selection and every existing
              field are unchanged, and reports produced without the flag are byte-identical
              to earlier versions.

Method. (1) Every theorem value is traversed once with binders opened. Subterms with fewer
than `min_tree_nodes` nodes (counted with repetition) are not entered. Every other proof
subterm is an instance. Instances whose shape hash is unique are not abstracted (the hash is
taken under the leading lambdas, treats all variables alike and ignores universe levels, so
equal motifs have equal hashes); the others are abstracted and grouped by motif.
(2) Groups with at least two instances are the candidates of a round; they are ranked by an
estimate (sum of the instance sizes minus the call sites minus the lemma). The estimate is a
heuristic and is used for the order only. (3) In rank order the extraction is carried out and
Delta_K is measured exactly; the highest-ranked candidate with Delta_K > 0 is handed to the kernel
(the lemma, then every rewritten declaration under a fresh name, with the original type)
and to the DI-1 gate and, if both pass, accepted. The scan is then repeated on the rewritten
library (lemmas included) until a round accepts nothing or a cap is reached. In the last round
every candidate has been measured. Every drop is counted in the report; groups with a single
instance are never candidates and can be measured by the optional audit.

All arithmetic is exact (int / Fraction); the report contains no floats.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile

from verge.exact import frac_str, require

JSON_MARKER = "VERGE_M3_MOTIF_JSON:"
SCHEMA_VERSION = "verge-m3-motif-v1"

DEFAULT_MIN_TREE_NODES = 2
DEFAULT_MAX_ROUNDS = 64
DEFAULT_MAX_MEASUREMENTS = 20000
DEFAULT_MAX_CANDIDATES_PER_ROUND = 5000

REJECTED_COLUMNS = [
    "round",
    "motif_uid",
    "occurrences",
    "hosts",
    "motif_leading_lambdas",
    "instance_nodes",
    "type_nodes",
    "value_nodes",
    "estimate",
    "measured_delta_k",
]

STOP_REASONS = frozenset(
    {
        "no_candidate_with_positive_measured_delta_k",
        "max_rounds",
        "max_measurements",
    }
)

# Negative controls: each one makes a gate reject every extraction it is applied to.
FAULT_INJECTIONS = {
    "lemma_axiom": 1,  # the lemma is proved from a fresh axiom: DI-1 has to reject
    "lemma_value": 2,  # the lemma's value is replaced by an ill-typed term: kernel has to reject
    "host_value": 3,  # the value of one rewritten declaration is replaced likewise
    # the lemma is proved from a fresh axiom that is counted as an original axiom of the first
    # rewritten declaration only: the lemma passes the union condition, the other rewritten
    # declarations inflate, so the per-declaration condition of DI-1 alone has to reject
    "lemma_axiom_one_host": 4,
}

_MODULE_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*")

_LEAN_SCAN_TEMPLATE = r"""import Lean
__IMPORTS__

open Lean Meta Elab Command

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace VergeM3MotifScan

def capMinTreeNodes : Nat := __MIN_TREE_NODES__
def capMaxRounds : Nat := __MAX_ROUNDS__
def capMaxMeasurements : Nat := __MAX_MEASUREMENTS__
def capMaxCandidates : Nat := __MAX_CANDIDATES__
def capAuditSingles : Nat := __AUDIT_SINGLES__
/-- 0 none, 1 lemma proved from a fresh axiom, 2 lemma value replaced, 3 one host value replaced. -/
def faultMode : Nat := __FAULT_MODE__
def libRoots : Array Name := #[__LIB_ROOTS__]
def excludedModules : Array Name := #[__EXCLUDED_MODULES__]
def excludedPrefixes : Array Name := #[__EXCLUDED_PREFIXES__]

partial def stripAllMData (e : Expr) : Expr :=
  if (e.find? Expr.isMData).isNone then e
  else e.replace fun
    | .mdata _ b => some (stripAllMData b)
    | _ => none

partial def dagVisit (e : Expr) (seen : Std.HashSet Expr) : Std.HashSet Expr :=
  if seen.contains e then seen
  else
    let seen := seen.insert e
    match e with
    | .app f a => dagVisit a (dagVisit f seen)
    | .lam _ t b _ => dagVisit b (dagVisit t seen)
    | .forallE _ t b _ => dagVisit b (dagVisit t seen)
    | .letE _ t v b _ => dagVisit b (dagVisit v (dagVisit t seen))
    | .mdata _ b => dagVisit b seen
    | .proj _ _ s => dagVisit s seen
    | _ => seen

/-- size: number of distinct subexpressions of an mdata-free expression. -/
def dagSize (e : Expr) : Nat := (dagVisit e {}).size

/-- The same count, written a second time with an explicit work list (used for the read-back). -/
def dagSizeWorklist (root : Expr) : Nat := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut todo : Array Expr := #[root]
  while todo.size > 0 do
    let e := todo.back!
    todo := todo.pop
    if !seen.contains e then
      seen := seen.insert e
      match e with
      | .app f a => todo := (todo.push f).push a
      | .lam _ t b _ => todo := (todo.push t).push b
      | .forallE _ t b _ => todo := (todo.push t).push b
      | .letE _ t v b _ => todo := ((todo.push t).push v).push b
      | .mdata _ b => todo := todo.push b
      | .proj _ _ s => todo := todo.push s
      | _ => pure ()
  return seen.size

structure Info where
  shape : UInt64
  tree : Nat
  deriving Inhabited

structure Occ where
  e : Expr
  lctx : LocalContext
  shape : UInt64
  tree : Nat
  deriving Inhabited

structure AbsInfo where
  motif : Expr
  args : Array Expr
  lvls : List Level
  lparams : List Name
  deriving Inhabited

structure MotifStatic where
  type : Expr
  lemmaLevelParams : List Name
  typeSize : Nat
  valueSize : Nat
  leadingLambdas : Nat
  deriving Inhabited

structure DeclState where
  constName : Name
  origName : Name
  display : String
  isLemma : Bool
  libs : Array Nat
  levelParams : List Name
  type : Expr
  value : Expr
  typeSize : Nat
  valueSize : Nat
  origValueSize : Nat
  origHasMData : Bool
  origOccs : Nat
  baseAxioms : Array Name
  occs : Array Occ
  binderFVar : Std.HashMap Expr Expr
  version : Nat
  deriving Inhabited

structure St where
  infoMemo : Std.HashMap Expr Info := {}
  visited : Std.HashSet Expr := {}
  occs : Array Occ := #[]
  binderFVar : Std.HashMap Expr Expr := {}
  subtermsVisited : Nat := 0
  belowMin : Nat := 0
  inferFailures : Nat := 0
  lambdaBodiesMerged : Nat := 0
  absCache : Std.HashMap Expr AbsInfo := {}
  dagCache : Std.HashMap Expr Nat := {}
  staticCache : Std.HashMap Expr (Option MotifStatic) := {}
  decls : Array DeclState := #[]

abbrev M := StateRefT St MetaM

/-- Shape hash (every variable hashes alike, universe levels are ignored) and node count
with repetition. -/
partial def getInfo (e : Expr) : M Info := do
  match e with
  | .bvar _ => return ⟨7, 1⟩
  | .fvar _ => return ⟨7, 1⟩
  | .mvar _ => return ⟨7, 1⟩
  | .sort _ => return ⟨13, 1⟩
  | .const n _ => return ⟨mixHash 11 (hash n), 1⟩
  | .lit l => return ⟨mixHash 17 (hash l), 1⟩
  | _ =>
    if let some i := (← get).infoMemo[e]? then
      return i
    let i : Info ← match e with
      | .app f a => do
        let x ← getInfo f
        let y ← getInfo a
        pure ⟨mixHash 19 (mixHash x.shape y.shape), 1 + x.tree + y.tree⟩
      | .lam _ t b _ => do
        let x ← getInfo t
        let y ← getInfo b
        pure ⟨mixHash 23 (mixHash x.shape y.shape), 1 + x.tree + y.tree⟩
      | .forallE _ t b _ => do
        let x ← getInfo t
        let y ← getInfo b
        pure ⟨mixHash 29 (mixHash x.shape y.shape), 1 + x.tree + y.tree⟩
      | .letE _ t v b _ => do
        let x ← getInfo t
        let y ← getInfo v
        let z ← getInfo b
        pure ⟨mixHash 31 (mixHash x.shape (mixHash y.shape z.shape)), 1 + x.tree + y.tree + z.tree⟩
      | .proj s idx b => do
        let x ← getInfo b
        pure ⟨mixHash 37 (mixHash (hash s) (mixHash (hash idx) x.shape)), 1 + x.tree⟩
      | .mdata _ b => getInfo b
      | _ => pure ⟨41, 1⟩
    modify fun s => { s with infoMemo := s.infoMemo.insert e i }
    return i

def isLeaf : Expr → Bool
  | .app .. => false
  | .lam .. => false
  | .forallE .. => false
  | .letE .. => false
  | .proj .. => false
  | .mdata .. => false
  | _ => true

/-- The term under its leading lambdas. A motif and all of its instances have the same core
up to the identity of variables (an instance may be the closed lambda itself or its body with
the bound variables free), so the pre-filter hashes the core only. -/
def lamCore : Expr → Expr
  | .lam _ _ b _ => lamCore b
  | e => e

def leadingLambdas : Expr → Nat
  | .lam _ _ b _ => leadingLambdas b + 1
  | _ => 0

/--
Traverse an instantiated term once (memoised on the term), opening every binder with a fresh
local hypothesis (let-bound variables too: only their type is kept). Records every proof
subterm with at least `capMinTreeNodes` nodes, except the body of a proof lambda that uses
the bound variable (it has the same motif as the lambda itself).
-/
partial def scan (e : Expr) (skipRecord : Bool := false) : M Unit := do
  if isLeaf e then return
  if (← get).visited.contains e then return
  modify fun s => { s with visited := s.visited.insert e, subtermsVisited := s.subtermsVisited + 1 }
  let info ← getInfo e
  if info.tree < capMinTreeNodes then
    modify fun s => { s with belowMin := s.belowMin + 1 }
    return
  let isPrf ← try
      isProof e
    catch _ =>
      modify fun s => { s with inferFailures := s.inferFailures + 1 }
      pure false
  if isPrf then
    if skipRecord then
      modify fun s => { s with lambdaBodiesMerged := s.lambdaBodiesMerged + 1 }
    else
      let lctx ← getLCtx
      let core ← getInfo (lamCore e)
      modify fun s => { s with occs := s.occs.push { e, lctx, shape := core.shape, tree := info.tree } }
  match e with
  | .app f a =>
    scan f
    scan a
  | .lam n t b bi =>
    scan t
    withLocalDecl n bi t fun x => do
      modify fun s => { s with binderFVar := s.binderFVar.insert e x }
      scan (b.instantiate1 x) (isPrf && b.hasLooseBVar 0)
  | .forallE n t b bi =>
    scan t
    withLocalDecl n bi t fun x => do
      modify fun s => { s with binderFVar := s.binderFVar.insert e x }
      scan (b.instantiate1 x)
  | .letE n t v b _ =>
    scan t
    scan v
    withLocalDecl n .default t fun x => do
      modify fun s => { s with binderFVar := s.binderFVar.insert e x }
      scan (b.instantiate1 x)
  | .proj _ _ s => scan s
  | .mdata _ b => scan b
  | _ => pure ()

def scanValue (v : Expr) : M (Array Occ × Std.HashMap Expr Expr) := do
  modify fun s => { s with visited := {}, occs := #[], binderFVar := {} }
  scan v
  let s ← get
  let res := (s.occs, s.binderFVar)
  modify fun s => { s with visited := {}, occs := #[], binderFVar := {} }
  return res

/-- Free variables of `e`, closed under the free variables of their types, in context order. -/
def closedFVars (lctx : LocalContext) (e : Expr) : Array Expr := Id.run do
  let mut st : CollectFVars.State := collectFVars {} e
  let mut i := 0
  while i < st.fvarIds.size do
    let fid := st.fvarIds[i]!
    if let some d := lctx.find? fid then
      st := collectFVars st d.type
    i := i + 1
  let decls := st.fvarIds.filterMap fun fid => lctx.find? fid
  let sorted := decls.qsort fun a b => a.index < b.index
  return sorted.map fun d => mkFVar d.fvarId

def closeOver (lctx : LocalContext) (xs : Array Expr) (b : Expr) (isLam : Bool) : Expr :=
  let b := b.abstract xs
  xs.size.foldRev (init := b) fun i _ b =>
    match lctx.find? xs[i]!.fvarId! with
    | some d =>
      let ty := d.type.abstractRange i xs
      if isLam then .lam d.userName ty b .default else .forallE d.userName ty b .default
    | none => b

def canonLevelNames (k : Nat) : List Name :=
  (List.range k).map fun i => Name.mkSimple s!"u_{i + 1}"

/-- The motif of an occurrence. The result depends on the term only (every free variable is
created once, by one binder, with one type), so it is cached on the term. -/
def absOf (occ : Occ) : M AbsInfo := do
  if let some a := (← get).absCache[occ.e]? then
    return a
  let xs := closedFVars occ.lctx occ.e
  let m0 := closeOver occ.lctx xs occ.e true
  let a : AbsInfo :=
    if !m0.hasLevelParam then
      { motif := m0, args := xs, lvls := [], lparams := [] }
    else
      let ps := (collectLevelParams {} m0).params.toList
      let canon := (canonLevelNames ps.length).map mkLevelParam
      { motif := m0.instantiateLevelParams ps canon, args := xs
        lvls := ps.map mkLevelParam, lparams := ps }
  modify fun s => { s with absCache := s.absCache.insert occ.e a }
  return a

def dagOf (e : Expr) : M Nat := do
  if let some v := (← get).dagCache[e]? then
    return v
  let v := dagSize e
  modify fun s => { s with dagCache := s.dagCache.insert e v }
  return v

structure Group where
  motif : Expr
  lead : Nat × Nat
  occRefs : Array (Nat × Nat)
  deriving Inhabited

structure Cand where
  motif : Expr
  lead : Nat × Nat
  occRefs : Array (Nat × Nat)
  hostSig : Array (Nat × Nat)
  st : MotifStatic
  instDag : Nat
  instTree : Nat
  est : Int
  deriving Inhabited

def natJ (n : Nat) : Json := Json.num n
def intJ (i : Int) : Json := Json.num (JsonNumber.fromInt i)
def namesJ (a : Array Name) : Json := Json.arr (a.map fun n => Json.str n.toString)

/-- Synchronous kernel check of one declaration. `none` means accepted (and added). -/
def kernelAdd (decl : Declaration) : CoreM (Option String) := do
  let env ← getEnv
  let opts ← getOptions
  match env.addDeclCore 0 (maxRecDepth.get opts).toUSize decl none with
  | .ok env' =>
    setEnv env'
    return none
  | .error ex =>
    let msg ← (ex.toMessageData opts).toString
    return some (msg.take 160).toString

/--
Group the recorded occurrences of all current declarations by motif. With `useShape`
occurrences whose core shape hash is unique are not abstracted at all.
Returns (groups in order of their leading occurrence, occurrences, occurrences with a unique shape).
-/
def buildGroups (useShape : Bool) : M (Array Group × Nat × Nat) := do
  let decls := (← get).decls
  let mut shapeCount : Std.HashMap UInt64 Nat := {}
  let mut totalOccs := 0
  for d in decls do
    for occ in d.occs do
      shapeCount := shapeCount.insert occ.shape (shapeCount.getD occ.shape 0 + 1)
      totalOccs := totalOccs + 1
  let mut groupIdx : Std.HashMap Expr Nat := {}
  let mut groups : Array Group := #[]
  let mut uniqueShape := 0
  for di in [:decls.size] do
    let d := decls[di]!
    for oi in [:d.occs.size] do
      let occ := d.occs[oi]!
      let isUnique := shapeCount.getD occ.shape 0 < 2
      if isUnique then
        uniqueShape := uniqueShape + 1
      if !(useShape && isUnique) then
        let a ← absOf occ
        match groupIdx[a.motif]? with
        | some gi =>
          groups := groups.modify gi fun g => { g with occRefs := g.occRefs.push (di, oi) }
        | none =>
          groupIdx := groupIdx.insert a.motif groups.size
          groups := groups.push { motif := a.motif, lead := (di, oi), occRefs := #[(di, oi)] }
  return (groups, totalOccs, uniqueShape)

/-- Statement and sizes of the lemma of a motif (cached on the motif). `none`: no closed
statement could be computed. -/
def motifStatic (g : Group) : M (Option MotifStatic) := do
  if let some r := (← get).staticCache[g.motif]? then
    return r
  let decls := (← get).decls
  let occ := decls[g.lead.1]!.occs[g.lead.2]!
  let a ← absOf occ
  let r : Option MotifStatic ← do
    if g.motif.hasFVar || g.motif.hasLooseBVars || g.motif.hasMVar then
      pure none
    else
      let tyRaw? ← try
          let t ← withLCtx' occ.lctx (inferType occ.e)
          pure (some t)
        catch _ => pure none
      match tyRaw? with
      | none => pure none
      | some tyRaw =>
        let tyBeta ← Core.betaReduce tyRaw
        let canonNames := canonLevelNames a.lparams.length
        let ty := stripAllMData ((closeOver occ.lctx a.args tyBeta false).instantiateLevelParams
          a.lparams (canonNames.map mkLevelParam))
        if ty.hasFVar || ty.hasLooseBVars || ty.hasMVar then
          pure none
        else if !((collectLevelParams {} ty).params.all fun p => canonNames.contains p) then
          pure none
        else
          pure (some {
            type := ty, lemmaLevelParams := canonNames, typeSize := dagSize ty
            valueSize := dagSize g.motif, leadingLambdas := leadingLambdas g.motif })
  modify fun s => { s with staticCache := s.staticCache.insert g.motif r }
  return r

/-- Statement, sizes and the heuristic estimate of a group. -/
def evalGroup (g : Group) : M (Option Cand) := do
  let some st ← motifStatic g | return none
  let decls := (← get).decls
  let occ := decls[g.lead.1]!.occs[g.lead.2]!
  let mut hostSig : Array (Nat × Nat) := #[]
  let mut sumDag : Nat := 0
  let mut sumCall : Nat := 0
  for (d, o) in g.occRefs do
    if !(hostSig.any fun (h, _) => h == d) then
      hostSig := hostSig.push (d, decls[d]!.version)
    let oc := decls[d]!.occs[o]!
    sumDag := sumDag + (← dagOf oc.e)
    sumCall := sumCall + (← absOf oc).args.size + 1
  let est : Int := Int.ofNat sumDag - Int.ofNat sumCall - Int.ofNat (st.valueSize + st.typeSize)
  return some {
    motif := g.motif, lead := g.lead, occRefs := g.occRefs, hostSig, st
    instDag := (← dagOf occ.e), instTree := occ.tree, est }

partial def rewrite (replMap : Std.HashMap Expr Expr) (binderFVar : Std.HashMap Expr Expr) (target : Nat)
    (e : Expr) : StateRefT (Std.HashMap Expr Expr × Nat) M Expr := do
  if isLeaf e then return e
  if let some r := (← get).1[e]? then return r
  let info ← (getInfo e : M Info)
  if info.tree < target then return e
  if let some r := replMap[e]? then
    modify fun (m, c) => (m.insert e r, c + 1)
    return r
  let r ← match e with
    | .app f a => do
      let f' ← rewrite replMap binderFVar target f
      let a' ← rewrite replMap binderFVar target a
      pure (mkApp f' a')
    | .lam n t b bi => do
      let t' ← rewrite replMap binderFVar target t
      match binderFVar[e]? with
      | some x =>
        let b' ← rewrite replMap binderFVar target (b.instantiate1 x)
        pure (.lam n t' (b'.abstract #[x]) bi)
      | none => throwError "internal error: binder was not opened by the scan"
    | .forallE n t b bi => do
      let t' ← rewrite replMap binderFVar target t
      match binderFVar[e]? with
      | some x =>
        let b' ← rewrite replMap binderFVar target (b.instantiate1 x)
        pure (.forallE n t' (b'.abstract #[x]) bi)
      | none => throwError "internal error: binder was not opened by the scan"
    | .letE n t v b nd => do
      let t' ← rewrite replMap binderFVar target t
      let v' ← rewrite replMap binderFVar target v
      match binderFVar[e]? with
      | some x =>
        let b' ← rewrite replMap binderFVar target (b.instantiate1 x)
        pure (.letE n t' v' (b'.abstract #[x]) nd)
      | none => throwError "internal error: binder was not opened by the scan"
    | .proj s i b => do
      let b' ← rewrite replMap binderFVar target b
      pure (.proj s i b')
    | .mdata _ b => rewrite replMap binderFVar target b
    | _ => pure e
  modify fun (m, c) => (m.insert e r, c)
  return r

structure HostPlan where
  declIdx : Nat
  newValue : Expr
  newSize : Nat
  instances : Nat
  deriving Inhabited

/-- Carry out the replacement in every host (no kernel yet); returns the plans and the
exact number of nodes saved in the hosts (before the lemma is charged). -/
def planRewrite (cand : Cand) (lemmaName : Name) : M (Array HostPlan × Int) := do
  let decls := (← get).decls
  let mut target := cand.instTree
  for (d, o) in cand.occRefs do
    let t := decls[d]!.occs[o]!.tree
    if t < target then target := t
  let mut plans : Array HostPlan := #[]
  let mut saved : Int := 0
  for (d, _) in cand.hostSig do
    let ds := decls[d]!
    let mut replMap : Std.HashMap Expr Expr := {}
    let mut expected := 0
    for (d', o) in cand.occRefs do
      if d' == d then
        let occ := ds.occs[o]!
        let a ← absOf occ
        replMap := replMap.insert occ.e (mkAppN (mkConst lemmaName a.lvls) a.args)
        expected := expected + 1
    let (v', (_, cnt)) ← (rewrite replMap ds.binderFVar target ds.value).run ({}, 0)
    if v'.hasFVar || v'.hasLooseBVars then
      throwError "internal error: rewritten value is not closed"
    if cnt != expected then
      throwError "internal error: {cnt} of {expected} instances were replaced in {ds.display}"
    let ns := dagSize v'
    plans := plans.push { declIdx := d, newValue := v', newSize := ns, instances := cnt }
    saved := saved + (Int.ofNat ds.valueSize - Int.ofNat ns)
  return (plans, saved)

def isTargetModule (rootMod modName : Name) : Bool :=
  (modName == rootMod || rootMod.isPrefixOf modName) &&
    !(excludedModules.contains modName) &&
    !(excludedPrefixes.any fun excluded => excluded == modName || excluded.isPrefixOf modName)

def sortedAxioms (n : Name) : CoreM (Array Name) := do
  let axs ← Lean.collectAxioms n
  return axs.qsort fun a b => a.toString < b.toString

def subsetOf (a b : Array Name) : Bool := a.all fun x => b.contains x

def mkDeclState (constName origName : Name) (display : String) (isLemma : Bool) (libs : Array Nat)
    (levelParams : List Name) (type value : Expr) (baseAxioms : Array Name) (version : Nat)
    (orig : Option (Nat × Bool × Nat)) : M DeclState := do
  let hasMData := (value.find? Expr.isMData).isSome
  let value := stripAllMData value
  let (occs, binderFVar) ← scanValue value
  let vs := dagSize value
  let (origValueSize, origHasMData, origOccs) := orig.getD (vs, hasMData, occs.size)
  return {
    constName, origName, display, isLemma, libs, levelParams, type, value
    typeSize := dagSize (stripAllMData type)
    valueSize := vs
    origValueSize, origHasMData, origOccs
    baseAxioms, occs, binderFVar, version }

def totalK : M Nat := do
  return (← get).decls.foldl (init := 0) fun acc d => acc + d.typeSize + d.valueSize

def candRow (round uid : Nat) (cand : Cand) (measured : Int) : Json :=
  Json.arr #[natJ round, natJ uid, natJ cand.occRefs.size, natJ cand.hostSig.size, natJ cand.st.leadingLambdas,
    natJ cand.instDag, natJ cand.st.typeSize, natJ cand.st.valueSize, intJ cand.est, intJ measured]

def candFields (round uid : Nat) (cand : Cand) (measured : Int) : List (String × Json) := [
  ("round", natJ round), ("motif_uid", natJ uid), ("occurrences", natJ cand.occRefs.size),
  ("motif_leading_lambdas", natJ cand.st.leadingLambdas), ("universe_params", natJ cand.st.lemmaLevelParams.length),
  ("instance_nodes", natJ cand.instDag), ("instance_tree_nodes", natJ cand.instTree),
  ("type_nodes", natJ cand.st.typeSize), ("value_nodes", natJ cand.st.valueSize),
  ("estimate", intJ cand.est), ("measured_delta_k", intJ measured)]

/-- Sorted distinct kernel head constants of a candidate (motif value and statement): the
head-constant signature surfaced by the optional tactic-noise diagnostic. -/
def headConstants (cand : Cand) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut out : Array Name := #[]
  for c in cand.motif.getUsedConstants ++ cand.st.type.getUsedConstants do
    if !seen.contains c then
      seen := seen.insert c
      out := out.push c
  return out.qsort fun a b => a.toString < b.toString

/--
Audit of the current library: every occurrence is abstracted (no shape pre-filter); a group
whose occurrences differ in shape would be a pre-filter error; the single-occurrence groups
(never candidates) are measured exactly on a sample with a fixed stride.
-/
def runAudit : M Json := do
  let (allGroups, totalOccs, _) ← buildGroups false
  let decls := (← get).decls
  let mut shapeViolations := 0
  let mut repeated := 0
  for g in allGroups do
    if g.occRefs.size ≥ 2 then
      repeated := repeated + 1
    let s0 := decls[g.lead.1]!.occs[g.lead.2]!.shape
    if g.occRefs.any fun (d, o) => decls[d]!.occs[o]!.shape != s0 then
      shapeViolations := shapeViolations + 1
  let singles := allGroups.filter fun g => g.occRefs.size < 2
  let stride := if capAuditSingles == 0 then 1 else max 1 ((singles.size + capAuditSingles - 1) / capAuditSingles)
  let mut audited := 0
  let mut positive := 0
  let mut untypable := 0
  let mut maxMeasured : Option Int := none
  for i in [:singles.size] do
    if i % stride == 0 then
      audited := audited + 1
      match ← evalGroup singles[i]! with
      | some cand =>
        let (_, saved) ← planRewrite cand `VergeM3Motif.AuditProbe
        let measured : Int := saved - Int.ofNat (cand.st.valueSize + cand.st.typeSize)
        if measured > 0 then positive := positive + 1
        maxMeasured := some (match maxMeasured with | some m => max m measured | none => measured)
      | none => untypable := untypable + 1
  let optJ : Option Int → Json := fun o => match o with | some v => intJ v | none => Json.null
  return Json.mkObj [
    ("cap", natJ capAuditSingles), ("stride", natJ stride),
    ("occurrences", natJ totalOccs), ("groups_total", natJ allGroups.size),
    ("groups_with_two_or_more_occurrences", natJ repeated),
    ("single_occurrence_groups", natJ singles.size),
    ("shape_prefilter_violations", natJ shapeViolations),
    ("audited", natJ audited), ("untypable", natJ untypable),
    ("measured", natJ (audited - untypable)),
    ("positive_measured_delta_k", natJ positive), ("max_measured_delta_k", optJ maxMeasured)]

def runScan : M Json := do
  let env ← getEnv
  let modNames := env.header.moduleNames
  -- kernel gate self-test: the path used for every certification must reject an ill-typed
  -- declaration and accept a well-typed one
  let env0 ← getEnv
  let badRes ← kernelAdd (.thmDecl {
    name := `VergeM3Motif.selftest_ill_typed, levelParams := []
    type := mkConst ``False, value := mkConst ``True.intro })
  let goodRes ← kernelAdd (.thmDecl {
    name := `VergeM3Motif.selftest_well_typed, levelParams := []
    type := mkConst ``True, value := mkConst ``True.intro })
  setEnv env0
  -- user-authored theorems of the target modules
  let mut modLib : Std.HashMap Nat Nat := {}
  let mut libModCounts : Array Nat := libRoots.map fun _ => 0
  for i in [:modNames.size] do
    for li in [:libRoots.size] do
      if isTargetModule libRoots[li]! modNames[i]! then
        if !modLib.contains i then
          modLib := modLib.insert i li
          libModCounts := libModCounts.modify li (· + 1)
  let mut entries : Array (Name × Nat × TheoremVal) := #[]
  for (nm, info) in env.constants.map₁.toList do
    match info with
    | .thmInfo tv =>
      match env.getModuleIdxFor? nm with
      | some midx =>
        match modLib[midx.toNat]? with
        | some li =>
          if (← Lean.findDeclarationRanges? nm).isSome then
            entries := entries.push (nm, li, tv)
        | none => pure ()
      | none => pure ()
    | _ => pure ()
  let sorted := entries.qsort fun a b => a.1.toString < b.1.toString
  for (nm, li, tv) in sorted do
    let axs ← sortedAxioms nm
    let ds ← mkDeclState nm nm nm.toString false #[li] tv.levelParams tv.type tv.value axs 0 none
    modify fun s => { s with decls := s.decls.push ds }
  let s0 ← get
  let scanJ := Json.mkObj [
    ("subterms_visited", natJ s0.subtermsVisited),
    ("subterm_roots_below_min_tree", natJ s0.belowMin),
    ("type_inference_failures", natJ s0.inferFailures),
    ("proof_lambda_bodies_merged", natJ s0.lambdaBodiesMerged),
    ("proof_subterm_occurrences", natJ (s0.decls.foldl (init := 0) fun acc d => acc + d.occs.size))]
  let userTheorems := s0.decls.size
  let kBefore ← totalK
  let mut excluded : Std.HashSet Expr := {}
  let mut measCache : Std.HashMap Expr (Array (Nat × Nat)) := {}
  let mut uidMap : Std.HashMap Expr Nat := {}
  let mut measurements : Nat := 0
  let mut roundsJ : Array Json := #[]
  let mut acceptedJ : Array Json := #[]
  let mut rejectedRows : Array Json := #[]
  let mut rejectedDetails : Array Json := #[]
  let mut stopReason := "max_rounds"
  let mut acceptedCount : Nat := 0
  for round in [:capMaxRounds] do
    let (groups, totalOccs, uniqueShape) ← buildGroups true
    let decls := (← get).decls
    let mut single := 0
    let mut excludedHere := 0
    let mut untypable := 0
    let mut cands : Array Cand := #[]
    for g in groups do
      if g.occRefs.size < 2 then
        single := single + 1
        continue
      if excluded.contains g.motif then
        excludedHere := excludedHere + 1
        continue
      match ← evalGroup g with
      | none => untypable := untypable + 1
      | some c => cands := cands.push c
    let ranked := cands.qsort fun a b =>
      a.est > b.est || (a.est == b.est && (a.lead.1 < b.lead.1 || (a.lead.1 == b.lead.1 && a.lead.2 < b.lead.2)))
    let cappedOut := if ranked.size > capMaxCandidates then ranked.size - capMaxCandidates else 0
    let ranked := ranked.extract 0 capMaxCandidates
    let mut acceptedThisRound := false
    let mut measuredThisRound := 0
    let mut cachedNonPositive := 0
    let mut gateRejected := 0
    let mut looked := 0
    let mut hitMeasurementCap := false
    for cand in ranked do
      if let some sig := measCache[cand.motif]? then
        if sig == cand.hostSig then
          cachedNonPositive := cachedNonPositive + 1
          looked := looked + 1
          continue
      if measurements ≥ capMaxMeasurements then
        hitMeasurementCap := true
        break
      looked := looked + 1
      measurements := measurements + 1
      measuredThisRound := measuredThisRound + 1
      let uid ← match uidMap[cand.motif]? with
        | some u => pure u
        | none =>
          let u := uidMap.size
          uidMap := uidMap.insert cand.motif u
          pure u
      let lemmaName := Name.mkNum `VergeM3Motif.L acceptedCount
      let (plans, saved) ← planRewrite cand lemmaName
      let cost : Int := Int.ofNat (cand.st.valueSize + cand.st.typeSize)
      let measured : Int := saved - cost
      if measured ≤ 0 then
        measCache := measCache.insert cand.motif cand.hostSig
        rejectedRows := rejectedRows.push (candRow round uid cand measured)
        continue
      -- kernel certification: the lemma, then every rewritten declaration
      let envSaved ← getEnv
      let lparams := cand.st.lemmaLevelParams
      let mut kernelErr : Option String := none
      if faultMode == 1 || faultMode == 4 then
        let axName := Name.mkNum `VergeM3Motif.FaultAxiom acceptedCount
        kernelErr ← kernelAdd (.axiomDecl {
          name := axName, levelParams := lparams, type := cand.st.type, isUnsafe := false })
        if kernelErr.isNone then
          kernelErr ← kernelAdd (.thmDecl {
            name := lemmaName, levelParams := lparams, type := cand.st.type
            value := mkConst axName (lparams.map mkLevelParam) })
      else
        kernelErr ← kernelAdd (.thmDecl {
          name := lemmaName, levelParams := lparams, type := cand.st.type
          value := if faultMode == 2 then mkConst ``True else cand.motif })
      let mut kernelStage := "lemma"
      let mut newNames : Array Name := #[]
      if kernelErr.isNone then
        for pi in [:plans.size] do
          let p := plans[pi]!
          let ds := decls[p.declIdx]!
          let nn := Name.mkNum (Name.mkNum `VergeM3Motif.R p.declIdx) (ds.version + 1)
          let r ← kernelAdd (.thmDecl {
            name := nn, levelParams := ds.levelParams, type := ds.type
            value := if faultMode == 3 && pi == 0 then mkConst ``True else p.newValue })
          if r.isSome then
            kernelErr := r
            kernelStage := "rewritten:" ++ ds.display
            break
          newNames := newNames.push nn
      if let some msg := kernelErr then
        setEnv envSaved
        excluded := excluded.insert cand.motif
        gateRejected := gateRejected + 1
        rejectedDetails := rejectedDetails.push (Json.mkObj (
          [("reason", Json.str "kernel_rejected"), ("kernel_stage", Json.str kernelStage),
           ("kernel_message", Json.str msg)] ++ candFields round uid cand measured))
        continue
      -- DI-1 gate
      let lemmaAxioms ← sortedAxioms lemmaName
      let mut hostUnion : Array Name := #[]
      let mut di1Ok := true
      let mut hostsJ : Array Json := #[]
      let mut libsU : Array Nat := #[]
      for i in [:plans.size] do
        let p := plans[i]!
        let ds := decls[p.declIdx]!
        let newAx ← sortedAxioms newNames[i]!
        let baseAx := if faultMode == 4 && i == 0 then
            (ds.baseAxioms.push (Name.mkNum `VergeM3Motif.FaultAxiom acceptedCount)).qsort
              fun a b => a.toString < b.toString
          else ds.baseAxioms
        for a in baseAx do
          if !hostUnion.contains a then hostUnion := hostUnion.push a
        if !subsetOf newAx baseAx then di1Ok := false
        for l in ds.libs do
          if !libsU.contains l then libsU := libsU.push l
        hostsJ := hostsJ.push (Json.mkObj [
          ("name", Json.str ds.display), ("is_lemma", Json.bool ds.isLemma),
          ("libraries", Json.arr (ds.libs.map natJ)),
          ("instances", natJ p.instances),
          ("value_nodes_before", natJ ds.valueSize), ("value_nodes_after", natJ p.newSize),
          ("rewritten_constant", Json.str newNames[i]!.toString),
          ("old_axioms", namesJ baseAx), ("new_axioms", namesJ newAx)])
      if !subsetOf lemmaAxioms hostUnion then di1Ok := false
      let hostUnionS := hostUnion.qsort fun a b => a.toString < b.toString
      let libsS := libsU.qsort (· < ·)
      let stmt := (← ppExpr cand.st.type).pretty 100
      -- constants of the lemma (statement and value) that belong to a target library, and
      -- earlier lemmas it mentions: this is what decides where the lemma could be placed
      let mut libConsts : Array Nat := libRoots.map fun _ => 0
      let mut lemmasUsed : Array Name := #[]
      let mut seenConsts : Std.HashSet Name := {}
      for c in cand.motif.getUsedConstants ++ cand.st.type.getUsedConstants do
        if !seenConsts.contains c then
          seenConsts := seenConsts.insert c
          if (`VergeM3Motif).isPrefixOf c then
            lemmasUsed := lemmasUsed.push c
          else
            match env.getModuleIdxFor? c with
            | some midx =>
              match modLib[midx.toNat]? with
              | some li => libConsts := libConsts.modify li (· + 1)
              | none => pure ()
            | none => pure ()
      let lemmasUsedS := lemmasUsed.qsort fun a b => a.toString < b.toString
      let fullJ : List (String × Json) := candFields round uid cand measured ++ [
        ("motif_head_constants", namesJ (headConstants cand)),
        ("lemma", Json.str lemmaName.toString), ("statement", Json.str stmt),
        ("constants_from_library", Json.arr (libConsts.map natJ)),
        ("earlier_lemmas_used", namesJ lemmasUsedS),
        ("lemma_axioms", namesJ lemmaAxioms), ("host_axiom_union", namesJ hostUnionS),
        ("hosts", Json.arr hostsJ), ("libraries", Json.arr (libsS.map natJ)),
        ("kernel_checked", Json.bool true), ("di1_admitted", Json.bool di1Ok)]
      if !di1Ok then
        setEnv envSaved
        excluded := excluded.insert cand.motif
        gateRejected := gateRejected + 1
        rejectedDetails := rejectedDetails.push (Json.mkObj (("reason", Json.str "di1_axiom_inflation") :: fullJ))
        continue
      -- accept: the rewritten declarations and the lemma become the current library
      for i in [:plans.size] do
        let p := plans[i]!
        let ds := decls[p.declIdx]!
        let nds ← mkDeclState newNames[i]! ds.origName ds.display ds.isLemma ds.libs ds.levelParams ds.type
          p.newValue ds.baseAxioms (ds.version + 1) (some (ds.origValueSize, ds.origHasMData, ds.origOccs))
        modify fun s => { s with decls := s.decls.set! p.declIdx nds }
      let lds ← mkDeclState lemmaName lemmaName lemmaName.toString true libsS lparams cand.st.type
        cand.motif lemmaAxioms 0 none
      modify fun s => { s with decls := s.decls.push lds }
      let kNow ← totalK
      acceptedJ := acceptedJ.push (Json.mkObj (fullJ ++ [("cumulative_k", natJ kNow)]))
      acceptedCount := acceptedCount + 1
      acceptedThisRound := true
      break
    roundsJ := roundsJ.push (Json.mkObj [
      ("round", natJ round), ("occurrences", natJ totalOccs),
      ("pruned_unique_shape", natJ uniqueShape), ("groups", natJ groups.size),
      ("single_occurrence", natJ single), ("excluded_after_gate_rejection", natJ excludedHere),
      ("untypable", natJ untypable),
      ("candidates", natJ cands.size), ("dropped_by_candidate_cap", natJ cappedOut),
      ("cached_not_positive", natJ cachedNonPositive), ("measured", natJ measuredThisRound),
      ("gate_rejected", natJ gateRejected),
      ("not_examined", natJ (ranked.size - looked)),
      ("accepted", Json.bool acceptedThisRound)])
    if hitMeasurementCap then
      stopReason := "max_measurements"
      break
    if !acceptedThisRound then
      stopReason := "no_candidate_with_positive_measured_delta_k"
      break
  let auditJ ← if capAuditSingles > 0 then runAudit else pure Json.null
  -- read-back: sizes and statements of the final declarations as stored in the environment
  let declsAfter := (← get).decls
  let kAfter ← totalK
  let envF ← getEnv
  let mut declsJ : Array Json := #[]
  for d in declsAfter do
    let some ci := envF.find? d.constName
      | throwError "internal error: constant {d.constName} is missing from the environment"
    let some oi := envF.find? d.origName
      | throwError "internal error: constant {d.origName} is missing from the environment"
    let (rbType, rbValue) ← match ci with
      | .thmInfo tv => pure (tv.type, tv.value)
      | _ => throwError "internal error: {d.constName} is not a theorem"
    let sameStmt := rbType.equal oi.type && ci.levelParams == oi.levelParams
    declsJ := declsJ.push (Json.mkObj [
      ("name", Json.str d.display), ("is_lemma", Json.bool d.isLemma),
      ("libraries", Json.arr (d.libs.map natJ)),
      ("type_nodes", natJ d.typeSize), ("value_nodes", natJ d.valueSize),
      ("type_nodes_readback", natJ (dagSizeWorklist (stripAllMData rbType))),
      ("value_nodes_readback", natJ (dagSizeWorklist (stripAllMData rbValue))),
      ("statement_equals_original", Json.bool sameStmt),
      ("value_nodes_original", natJ d.origValueSize),
      ("value_has_mdata", Json.bool d.origHasMData),
      ("proof_subterm_occurrences", natJ d.origOccs),
      ("axioms", namesJ d.baseAxioms),
      ("constant", Json.str d.constName.toString), ("version", natJ d.version)])
  return Json.mkObj [
    ("libraries", Json.arr (libRoots.mapIdx fun i r => Json.mkObj [
      ("root_module", Json.str r.toString), ("target_modules_count", natJ libModCounts[i]!)])),
    ("kernel_selftest", Json.mkObj [
      ("ill_typed_rejected", Json.bool badRes.isSome), ("well_typed_accepted", Json.bool goodRes.isNone)]),
    ("user_theorems", natJ userTheorems), ("scan", scanJ),
    ("k_before", natJ kBefore), ("k_after", natJ kAfter),
    ("stop_reason", Json.str stopReason), ("measurements", natJ measurements),
    ("distinct_motifs_measured", natJ uidMap.size),
    ("declarations", Json.arr declsJ),
    ("rounds", Json.arr roundsJ), ("accepted", Json.arr acceptedJ),
    ("rejected_rows", Json.arr rejectedRows), ("rejected_details", Json.arr rejectedDetails),
    ("audit", auditJ)]

def run : CommandElabM Unit := do
  let j ← liftTermElabM (runScan.run' {})
  IO.println ("VERGE_M3_MOTIF_JSON:" ++ j.compress)

#eval run

end VergeM3MotifScan
"""


def _reject_float(raw: str) -> None:
    raise RuntimeError(f"Float token forbidden in exact motif-scan report: {raw}")


def _decimal_str(q: Fraction, places: int) -> str:
    """Decimal string of a non-negative rational, rounded half-up in exact integer arithmetic."""
    q = Fraction(q)
    require(q >= 0, "decimal rendering expects a non-negative rational")
    scale = 10**places
    whole, rem = divmod(q.numerator * scale, q.denominator)
    if 2 * rem >= q.denominator:
        whole += 1
    int_part, frac_part = divmod(whole, scale)
    return f"{int_part}.{frac_part:0{places}d}"


def check_di1_motif_gate(record: dict) -> dict:
    """
    DI-1 gate for one extraction. `record` carries `lemma_axioms` and `hosts`, each host with
    `name`, `old_axioms` (axioms of the original declaration) and `new_axioms` (axioms of the
    rewritten one). Admitted iff every rewritten declaration uses a subset of its original
    axioms and the lemma uses a subset of the union of the original axioms of its hosts.
    """
    hosts = record["hosts"]
    require(len(hosts) >= 1, "DI-1 gate needs at least one rewritten declaration")
    host_union: set[str] = set()
    inflated_hosts = []
    for h in hosts:
        old = set(h["old_axioms"])
        new = set(h["new_axioms"])
        host_union |= old
        extra = sorted(new - old)
        if extra:
            inflated_hosts.append({"name": h["name"], "inflated_axioms": extra})
    lemma_extra = sorted(set(record["lemma_axioms"]) - host_union)
    admitted = (not inflated_hosts) and (not lemma_extra)
    return {
        "admitted": admitted,
        "verdict": "ADMITTED" if admitted else "AXIOM_INFLATION_DETECTED_REJECTED",
        "host_axiom_union": sorted(host_union),
        "inflated_rewritten_declarations": inflated_hosts,
        "lemma_axioms_outside_host_union": lemma_extra,
    }


def _is_scalar(x: object) -> bool:
    return x is None or isinstance(x, (str, int, bool))


# Kernel head constants that low-level arithmetic/elaboration primitives produce. A motif
# whose head-constant signature consists only of these (a single field_simp / ring / linarith
# line expands into exactly such chains) is not refactorable into a standalone Lean helper
# lemma, unlike a motif that mentions genuine domain constants.
KERNEL_TACTIC_PRIMITIVE_HEADS = frozenset(
    {
        "OfNat.ofNat",
        "Nat.rawCast",
        "Int.ofNat",
        "Rat.divInt",
        "HAdd.hAdd",
        "HMul.hMul",
        "HSub.hSub",
        "HDiv.hDiv",
        "HPow.hPow",
        "Eq.trans",
        "congrArg",
        "congrFun",
    }
)


def classify_kernel_heads(head_constants: list[str]) -> dict:
    """
    Pure, deterministic diagnostic over a motif's kernel head-constant signature. Returns
    likely_kernel_tactic_noise (True iff the signature is non-empty and every distinct head
    constant is a low-level arithmetic/elaboration primitive, i.e. no genuine domain constant
    appears) and domain_head_ratio (the exact reduced rational p/q of domain heads over all
    distinct heads, rendered from fractions.Fraction; zero floats). An empty signature is
    not noise and has ratio 0/1.
    """
    names = sorted(set(head_constants))
    total = len(names)
    domain = sum(1 for n in names if n not in KERNEL_TACTIC_PRIMITIVE_HEADS)
    ratio = Fraction(domain, total) if total > 0 else Fraction(0)
    return {
        "likely_kernel_tactic_noise": total > 0 and domain == 0,
        "domain_head_ratio": f"{ratio.numerator}/{ratio.denominator}",
    }


def dumps_report(obj: object, _level: int = 0) -> str:
    """
    Deterministic JSON text: sorted keys, one-space indentation, lists of scalars on one line.
    Only str / int / bool / None / list / dict are accepted (no floats).
    """
    pad = " " * _level
    pad_in = " " * (_level + 1)
    if _is_scalar(obj):
        return json.dumps(obj, ensure_ascii=True)
    if isinstance(obj, list):
        if all(_is_scalar(x) for x in obj):
            return "[" + ", ".join(json.dumps(x, ensure_ascii=True) for x in obj) + "]"
        inner = ",\n".join(pad_in + dumps_report(x, _level + 1) for x in obj)
        return "[\n" + inner + "\n" + pad + "]"
    require(isinstance(obj, dict), f"Unsupported value in report: {type(obj).__name__}")
    if not obj:
        return "{}"
    parts = []
    for key in sorted(obj.keys()):
        require(isinstance(key, str), "Report keys must be strings")
        parts.append(pad_in + json.dumps(key, ensure_ascii=True) + ": " + dumps_report(obj[key], _level + 1))
    return "{\n" + ",\n".join(parts) + "\n" + pad + "}"


def validate_report(report: dict) -> None:
    """
    Re-derives every aggregate of a report from its per-declaration and per-motif records
    and raises on any mismatch. (results/m3-motif-scanner/verify.py repeats these
    checks without importing this package.)
    """
    require(report["schema_version"] == SCHEMA_VERSION, "Unexpected schema_version")
    ks = report["kernel_selftest"]
    require(
        ks["ill_typed_rejected"] is True and ks["well_typed_accepted"] is True,
        f"Kernel gate self-test failed: {ks}",
    )
    require(report["stop_reason"] in STOP_REASONS, f"Unknown stop_reason {report['stop_reason']}")

    decls = report["declarations"]
    lemmas = report["lemmas"]
    accepted = report["accepted_motifs"]
    rounds = report["rounds"]
    k_before = sum(d["type_nodes"] + d["value_nodes_before"] for d in decls)
    k_after = sum(d["type_nodes"] + d["value_nodes_after"] for d in decls) + sum(
        m["type_nodes"] + m["value_nodes_final"] for m in lemmas
    )
    require(k_before == report["k_before"], f"K_before mismatch: {k_before} != {report['k_before']}")
    require(k_after == report["k_after"], f"K_after mismatch: {k_after} != {report['k_after']}")
    require(
        report["delta_k_total"] == report["k_before"] - report["k_after"],
        "delta_k_total is not K_before - K_after",
    )

    # read-back: the sizes carried through the rounds against the sizes of the constants
    # stored in the environment at the end, and the statements against the original ones
    for d in decls:
        require(d["type_nodes_readback"] == d["type_nodes"], f"Read-back type size mismatch for {d['name']}")
        require(
            d["value_nodes_readback"] == d["value_nodes_after"],
            f"Read-back value size mismatch for {d['name']}",
        )
        require(d["statement_equals_original"] is True, f"Statement of {d['name']} changed")
    for lm in lemmas:
        require(lm["type_nodes_readback"] == lm["type_nodes"], f"Read-back type size mismatch for {lm['name']}")
        require(
            lm["value_nodes_readback"] == lm["value_nodes_final"],
            f"Read-back value size mismatch for {lm['name']}",
        )
    rb = report["readback"]
    require(rb["declarations_checked"] == len(decls) + len(lemmas), "Read-back count mismatch")
    require(rb["k_after_readback"] == report["k_after"], "Read-back K_after differs from K_after")

    # chain of measured Delta_K values
    current = {d["name"]: d["value_nodes_before"] for d in decls}
    require(len(current) == len(decls), "Duplicate declaration names in report")
    libs_of = {d["name"]: [d["library"]] for d in decls}
    require(len(accepted) == len(lemmas), "Accepted motifs and lemmas differ in number")
    running = report["k_before"]
    n_libs = len(report["libraries"])
    for idx, m in enumerate(accepted):
        require(m["index"] == idx, "Accepted motif indices are not consecutive")
        require(m["kernel_checked"] is True, f"Motif {idx} is not kernel-checked")
        require(len(m["hosts"]) >= 1, f"Motif {idx} has no host")
        saved = 0
        libs: set[int] = set()
        by_lib = [0] * n_libs
        in_lemmas = 0
        for h in m["hosts"]:
            require(h["name"] in current, f"Unknown host {h['name']}")
            require(
                current[h["name"]] == h["value_nodes_before"],
                f"Size chain broken at {h['name']} (motif {idx})",
            )
            require(h["instances"] >= 1, f"Motif {idx}: host {h['name']} without instance")
            current[h["name"]] = h["value_nodes_after"]
            saved += h["value_nodes_before"] - h["value_nodes_after"]
            libs.update(libs_of[h["name"]])
            require(h["libraries"] == libs_of[h["name"]], f"Motif {idx}: host library mismatch")
            if h["is_lemma"]:
                in_lemmas += h["instances"]
            else:
                by_lib[libs_of[h["name"]][0]] += h["instances"]
        require(m["lemma_cost"] == m["type_nodes"] + m["value_nodes"], f"Motif {idx}: lemma cost mismatch")
        measured = saved - m["lemma_cost"]
        require(measured == m["measured_delta_k"], f"Motif {idx}: Delta_K is not reproduced by the sizes")
        require(measured > 0, f"Motif {idx}: accepted with non-positive Delta_K")
        running -= measured
        require(running == m["cumulative_k"], f"Motif {idx}: cumulative K mismatch")
        require(sorted(libs) == m["libraries"], f"Motif {idx}: library set mismatch")
        require(m["cross_library"] == (len(libs) > 1), f"Motif {idx}: cross_library flag mismatch")
        require(m["instances_by_library"] == by_lib, f"Motif {idx}: per-library instance count mismatch")
        require(m["instances_in_lemmas"] == in_lemmas, f"Motif {idx}: lemma instance count mismatch")
        require(m["instances_total"] == sum(by_lib) + in_lemmas, f"Motif {idx}: instance total mismatch")
        require(m["occurrences"] == m["instances_total"], f"Motif {idx}: occurrences differ from instances")
        require(len(m["constants_from_library"]) == n_libs, f"Motif {idx}: malformed constants_from_library")
        require(
            all(name in current for name in m["earlier_lemmas_used"]),
            f"Motif {idx}: mentions a lemma that was not accepted before it",
        )
        gate = check_di1_motif_gate(m)
        require(gate["admitted"] is True, f"Motif {idx}: DI-1 gate rejects an accepted motif")
        require(m["di1"] == gate, f"Motif {idx}: stored DI-1 verdict differs from the recomputed one")
        if "likely_kernel_tactic_noise" in m:
            diag = classify_kernel_heads(m["motif_head_constants"])
            require(
                m["likely_kernel_tactic_noise"] == diag["likely_kernel_tactic_noise"]
                and m["domain_head_ratio"] == diag["domain_head_ratio"],
                f"Motif {idx}: tactic-noise diagnostic differs from the recomputed one",
            )
        require(m["lemma"] == lemmas[idx]["name"], f"Motif {idx}: lemma name mismatch")
        require(
            lemmas[idx]["value_nodes_at_acceptance"] == m["value_nodes"]
            and lemmas[idx]["type_nodes"] == m["type_nodes"],
            f"Motif {idx}: lemma sizes mismatch",
        )
        current[m["lemma"]] = m["value_nodes"]
        libs_of[m["lemma"]] = sorted(libs)
    require(running == report["k_after"], "Sum of measured Delta_K does not give K_after")
    for d in decls:
        require(current[d["name"]] == d["value_nodes_after"], f"Final size mismatch for {d['name']}")
    for lm in lemmas:
        require(current[lm["name"]] == lm["value_nodes_final"], f"Final size mismatch for {lm['name']}")
        require(libs_of[lm["name"]] == lm["libraries"], f"Library set mismatch for {lm['name']}")
        require(lm["cross_library"] == (len(lm["libraries"]) > 1), f"cross_library flag mismatch for {lm['name']}")
    require(
        (report["k_after"] < report["k_before"]) == (len(accepted) > 0),
        "K_after < K_before must hold exactly when a motif was accepted",
    )

    # measurements: every exact measurement ends as accepted, as a non-positive row or at a gate
    cols = report["rejected_columns"]
    require(cols == REJECTED_COLUMNS, "Unexpected rejected_columns")
    i_round = cols.index("round")
    i_est = cols.index("estimate")
    i_meas = cols.index("measured_delta_k")
    i_uid = cols.index("motif_uid")
    rows = report["rejected_rows"]
    for row in rows:
        require(len(row) == len(cols), "Malformed rejected row")
        require(row[i_meas] <= 0, "A rejected row has positive measured Delta_K")
    details = report["rejected_details"]
    c = report["counts"]
    require(c["accepted_motifs"] == len(accepted), "counts.accepted_motifs mismatch")
    require(
        c["accepted_estimate_not_positive"] == sum(1 for m in accepted if m["estimate"] <= 0),
        "counts.accepted_estimate_not_positive mismatch",
    )
    require(c["rejected_measured_not_positive"] == len(rows), "counts.rejected_measured_not_positive mismatch")
    est_pos = sum(1 for row in rows if row[i_est] > 0)
    require(c["rejected_measured_not_positive_estimate_positive"] == est_pos, "estimate-positive null count mismatch")
    require(
        c["rejected_measured_not_positive_estimate_not_positive"] == len(rows) - est_pos,
        "estimate-not-positive count mismatch",
    )
    require(
        c["distinct_motifs_rejected_measured_not_positive"] == len({row[i_uid] for row in rows}),
        "distinct rejected motif count mismatch",
    )
    require(
        c["distinct_motifs_rejected_estimate_positive"] == len({row[i_uid] for row in rows if row[i_est] > 0}),
        "distinct estimate-positive null count mismatch",
    )
    require(
        c["rejected_kernel"] == sum(1 for r in details if r["reason"] == "kernel_rejected"),
        "counts.rejected_kernel mismatch",
    )
    require(
        c["rejected_di1"] == sum(1 for r in details if r["reason"] == "di1_axiom_inflation"),
        "counts.rejected_di1 mismatch",
    )
    require(c["rejected_kernel"] + c["rejected_di1"] == len(details), "Unknown rejection reason")
    require(
        c["measurements"] == len(accepted) + len(rows) + len(details),
        "Every exact measurement must end as accepted or rejected",
    )
    for r in details:
        require(r["measured_delta_k"] > 0, "A gate rejection without positive measured Delta_K")
        if r["reason"] == "di1_axiom_inflation":
            gate = check_di1_motif_gate(r)
            require(gate["admitted"] is False, "A DI-1 rejection is not reproduced by the recomputed gate")
            require(r["di1"] == gate, "Stored DI-1 rejection differs from the recomputed one")

    # per-round bookkeeping: nothing leaves a round uncounted
    require(len(rounds) <= report["caps"]["max_rounds"], "More rounds than the cap allows")
    for i, r in enumerate(rounds):
        require(r["round"] == i, "Round indices are not consecutive")
        require(r["pruned_unique_shape"] <= r["occurrences"], f"Round {i}: shape count exceeds occurrences")
        require(
            r["groups"] == r["single_occurrence"] + r["excluded_after_gate_rejection"] + r["untypable"] + r["candidates"],
            f"Round {i}: groups are not fully accounted for",
        )
        require(
            r["candidates"]
            == r["dropped_by_candidate_cap"] + r["cached_not_positive"] + r["measured"] + r["not_examined"],
            f"Round {i}: candidates are not fully accounted for",
        )
        rows_here = sum(1 for row in rows if row[i_round] == i)
        details_here = sum(1 for d in details if d["round"] == i)
        acc_here = sum(1 for m in accepted if m["round"] == i)
        require(acc_here == (1 if r["accepted"] else 0), f"Round {i}: acceptance flag mismatch")
        require(r["gate_rejected"] == details_here, f"Round {i}: gate rejection count mismatch")
        require(
            r["measured"] == rows_here + details_here + acc_here,
            f"Round {i}: measurements are not fully accounted for",
        )
        if i + 1 < len(rounds):
            require(r["accepted"] is True, f"Round {i}: a round without acceptance must be the last one")
    require(sum(r["measured"] for r in rounds) == c["measurements"], "Per-round measurements do not add up")
    require(c["measurements"] <= report["caps"]["max_measurements"], "More measurements than the cap allows")
    if report["stop_reason"] == "no_candidate_with_positive_measured_delta_k":
        require(len(rounds) >= 1 and rounds[-1]["accepted"] is False, "Stop reason contradicts the last round")
    sweep = (
        report["stop_reason"] == "no_candidate_with_positive_measured_delta_k"
        and rounds[-1]["not_examined"] == 0
        and rounds[-1]["dropped_by_candidate_cap"] == 0
    )
    require(report["final_sweep_complete"] == sweep, "final_sweep_complete flag mismatch")

    audit = report["audit"]
    if audit is not None:
        require(audit["measured"] == audit["audited"] - audit["untypable"], "Audit counts do not add up")
        require(
            audit["groups_total"] == audit["single_occurrence_groups"] + audit["groups_with_two_or_more_occurrences"],
            "Audit group counts do not add up",
        )
        require(audit["audited"] <= audit["single_occurrence_groups"], "Audit sample exceeds the population")
        require(
            audit["exhaustive"] == (audit["audited"] == audit["single_occurrence_groups"]),
            "Audit exhaustive flag mismatch",
        )
        if rounds and rounds[-1]["accepted"] is False and audit["shape_prefilter_violations"] == 0:
            # the audit groups without the shape pre-filter, the last round with it: same library
            last = rounds[-1]
            require(audit["occurrences"] == last["occurrences"], "Audit and last round differ in occurrences")
            require(
                audit["groups_with_two_or_more_occurrences"]
                == last["candidates"] + last["excluded_after_gate_rejection"] + last["untypable"],
                "Shape pre-filter changed the set of repeated groups",
            )
            require(
                audit["single_occurrence_groups"] == last["single_occurrence"] + last["pruned_unique_shape"],
                "Shape pre-filter changed the set of single-occurrence groups",
            )

    # per-library and cross-library breakdown
    for lib in report["libraries"]:
        i = lib["index"]
        mine = [d for d in decls if d["library"] == i]
        require(lib["user_theorems"] == len(mine), f"Library {i}: theorem count mismatch")
        require(
            lib["type_nodes_total"] == sum(d["type_nodes"] for d in mine),
            f"Library {i}: statement node total mismatch",
        )
        require(
            lib["value_nodes_total_before"] == sum(d["value_nodes_before"] for d in mine),
            f"Library {i}: proof node total mismatch",
        )
        require(
            lib["k_before"] == sum(d["type_nodes"] + d["value_nodes_before"] for d in mine),
            f"Library {i}: K_before mismatch",
        )
        require(
            lib["k_after_theorems"] == sum(d["type_nodes"] + d["value_nodes_after"] for d in mine),
            f"Library {i}: K_after_theorems mismatch",
        )
        single = sum(m["type_nodes"] + m["value_nodes_final"] for m in lemmas if m["libraries"] == [i])
        require(lib["lemma_cost_single_library"] == single, f"Library {i}: lemma cost mismatch")
        require(
            lib["k_after_attributed"] == lib["k_after_theorems"] + single,
            f"Library {i}: attributed K_after mismatch",
        )
        require(
            lib["accepted_motifs_single_library"] == sum(1 for m in accepted if m["libraries"] == [i]),
            f"Library {i}: motif count mismatch",
        )
        require(
            lib["measured_delta_k_single_library"]
            == sum(m["measured_delta_k"] for m in accepted if m["libraries"] == [i]),
            f"Library {i}: Delta_K mismatch",
        )
    cross = report["cross_library"]
    cross_cost = sum(m["type_nodes"] + m["value_nodes_final"] for m in lemmas if len(m["libraries"]) > 1)
    require(cross["lemma_cost_final"] == cross_cost, "Cross-library lemma cost mismatch")
    require(
        cross["accepted_motifs"] == sum(1 for m in accepted if m["cross_library"]),
        "Cross-library motif count mismatch",
    )
    require(
        cross["measured_delta_k"] == sum(m["measured_delta_k"] for m in accepted if m["cross_library"]),
        "Cross-library Delta_K mismatch",
    )
    require(c["accepted_cross_library"] == cross["accepted_motifs"], "counts.accepted_cross_library mismatch")
    require(
        sum(lib["k_before"] for lib in report["libraries"]) == report["k_before"],
        "Per-library K_before does not add up",
    )
    require(
        sum(lib["k_after_attributed"] for lib in report["libraries"]) + cross_cost == report["k_after"],
        "Per-library K_after plus cross-library lemma cost does not add up",
    )
    require(
        sum(lib["measured_delta_k_single_library"] for lib in report["libraries"]) + cross["measured_delta_k"]
        == report["delta_k_total"],
        "Per-library Delta_K plus cross-library Delta_K does not add up",
    )
    if report["k_before"] == 0:
        # no eligible theorems: K is zero on both sides and every ratio is exactly zero
        require(report["k_after"] == 0, "K_after must be zero when K_before is zero")
        require(Fraction(report["ratio_k_before_over_k_after_exact"]) == 0, "Exact ratio mismatch")
        require(Fraction(report["saving_fraction_exact"]) == 0, "Saving fraction mismatch")
    else:
        require(
            Fraction(report["ratio_k_before_over_k_after_exact"]) == Fraction(report["k_before"], report["k_after"]),
            "Exact ratio mismatch",
        )
        require(
            Fraction(report["saving_fraction_exact"]) == Fraction(report["delta_k_total"], report["k_before"]),
            "Saving fraction mismatch",
        )
    di1 = report["di1"]
    require(di1["all_admitted"] is True, "Library-level DI-1 verdict is not ADMITTED")
    require(
        set(di1["axiom_union_after"]).issubset(set(di1["axiom_union_before"])),
        "Axiom union grew although DI-1 reports ADMITTED",
    )
    require(di1["motifs_checked"] == len(accepted), "DI-1 motif count mismatch")
    require(
        di1["rewritten_declarations_checked"] == sum(len(m["hosts"]) for m in accepted),
        "DI-1 rewritten declaration count mismatch",
    )


def _post_process(
    raw: dict, caps: dict, toolchain: str, fault_injection: str | None, flag_tactic_noise: bool = False
) -> dict:
    n_libs = len(raw["libraries"])
    raw_decls = raw["declarations"]
    n_thms = int(raw["user_theorems"])
    thm_rows = raw_decls[:n_thms]
    lemma_rows = raw_decls[n_thms:]
    for d in thm_rows:
        require(d["is_lemma"] is False and len(d["libraries"]) == 1, "Malformed theorem record")
    for d in lemma_rows:
        require(d["is_lemma"] is True, "Malformed lemma record")

    declarations = [
        {
            "name": d["name"],
            "library": d["libraries"][0],
            "type_nodes": d["type_nodes"],
            "value_nodes_before": d["value_nodes_original"],
            "value_nodes_after": d["value_nodes"],
            "type_nodes_readback": d["type_nodes_readback"],
            "value_nodes_readback": d["value_nodes_readback"],
            "statement_equals_original": d["statement_equals_original"],
            "value_has_mdata": d["value_has_mdata"],
            "proof_subterm_occurrences": d["proof_subterm_occurrences"],
            "axioms": list(d["axioms"]),
            "rewrites": d["version"],
            "final_constant": d["constant"],
        }
        for d in thm_rows
    ]

    accepted = []
    for idx, a in enumerate(raw["accepted"]):
        libs = list(a["libraries"])
        by_lib = [0] * n_libs
        in_lemmas = 0
        for h in a["hosts"]:
            if h["is_lemma"]:
                in_lemmas += h["instances"]
            else:
                by_lib[h["libraries"][0]] += h["instances"]
        entry = dict(a)
        if flag_tactic_noise:
            entry["motif_head_constants"] = sorted(set(entry["motif_head_constants"]))
            diag = classify_kernel_heads(entry["motif_head_constants"])
            entry["likely_kernel_tactic_noise"] = diag["likely_kernel_tactic_noise"]
            entry["domain_head_ratio"] = diag["domain_head_ratio"]
        else:
            # without the opt-in flag the report stays byte-identical to earlier versions
            entry.pop("motif_head_constants", None)
        entry["index"] = idx
        entry["cross_library"] = len(libs) > 1
        entry["lemma_cost"] = a["type_nodes"] + a["value_nodes"]
        entry["instances_total"] = sum(h["instances"] for h in a["hosts"])
        entry["instances_by_library"] = by_lib
        entry["instances_in_lemmas"] = in_lemmas
        entry["di1"] = check_di1_motif_gate(a)
        require(
            entry["di1"]["admitted"] == a["di1_admitted"],
            f"Motif {idx}: the metaprogram's DI-1 verdict differs from the recomputed one",
        )
        del entry["di1_admitted"]
        accepted.append(entry)

    lemmas = []
    for idx, d in enumerate(lemma_rows):
        require(idx < len(accepted) and accepted[idx]["lemma"] == d["name"], "Lemma order mismatch")
        lemmas.append(
            {
                "name": d["name"],
                "libraries": list(d["libraries"]),
                "cross_library": len(d["libraries"]) > 1,
                "type_nodes": d["type_nodes"],
                "value_nodes_at_acceptance": d["value_nodes_original"],
                "value_nodes_final": d["value_nodes"],
                "type_nodes_readback": d["type_nodes_readback"],
                "value_nodes_readback": d["value_nodes_readback"],
                "axioms": list(d["axioms"]),
                "rewrites": d["version"],
                "final_constant": d["constant"],
            }
        )

    libraries = []
    for i, lib in enumerate(raw["libraries"]):
        mine = [d for d in declarations if d["library"] == i]
        k_b = sum(d["type_nodes"] + d["value_nodes_before"] for d in mine)
        k_a = sum(d["type_nodes"] + d["value_nodes_after"] for d in mine)
        single = sum(m["type_nodes"] + m["value_nodes_final"] for m in lemmas if m["libraries"] == [i])
        libraries.append(
            {
                "index": i,
                "root_module": lib["root_module"],
                "target_modules_count": lib["target_modules_count"],
                "user_theorems": len(mine),
                "type_nodes_total": sum(d["type_nodes"] for d in mine),
                "value_nodes_total_before": sum(d["value_nodes_before"] for d in mine),
                "k_before": k_b,
                "k_after_theorems": k_a,
                "lemma_cost_single_library": single,
                "k_after_attributed": k_a + single,
                "accepted_motifs_single_library": sum(1 for m in accepted if m["libraries"] == [i]),
                "measured_delta_k_single_library": sum(
                    m["measured_delta_k"] for m in accepted if m["libraries"] == [i]
                ),
            }
        )

    rows = [list(r) for r in raw["rejected_rows"]]
    i_est = REJECTED_COLUMNS.index("estimate")
    i_uid = REJECTED_COLUMNS.index("motif_uid")
    details = []
    for r in raw["rejected_details"]:
        entry = dict(r)
        # the diagnostic is surfaced on accepted motifs only; rejection records stay unchanged
        entry.pop("motif_head_constants", None)
        if entry["reason"] == "di1_axiom_inflation":
            entry["di1"] = check_di1_motif_gate(entry)
            require(
                entry["di1"]["admitted"] is False and entry["di1_admitted"] is False,
                "DI-1 rejection is not reproduced by the recomputed gate",
            )
            del entry["di1_admitted"]
        details.append(entry)

    k_before = int(raw["k_before"])
    k_after = int(raw["k_after"])
    if k_before == 0:
        # No eligible theorems (every target module excluded, or none present): a clean
        # zero-motif report, not a failure. The guards stay fail-closed in both directions.
        require(k_after == 0, "K_after must be zero when no theorem is eligible")
        ratio = Fraction(0)
        saving = Fraction(0)
    else:
        require(k_after > 0, "K_after must be positive")
        ratio = Fraction(k_before, k_after)
        saving = Fraction(k_before - k_after, k_before)

    union_before: set[str] = set()
    union_after: set[str] = set()
    last_new: dict[str, list[str]] = {}
    for a in accepted:
        for h in a["hosts"]:
            last_new[h["name"]] = list(h["new_axioms"])
        last_new[a["lemma"]] = list(a["lemma_axioms"])
    for d in declarations:
        union_before.update(d["axioms"])
        union_after.update(last_new.get(d["name"], d["axioms"]))
    for m in lemmas:
        union_after.update(last_new[m["name"]])
    lib_admitted = union_after.issubset(union_before) and all(a["di1"]["admitted"] for a in accepted)

    rounds = [dict(r) for r in raw["rounds"]]
    audit = raw["audit"]
    if audit is not None:
        audit = dict(audit)
        audit["exhaustive"] = audit["audited"] == audit["single_occurrence_groups"]

    report = {
        "schema_version": SCHEMA_VERSION,
        "toolchain": toolchain,
        "size_definition": "distinct subexpressions of the kernel term after removing mdata",
        "cost_definition": "sum over theorems of size(type) + size(value)",
        "caps": dict(caps),
        "fault_injection": fault_injection,
        "kernel_selftest": dict(raw["kernel_selftest"]),
        "libraries": libraries,
        "k_before": k_before,
        "k_after": k_after,
        "delta_k_total": k_before - k_after,
        "ratio_k_before_over_k_after_exact": frac_str(ratio),
        "ratio_k_before_over_k_after_decimal_6dp": _decimal_str(ratio, 6),
        "saving_fraction_exact": frac_str(saving),
        "saving_percent_decimal_3dp": _decimal_str(saving * 100, 3),
        "stop_reason": raw["stop_reason"],
        "final_sweep_complete": (
            raw["stop_reason"] == "no_candidate_with_positive_measured_delta_k"
            and rounds[-1]["not_examined"] == 0
            and rounds[-1]["dropped_by_candidate_cap"] == 0
        ),
        "accepted_motifs": accepted,
        "lemmas": lemmas,
        "declarations": declarations,
        "rounds": rounds,
        "rejected_columns": list(REJECTED_COLUMNS),
        "rejected_rows": rows,
        "rejected_details": details,
        "scan": dict(raw["scan"]),
        "counts": {
            "accepted_motifs": len(accepted),
            "accepted_cross_library": sum(1 for m in accepted if m["cross_library"]),
            "accepted_estimate_not_positive": sum(1 for m in accepted if m["estimate"] <= 0),
            "measurements": int(raw["measurements"]),
            "distinct_motifs_measured": int(raw["distinct_motifs_measured"]),
            "rejected_measured_not_positive": len(rows),
            "rejected_measured_not_positive_estimate_positive": sum(1 for r in rows if r[i_est] > 0),
            "rejected_measured_not_positive_estimate_not_positive": sum(1 for r in rows if r[i_est] <= 0),
            "distinct_motifs_rejected_measured_not_positive": len({r[i_uid] for r in rows}),
            "distinct_motifs_rejected_estimate_positive": len({r[i_uid] for r in rows if r[i_est] > 0}),
            "rejected_kernel": sum(1 for r in details if r["reason"] == "kernel_rejected"),
            "rejected_di1": sum(1 for r in details if r["reason"] == "di1_axiom_inflation"),
        },
        "cross_library": {
            "accepted_motifs": sum(1 for m in accepted if m["cross_library"]),
            "measured_delta_k": sum(m["measured_delta_k"] for m in accepted if m["cross_library"]),
            "lemma_cost_final": sum(m["type_nodes"] + m["value_nodes_final"] for m in lemmas if m["cross_library"]),
        },
        "di1": {
            "all_admitted": lib_admitted,
            "verdict": "ADMITTED" if lib_admitted else "AXIOM_INFLATION_DETECTED_REJECTED",
            "motifs_checked": len(accepted),
            "rewritten_declarations_checked": sum(len(a["hosts"]) for a in accepted),
            "axiom_union_before": sorted(union_before),
            "axiom_union_after": sorted(union_after),
        },
        "audit": audit,
        "readback": {
            "declarations_checked": len(raw_decls),
            "k_after_readback": sum(d["type_nodes_readback"] + d["value_nodes_readback"] for d in raw_decls),
        },
    }
    if k_before == 0:
        report["status"] = "no_eligible_theorems"
    validate_report(report)
    return report


def _run_lean_subprocess(
    cmd: list[str], cwd: Path, env: dict[str, str], timeout_seconds: int, label: str
) -> tuple[int, str, str]:
    """Runs a Lean/Lake command in its own process group; on timeout the whole group (including
    the lean processes that Lake starts) is killed and a RuntimeError is raised."""
    proc = subprocess.Popen(
        cmd,
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        start_new_session=True,
    )
    try:
        out, err = proc.communicate(timeout=timeout_seconds)
    except subprocess.TimeoutExpired as exc:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.communicate()
        raise RuntimeError(f"{label} timed out after {timeout_seconds}s") from exc
    return proc.returncode, out, err


def _library_build_dir(project_path: Path) -> Path:
    return project_path / ".lake" / "build" / "lib" / "lean"


def scan_motifs(
    libraries: list[tuple[Path, str]],
    *,
    min_tree_nodes: int = DEFAULT_MIN_TREE_NODES,
    max_rounds: int = DEFAULT_MAX_ROUNDS,
    max_measurements: int = DEFAULT_MAX_MEASUREMENTS,
    max_candidates_per_round: int = DEFAULT_MAX_CANDIDATES_PER_ROUND,
    audit_singles_cap: int = 0,
    fault_injection: str | None = None,
    build_first: bool = False,
    use_lake_env: bool = False,
    exclude_paths: Path | None = None,
    timeout_seconds: int = 3600,
    flag_tactic_noise: bool = False,
) -> dict:
    """
    Scans one or more compiled Lake libraries, given as (project_dir, root_module) pairs, for
    repeated sub-proof motifs and returns the report (schema `verge-m3-motif-v1`).
    Runs sequentially (`LEAN_NUM_THREADS=1`); Lake may update its configuration cache when
    obtaining the environment. `build_first` additionally builds the requested modules. The
    libraries must use the same toolchain. Lake dependencies are added to the search path.

    `max_rounds=0` only measures K. `audit_singles_cap=n` measures, on the final library, up
    to n of the groups with a single instance (which are never candidates), taken with a
    fixed stride. `fault_injection` selects one of the negative controls in FAULT_INJECTIONS.

    `flag_tactic_noise` annotates every accepted motif with its kernel head-constant
    signature (motif_head_constants) and the pure diagnostic classify_kernel_heads
    (likely_kernel_tactic_noise, domain_head_ratio) that separates single-tactic kernel
    expansions from genuine domain lemmas. It alters no score, no selection and no existing
    field; without it the report is byte-identical to earlier versions. A scan with no
    eligible theorems returns a clean zero-motif report with status "no_eligible_theorems".
    """
    require(len(libraries) >= 1, "At least one (project_dir, root_module) pair is required")
    for label, value in (
        ("min_tree_nodes", min_tree_nodes),
        ("max_rounds", max_rounds),
        ("max_measurements", max_measurements),
        ("max_candidates_per_round", max_candidates_per_round),
        ("audit_singles_cap", audit_singles_cap),
        ("timeout_seconds", timeout_seconds),
    ):
        require(isinstance(value, int) and not isinstance(value, bool), f"{label} must be an int, got {value!r}")
    require(timeout_seconds > 0, "timeout_seconds must be positive")
    require(isinstance(flag_tactic_noise, bool), f"flag_tactic_noise must be a bool, got {flag_tactic_noise!r}")
    require(min_tree_nodes >= 2, "min_tree_nodes must be at least 2")
    require(max_rounds >= 0 and max_measurements >= 0, "Caps must be non-negative")
    require(max_candidates_per_round >= 1, "max_candidates_per_round must be positive")
    require(audit_singles_cap >= 0, "audit_singles_cap must be non-negative")
    require(
        fault_injection is None or fault_injection in FAULT_INJECTIONS,
        f"Unknown fault injection: {fault_injection}",
    )

    resolved: list[tuple[Path, str]] = []
    toolchains: list[str] = []
    for project_dir, root_module in libraries:
        project_path = Path(project_dir).resolve()
        require(project_path.is_dir(), f"Lean project directory does not exist: {project_path}")
        require(
            _MODULE_RE.fullmatch(root_module) is not None,
            f"Invalid Lean module identifier: {root_module}",
        )
        tc_file = project_path / "lean-toolchain"
        require(tc_file.is_file(), f"Missing lean-toolchain in {project_path}")
        toolchains.append(tc_file.read_text(encoding="utf-8").strip())
        resolved.append((project_path, root_module))
    roots = [m for _, m in resolved]
    require(len(set(roots)) == len(roots), f"Root modules must be distinct: {roots}")
    require(
        len(set(toolchains)) == 1,
        f"All libraries must use the same Lean toolchain, got {sorted(set(toolchains))}",
    )

    require(shutil.which("lean") is not None, "`lean` is not on PATH")
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = "1"

    if build_first:
        for project_path, root_module in resolved:
            build_rc, build_out, build_err = _run_lean_subprocess(
                ["lake", "build", root_module], project_path, env, timeout_seconds, "lake build"
            )
            require(
                build_rc == 0,
                f"lake build {root_module} failed (rc={build_rc}): {build_err[-800:] or build_out[-800:]}",
            )

    for project_path, root_module in resolved:
        olean = _library_build_dir(project_path).joinpath(*root_module.split(".")).with_suffix(".olean")
        require(olean.is_file(), f"Library {root_module} is not built (missing {olean.name}); build it before scanning")

    # One metaprogram imports every root module: the search path is composed from the build
    # directory of every project; the project listed at the head is the working directory (it selects the
    # toolchain when `lean` is a toolchain launcher).
    excluded_modules: set[str] = set()
    excluded_prefixes: set[str] = set()
    if exclude_paths is not None:
        for raw_line in Path(exclude_paths).read_text(encoding="utf-8").splitlines():
            line = raw_line.strip()
            if not line or line.startswith("#"):
                continue
            path = Path(line)
            if path.is_absolute():
                matches = [path.relative_to(p) for p, _ in resolved if path.is_relative_to(p)]
                require(bool(matches), f"Excluded path is outside the project directories: {line}")
                path = matches[0]
            require(".." not in path.parts, f"Invalid excluded path: {line}")
            is_file = path.suffix == ".lean"
            require(not path.suffix or is_file, f"Excluded file must have .lean extension: {line}")
            if is_file:
                path = path.with_suffix("")
            module = ".".join(part for part in path.parts if part != ".")
            require(_MODULE_RE.fullmatch(module) is not None, f"Invalid excluded path: {line}")
            (excluded_modules if is_file else excluded_prefixes).add(module)

    paths = [str(_library_build_dir(p)) for p, _ in resolved]
    for project_path, _ in resolved:
        if use_lake_env or any((project_path / f"lakefile.{ext}").is_file() for ext in ("lean", "toml")):
            rc, out, err = _run_lean_subprocess(
                ["lake", "env", "printenv", "LEAN_PATH"], project_path, env, timeout_seconds, "lake env"
            )
            require(rc == 0, f"lake env failed (rc={rc}): {err[-800:] or out[-800:]}")
            paths.extend(out.strip().split(os.pathsep))
    paths.extend(env.get("LEAN_PATH", "").split(os.pathsep))
    env["LEAN_PATH"] = os.pathsep.join(dict.fromkeys(p for p in paths if p))

    caps = {
        "min_tree_nodes": min_tree_nodes,
        "max_rounds": max_rounds,
        "max_measurements": max_measurements,
        "max_candidates_per_round": max_candidates_per_round,
        "audit_singles_cap": audit_singles_cap,
    }
    script_src = (
        _LEAN_SCAN_TEMPLATE.replace("__IMPORTS__", "\n".join(f"import {m}" for m in roots))
        .replace("__LIB_ROOTS__", ", ".join(f"`{m}" for m in roots))
        .replace("__EXCLUDED_MODULES__", ", ".join(f"`{m}" for m in sorted(excluded_modules)))
        .replace("__EXCLUDED_PREFIXES__", ", ".join(f"`{m}" for m in sorted(excluded_prefixes)))
        .replace("__MIN_TREE_NODES__", str(min_tree_nodes))
        .replace("__MAX_ROUNDS__", str(max_rounds))
        .replace("__MAX_MEASUREMENTS__", str(max_measurements))
        .replace("__MAX_CANDIDATES__", str(max_candidates_per_round))
        .replace("__AUDIT_SINGLES__", str(audit_singles_cap))
        .replace("__FAULT_MODE__", str(FAULT_INJECTIONS[fault_injection] if fault_injection else 0))
    )
    with tempfile.TemporaryDirectory(prefix="verge_m3_motif_") as tmp_dir:
        script_path = Path(tmp_dir) / "VergeM3MotifScanRunner.lean"
        script_path.write_text(script_src, encoding="utf-8")
        rc, out, err = _run_lean_subprocess(
            ["lean", str(script_path)], resolved[0][0], env, timeout_seconds, "motif-scan metaprogram"
        )
        require(rc == 0, f"Lean M3 motif-scan metaprogram failed (rc={rc}): {(out + err)[:1500]}")

    raw_json = None
    for line in out.splitlines():
        if line.startswith(JSON_MARKER):
            raw_json = line[len(JSON_MARKER) :]
            break
    require(raw_json is not None, f"Scan metaprogram did not emit the {JSON_MARKER} marker")
    raw = json.loads(raw_json, parse_float=_reject_float)
    require(
        [lib["root_module"] for lib in raw["libraries"]] == roots,
        "Metaprogram reported a different library list",
    )
    return _post_process(raw, caps, toolchains[0], fault_injection, flag_tactic_noise=flag_tactic_noise)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Cross-library M3 factoring scanner: repeated sub-proof motifs under the DI-1 gate."
    )
    parser.add_argument(
        "--project",
        type=Path,
        action="append",
        required=True,
        help="Path to a compiled Lake project directory (repeat once per library).",
    )
    parser.add_argument(
        "--module",
        type=str,
        action="append",
        required=True,
        help="Root Lean module of the corresponding --project (e.g. VergeCore).",
    )
    parser.add_argument("--min-tree-nodes", type=int, default=DEFAULT_MIN_TREE_NODES)
    parser.add_argument("--max-rounds", type=int, default=DEFAULT_MAX_ROUNDS)
    parser.add_argument("--max-measurements", type=int, default=DEFAULT_MAX_MEASUREMENTS)
    parser.add_argument("--max-candidates-per-round", type=int, default=DEFAULT_MAX_CANDIDATES_PER_ROUND)
    parser.add_argument(
        "--audit-singles",
        type=int,
        default=0,
        help="Measure up to this many single-instance groups of the final library (0: no audit).",
    )
    parser.add_argument("--build", action="store_true", help="Run `LEAN_NUM_THREADS=1 lake build` before scanning.")
    parser.add_argument("--use-lake-env", action="store_true", help="Load the Lake environment for each project.")
    parser.add_argument("--exclude-paths", type=Path, help="File with project-relative Lean paths or directories to exclude.")
    parser.add_argument(
        "--flag-tactic-noise",
        action="store_true",
        help="Annotate every accepted motif with its kernel head-constant signature and the tactic-noise diagnostic.",
    )
    parser.add_argument("--timeout", type=int, default=3600, help="Timeout in seconds for each Lean/Lake command.")
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON report path.")
    args = parser.parse_args(argv)
    require(len(args.project) == len(args.module), "Give exactly one --module per --project")

    report = scan_motifs(
        list(zip(args.project, args.module)),
        min_tree_nodes=args.min_tree_nodes,
        max_rounds=args.max_rounds,
        max_measurements=args.max_measurements,
        max_candidates_per_round=args.max_candidates_per_round,
        audit_singles_cap=args.audit_singles,
        build_first=args.build,
        use_lake_env=args.use_lake_env,
        exclude_paths=args.exclude_paths,
        timeout_seconds=args.timeout,
        flag_tactic_noise=args.flag_tactic_noise,
    )
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(dumps_report(report) + "\n", encoding="utf-8")

    c = report["counts"]
    print(
        f"VERGE_M3_MOTIF_SCAN [{'+'.join(lib['root_module'] for lib in report['libraries'])}]: "
        f"K_before={report['k_before']} K_after={report['k_after']} "
        f"Delta_K={report['delta_k_total']} ratio={report['ratio_k_before_over_k_after_decimal_6dp']} "
        f"accepted={c['accepted_motifs']} cross_library={c['accepted_cross_library']} "
        f"rejected_measured_not_positive={c['rejected_measured_not_positive']} "
        f"(estimate_positive={c['rejected_measured_not_positive_estimate_positive']}) "
        f"rejected_kernel={c['rejected_kernel']} rejected_di1={c['rejected_di1']} "
        f"DI-1={report['di1']['verdict']} stop={report['stop_reason']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
