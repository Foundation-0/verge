"""
Kernel-certified transitive axiom pruning for compiled Lean 4 libraries (M9 v2).

For every theorem `T : ty := v` of the selected modules whose axiom set is non-empty, a sequence
of proof-term rewriting passes proposes a new proof term `v'`. A proposal counts only if

  1. the Lean kernel accepts the declaration `T' : ty := v'` (same statement, new proof), and
  2. `Lean.collectAxioms T'` is a strict subset of `Lean.collectAxioms T`.

Nothing a pass claims is trusted: a pass that produces a wrong term yields a kernel rejection and
zero reported reductions. The passes are

  P0   dead-code elimination: unused `let` / `have` bindings and beta-redexes whose bound
       variable is unused, iterated to a fixed point;
  P1   substitution of helper theorems of the target modules by their already certified
       improved proofs, in dependency order;
  P1X  the same substitution for helper theorems outside the target modules, which are
       processed on demand (their improved proofs exist only inside the runner's environment);
  P2   `Classical.X` replaced by `Decidable.X` when a `Decidable` instance that does not mention
       `Classical.propDecidable` is synthesizable, and `Classical.propDecidable p` replaced by
       such an instance;
  P3   a referenced theorem replaced by another theorem of the root module's transitive import
       closure with a syntactically equal statement and a strictly smaller axiom set, restricted
       to candidates visible from the theorem being rewritten;
  P4   propext elimination: rewriting steps that transport a proof along `propext h` are rebuilt
       from `Iff` congruence lemmas (not attempted when the statement itself carries propext or
       is an equality of propositions).

After all passes, every certified reduction (of a target constant or of an external helper) is
re-checked independently of `Lean.collectAxioms`: both axiom sets are recomputed by a direct walk
over the declarations of the kernel environment (`Lean.collectAxioms` reads per-module axiom
summaries for imported constants instead), and the statement and universe parameters of the new
declaration are compared with those of the original by `Expr.equal`. Any disagreement, or a
certified reduction that was not re-checked, makes the run fail.

Mechanics are those of `verge.lean_axiom_auditor`: a Lean metaprogram is written to a temporary
directory, run with `LEAN_NUM_THREADS=1 lake env lean` against the compiled Lake project, and
reports one JSON line. The Lean process runs in its own process group, which is killed as a whole
on timeout. The target project is never written to. Only exact integers are computed.

Each theorem record lists the constant-level substitutions of the kept rewrites as
`substitutions` (`{pass, from, to}`): for P2 the classical constant and its decidable
replacement, for P3 the tainted theorem and the same-statement alternative, and for P1/P1X the
helper whose certified improved proof was used (`from` and `to` are then the same name).

A certified reduction shows that a kernel-checked proof of the same statement with the smaller
axiom set exists. It does not show that the remaining axioms are necessary, and the absence of a
reduction does not show that an axiom is essential.
"""

from __future__ import annotations

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile

from verge.exact import require

JSON_MARKER = "VERGE_M9V2_PRUNE_JSON:"
SCHEMA_VERSION = "verge-m9v2-prune-v1"

ALL_PASSES = ("P0", "P1", "P1X", "P2", "P3", "P4")
STAGE_ORDER = ("UNSOUND",) + ALL_PASSES

# Test-only pseudo-pass understood by the metaprogram: P3 candidates are no longer restricted to
# the import closure and to earlier declarations. Used by a negative control only.
_P3_SCOPE_OFF = "P3LEAK"

BLAME_TOP = 25

_LEAN_PRUNE_TEMPLATE = r"""
import Lean
import __IMPORT__

open Lean Meta Elab Command

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option autoImplicit false
set_option linter.unusedVariables false

namespace VergeM9Prune

universe u

/-! Helper lemmas used by the Iff translation. All are term-mode proofs; the driver refuses to
run unless `Lean.collectAxioms` returns the empty set for every one of them. -/

theorem hRefl (a : Prop) : a ↔ a := Iff.intro (fun h => h) (fun h => h)
theorem hSymm (a b : Prop) (h : a ↔ b) : b ↔ a := Iff.intro h.mpr h.mp
theorem hTrans (a b c : Prop) (h₁ : a ↔ b) (h₂ : b ↔ c) : a ↔ c :=
  Iff.intro (fun x => h₂.mp (h₁.mp x)) (fun x => h₁.mpr (h₂.mpr x))
theorem hOfEq (a b : Prop) (h : a = b) : a ↔ b :=
  @Eq.rec Prop a (fun x _ => a ↔ x) (hRefl a) b h
theorem hAnd (a c b d : Prop) (h₁ : a ↔ c) (h₂ : b ↔ d) : (a ∧ b) ↔ (c ∧ d) :=
  Iff.intro (fun x => And.intro (h₁.mp x.left) (h₂.mp x.right))
    (fun x => And.intro (h₁.mpr x.left) (h₂.mpr x.right))
theorem hOr (a c b d : Prop) (h₁ : a ↔ c) (h₂ : b ↔ d) : (a ∨ b) ↔ (c ∨ d) :=
  Iff.intro (fun x => Or.elim x (fun y => Or.inl (h₁.mp y)) (fun y => Or.inr (h₂.mp y)))
    (fun x => Or.elim x (fun y => Or.inl (h₁.mpr y)) (fun y => Or.inr (h₂.mpr y)))
theorem hNot (a b : Prop) (h : a ↔ b) : (¬ a) ↔ (¬ b) :=
  Iff.intro (fun na y => na (h.mpr y)) (fun nb x => nb (h.mp x))
theorem hImp (a c b d : Prop) (h₁ : a ↔ c) (h₂ : b ↔ d) : (a → b) ↔ (c → d) :=
  Iff.intro (fun f x => h₂.mp (f (h₁.mpr x))) (fun f x => h₂.mpr (f (h₁.mp x)))
theorem hImpCtx (a c b d : Prop) (h₁ : a ↔ c) (h₂ : c → (b ↔ d)) : (a → b) ↔ (c → d) :=
  Iff.intro (fun f x => (h₂ x).mp (f (h₁.mpr x)))
    (fun f x => (h₂ (h₁.mp x)).mpr (f (h₁.mp x)))
theorem hIff (a c b d : Prop) (h₁ : a ↔ c) (h₂ : b ↔ d) : (a ↔ b) ↔ (c ↔ d) :=
  Iff.intro (fun f => hTrans c a d (hSymm a c h₁) (hTrans a b d f h₂))
    (fun f => hTrans a c b h₁ (hTrans c d b f (hSymm b d h₂)))
theorem hForall (α : Sort u) (p q : α → Prop) (h : ∀ x, p x ↔ q x) : (∀ x, p x) ↔ (∀ x, q x) :=
  Iff.intro (fun f x => (h x).mp (f x)) (fun f x => (h x).mpr (f x))
theorem hExists (α : Sort u) (p q : α → Prop) (h : ∀ x, p x ↔ q x) :
    (Exists p) ↔ (Exists q) :=
  Iff.intro (fun e => Exists.elim e (fun x hx => Exists.intro x ((h x).mp hx)))
    (fun e => Exists.elim e (fun x hx => Exists.intro x ((h x).mpr hx)))
theorem hTrueIntro (a : Prop) (h : a) : a ↔ True := Iff.intro (fun _ => True.intro) (fun _ => h)
theorem hFalseIntro (a : Prop) (h : ¬ a) : a ↔ False :=
  Iff.intro (fun x => h x) (fun x => False.elim x)
theorem hOfIffTrue (a : Prop) (h : a ↔ True) : a := h.mpr True.intro
theorem hOfIffFalse (a : Prop) (h : a ↔ False) : ¬ a := h.mp
theorem hMp (a b : Prop) (h : a ↔ b) (x : a) : b := h.mp x
theorem hMpr (a b : Prop) (h : a ↔ b) (x : b) : a := h.mpr x
theorem hItePos (α : Sort u) (c : Prop) (inst : Decidable c) (a b : α) (h : c ↔ True) :
    @ite α c inst a b = a :=
  @ite_eq_left c inst (h.mpr True.intro) α a b
theorem hIteNeg (α : Sort u) (c : Prop) (inst : Decidable c) (a b : α) (h : c ↔ False) :
    @ite α c inst a b = b :=
  @ite_eq_right c inst h.mp α a b
theorem hDitePos (α : Sort u) (c : Prop) (inst : Decidable c) (t : c → α) (e : ¬ c → α)
    (h : c ↔ True) : @dite α c inst t e = t (h.mpr True.intro) :=
  @dite_eq_left c inst (h.mpr True.intro) α t e
theorem hDiteNeg (α : Sort u) (c : Prop) (inst : Decidable c) (t : c → α) (e : ¬ c → α)
    (h : c ↔ False) : @dite α c inst t e = e h.mp :=
  @dite_eq_right c inst h.mp α t e
theorem hIteCongr (α : Sort u) (b c : Prop) (x y x' y' : α) (s : Decidable b) (inst : Decidable c)
    (h₁ : b ↔ c) (h₂ : c → x = x') (h₃ : ¬ c → y = y') :
    @ite α b s x y = @ite α c inst x' y' :=
  @Decidable.byCases c (@ite α b s x y = @ite α c inst x' y') inst
    (fun hc => Eq.trans (@ite_eq_left b s (h₁.mpr hc) α x y)
      (Eq.trans (h₂ hc) (Eq.symm (@ite_eq_left c inst hc α x' y'))))
    (fun hc => Eq.trans (@ite_eq_right b s (fun hb => hc (h₁.mp hb)) α x y)
      (Eq.trans (h₃ hc) (Eq.symm (@ite_eq_right c inst hc α x' y'))))
theorem hIteCondCongr (α : Sort u) (b c : Prop) (s : Decidable b) (inst : Decidable c) (x y : α)
    (h₁ : b ↔ c) : @ite α b s x y = @ite α c inst x y :=
  hIteCongr α b c x y x y s inst h₁ (fun _ => rfl) (fun _ => rfl)
theorem hDiteCongr (b c : Prop) (α : Sort u) (s : Decidable b) (inst : Decidable c)
    (x : b → α) (x' : c → α) (y : ¬ b → α) (y' : ¬ c → α) (h₁ : b ↔ c)
    (h₂ : ∀ h : c, x (h₁.mpr h) = x' h) (h₃ : ∀ h : ¬ c, y (fun hb => h (h₁.mp hb)) = y' h) :
    @dite α b s x y = @dite α c inst x' y' :=
  @Decidable.byCases c (@dite α b s x y = @dite α c inst x' y') inst
    (fun hc => Eq.trans (@dite_eq_left b s (h₁.mpr hc) α x y)
      (Eq.trans (h₂ hc) (Eq.symm (@dite_eq_left c inst hc α x' y'))))
    (fun hc => Eq.trans (@dite_eq_right b s (fun hb => hc (h₁.mp hb)) α x y)
      (Eq.trans (h₃ hc) (Eq.symm (@dite_eq_right c inst hc α x' y'))))

theorem hDecideCongr (p q : Prop) (h : p ↔ q) (i₁ : Decidable p) (i₂ : Decidable q) :
    @decide p i₁ = @decide q i₂ :=
  @Decidable.byCases q (@decide p i₁ = @decide q i₂) i₂
    (fun hq => Eq.trans (@decide_eq_true p i₁ (h.mpr hq)) (Eq.symm (@decide_eq_true q i₂ hq)))
    (fun hq => Eq.trans (@decide_eq_false p i₁ (fun hp => hq (h.mp hp)))
      (Eq.symm (@decide_eq_false q i₂ hq)))

def helperNames : Array Name :=
  #[``hRefl, ``hSymm, ``hTrans, ``hOfEq, ``hAnd, ``hOr, ``hNot, ``hImp, ``hImpCtx, ``hIff,
    ``hForall, ``hExists, ``hTrueIntro, ``hFalseIntro, ``hOfIffTrue, ``hOfIffFalse, ``hMp, ``hMpr,
    ``hItePos, ``hIteNeg, ``hDitePos, ``hDiteNeg, ``hIteCongr, ``hIteCondCongr, ``hDiteCongr,
    ``hDecideCongr]

/-! Configuration and records. -/

structure Cfg where
  rootMod : Name
  prefixes : Array Name
  passes : Array String
  unsound : Bool

def Cfg.on (c : Cfg) (p : String) : Bool := c.passes.contains p

structure StageRec where
  pass : String
  accepted : Bool
  kept : Bool
  improved : Bool
  reason : String
  axBefore : Array Name
  axioms : Array Name
  subs : Array (Name × Name) := #[]

structure ThmRec where
  name : Name
  module : String
  isTarget : Bool
  hasRange : Bool
  before : Array Name
  after : Array Name
  stmtAxioms : Array Name
  stmtPropEq : Bool
  stages : Array StageRec
  deadAfterDce : Array String
  blame : Array (Name × Array (Name × String))
  kind : String
  giveUps : Array String

structure St where
  axCache : Std.HashMap Name (Array Name) := {}
  subst : Std.HashMap Name Name := {}
  companion : Std.HashMap Name (Name × Nat) := {}
  origin : Std.HashMap Name Name := {}
  counter : Nat := 0
  giveUp : Std.HashMap String Nat := {}
  companionGiveUp : Std.HashMap String Nat := {}
  lastGiveUp : Array String := #[]
  curGiveUps : Array String := #[]
  propDef : Std.HashMap Name Bool := {}
  companionFail : Std.HashMap Name String := {}
  fired : Nat := 0
  inTarget : Bool := false
  typeIndex : Option (Std.HashMap UInt64 (Array Name)) := none
  subsLog : Array (Name × Name) := #[]
  closures : Std.HashMap Nat (Std.HashSet Nat) := {}

abbrev M := StateRefT St MetaM

def sortNames (a : Array Name) : Array Name := a.qsort fun x y => x.toString < y.toString

def isSubset (a b : Array Name) : Bool := a.all fun x => b.contains x

def strictSubset (a b : Array Name) : Bool := isSubset a b && a.size < b.size

def axiomsOf (c : Name) : M (Array Name) := do
  if let some a := (← get).axCache[c]? then return a
  let a := sortNames (← Lean.collectAxioms c)
  modify fun s => { s with axCache := s.axCache.insert c a }
  return a

def exprAxioms (es : Array Expr) : M (Array Name) := do
  let mut acc : NameSet := {}
  for e in es do
    for c in e.getUsedConstants do
      for a in (← axiomsOf c) do
        acc := acc.insert a
  return sortNames acc.toArray

def kernelExKind : Kernel.Exception → String
  | .unknownConstant .. => "unknownConstant"
  | .alreadyDeclared .. => "alreadyDeclared"
  | .declTypeMismatch .. => "declTypeMismatch"
  | .declHasMVars .. => "declHasMVars"
  | .declHasFVars .. => "declHasFVars"
  | .funExpected .. => "funExpected"
  | .typeExpected .. => "typeExpected"
  | .letTypeMismatch .. => "letTypeMismatch"
  | .exprTypeMismatch .. => "exprTypeMismatch"
  | .appTypeMismatch .. => "appTypeMismatch"
  | .invalidProj .. => "invalidProj"
  | .thmTypeIsNotProp .. => "thmTypeIsNotProp"
  | .other .. => "other"
  | .deterministicTimeout => "deterministicTimeout"
  | .excessiveMemory => "excessiveMemory"
  | .deepRecursion => "deepRecursion"
  | .interrupted => "interrupted"

/-- Hand a theorem declaration to the kernel. `none` means the kernel accepted it and the
environment now contains it; `some reason` means it was rejected and the environment is unchanged. -/
def kernelAdd (name : Name) (lps : List Name) (type value : Expr) : M (Option String) := do
  let env ← getEnv
  let opts ← getOptions
  let decl := Declaration.thmDecl { name := name, levelParams := lps, type := type, value := value }
  match env.addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl none with
  | .ok env' =>
    setEnv env'
    return none
  | .error ex => return some (kernelExKind ex)

def freshName (tag : String) (orig : Name) : M Name := do
  let n := (← get).counter
  let nm := Name.mkNum (Name.mkStr `VergeM9Prune.Gen tag) n
  modify fun s => { s with counter := n + 1, origin := s.origin.insert nm orig }
  return nm

/-! P0: dead-code elimination on the kernel term. -/

abbrev DceM := StateM (Std.HashMap Expr Expr)

partial def dceCore (e : Expr) : DceM Expr := do
  match e with
  | .bvar .. | .fvar .. | .mvar .. | .sort .. | .const .. | .lit .. => return e
  | _ =>
    if let some r := (← get)[e]? then return r
    let r ← match e with
      | .letE n t v b nd => do
        let b' ← dceCore b
        if !b'.hasLooseBVar 0 then pure (b'.lowerLooseBVars 1 1)
        else pure (.letE n (← dceCore t) (← dceCore v) b' nd)
      | .app f a => do
        let f' ← dceCore f
        match f' with
        | .lam _ _ body _ =>
          if !body.hasLooseBVar 0 then pure (body.lowerLooseBVars 1 1)
          else pure (.app f' (← dceCore a))
        | _ => pure (.app f' (← dceCore a))
      | .lam n t b bi => pure (.lam n (← dceCore t) (← dceCore b) bi)
      | .forallE n t b bi => pure (.forallE n (← dceCore t) (← dceCore b) bi)
      | .mdata d b => pure (.mdata d (← dceCore b))
      | .proj s i b => pure (.proj s i (← dceCore b))
      | e => pure e
    modify fun m => m.insert e r
    return r

/-- Remove `let`/`have` bindings whose body does not use the bound variable and beta-redexes
whose bound variable is unused, bottom-up, repeated until nothing changes. -/
partial def dce (e : Expr) : Expr :=
  let e' := Id.run ((dceCore e).run' {})
  if e' == e then e else dce e'

/-! Lockstep binder scan (same traversal as the M9 auditor). -/

private def stripMData : Expr → Expr
  | .mdata _ e => stripMData e
  | e => e

partial def unusedPropHyps (ty val : Expr) (fvars : Array Expr) (acc : Array String) :
    MetaM (Array String) := do
  match stripMData ty, stripMData val with
  | .forallE n dom body bi, .lam _ _ valBody _ =>
    let domInst := dom.instantiateRev fvars
    let isP ← try Meta.isProp domInst catch _ => pure false
    let acc1 := if isP && !body.hasLooseBVar 0 && !valBody.hasLooseBVar 0 then acc.push n.toString else acc
    Meta.withLocalDecl n bi domInst fun fvar =>
      unusedPropHyps body valBody (fvars.push fvar) acc1
  | _, _ => pure acc

/-! P4: propext elimination by Iff translation. -/

def giveUp {α : Type} (key : String) : M α := do
  modify fun s => { s with lastGiveUp := #[key] }
  throwError "VERGE_P4_GIVEUP"

def giveUpMany {α : Type} (keys : Array String) : M α := do
  modify fun s => { s with lastGiveUp := keys }
  throwError "VERGE_P4_GIVEUP"

def origOf (c : Name) : M Name := return (← get).origin.getD c c

/-- Record a constant-level substitution made by the pass that is currently running. -/
def logSubst (a b : Name) : M Unit :=
  modify fun s => if s.subsLog.contains (a, b) then s else { s with subsLog := s.subsLog.push (a, b) }

/-- A theorem, or a definition whose type is a proposition (for example the `._f` functional of a
structurally recursive theorem). Both are proofs, so both can be replaced by another proof of the
same statement without affecting typing. -/
def proofConst? (c : Name) : M (Option TheoremVal) := do
  match (← getEnv).find? c with
  | some (.thmInfo tv) => return some tv
  | some (.defnInfo dv) =>
    let isP ← match (← get).propDef[c]? with
      | some b => pure b
      | none => do
        let b ← try Meta.isProp dv.type catch _ => pure false
        modify fun s => { s with propDef := s.propDef.insert c b }
        pure b
    if isP then
      return some { name := c, levelParams := dv.levelParams, type := dv.type, value := dv.value }
    else return none
  | _ => return none

def headKey (e : Expr) : String :=
  match e.getAppFn with
  | .const c _ => c.toString
  | .fvar _ => "<fvar>"
  | .lam .. => "<lam>"
  | .letE .. => "<let>"
  | .proj .. => "<proj>"
  | .mvar .. => "<mvar>"
  | .bvar .. => "<bvar>"
  | .sort .. => "<sort>"
  | .forallE .. => "<forall>"
  | .lit .. => "<lit>"
  | .mdata .. => "<mdata>"
  | .app .. => "<app>"

def carriesPropext (c : Name) : M Bool := return (← axiomsOf c).contains ``propext

def isTainted (e : Expr) : M Bool := do
  for c in e.getUsedConstants do
    if (← carriesPropext c) then return true
  return false

structure IffPrf where
  lhs : Expr
  rhs : Expr
  proof : Expr

def mkRefl (a : Expr) : IffPrf := IffPrf.mk (a) (a) (mkApp (mkConst ``hRefl) a)

def mkSymm (r : IffPrf) : IffPrf :=
  IffPrf.mk (r.rhs) (r.lhs) (mkApp3 (mkConst ``hSymm) r.lhs r.rhs r.proof)

def mkTrans (r₁ r₂ : IffPrf) : IffPrf :=
  IffPrf.mk (r₁.lhs) (r₂.rhs) (mkApp5 (mkConst ``hTrans) r₁.lhs r₁.rhs r₂.rhs r₁.proof r₂.proof)

partial def stripWrap (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``id 2 then stripWrap e.appArg!
  else if e.isHeadBetaTarget then stripWrap e.headBeta
  else e

partial def instPis (e : Expr) (xs : Array Expr) (i : Nat := 0) : Expr :=
  if i < xs.size then
    match e.consumeMData with
    | .forallE _ _ b _ => instPis (b.instantiate1 xs[i]!) xs (i + 1)
    | e' => e'
  else e

def eqSides (e : Expr) : M (Expr × Expr × Expr) := do
  let t := (← instantiateMVars (← inferType e)).consumeMData
  if let some r := t.eq? then return r
  let t ← whnf t
  if let some r := t.eq? then return r
  giveUp s!"not-an-eq:{headKey e}"

mutual

/-- `e : f = g` where `f ys` and `g ys` are propositions. Returns a proof of `f ys ↔ g ys`. -/
partial def toIffApp (e0 : Expr) (ys : Array Expr) : M IffPrf := do
  let e := stripWrap e0
  let (_, f, g) ← eqSides e
  let lhs := (mkAppN f ys).headBeta
  let rhs := (mkAppN g ys).headBeta
  if !(← isTainted e) then
    let mut prf := e
    for y in ys do
      prf ← mkCongrFun prf y
    return IffPrf.mk lhs rhs (mkApp3 (mkConst ``hOfEq) lhs rhs prf)
  if let .letE n t v b _ := e then
    if (← isTainted v) then
      return ← toIffApp (b.instantiate1 v) ys
    return ← withLetDecl n t v fun x => do
      let r ← toIffApp (b.instantiate1 x) ys
      return IffPrf.mk lhs rhs (← mkLetFVars #[x] r.proof)
  let args := e.getAppArgs
  let .const c ls := e.getAppFn | giveUp s!"eq-proof:{headKey e}"
  match c, args.size with
  | ``propext, 3 =>
    unless ys.isEmpty do giveUp "eq-proof:propext-applied"
    return IffPrf.mk lhs rhs (args[2]!)
  | ``Eq.refl, 2 => return mkRefl lhs
  | ``rfl, 2 => return mkRefl lhs
  | ``Eq.symm, 4 => return mkSymm (← toIffApp args[3]! ys)
  | ``Eq.trans, 6 => return mkTrans (← toIffApp args[4]! ys) (← toIffApp args[5]! ys)
  | ``congrArg, 6 =>
    congThroughFn args[0]! args[2]! args[3]!
      (fun z => (mkAppN (mkApp args[4]! z) ys).headBeta) args[5]!
  | ``congrFun, 6 => toIffApp args[4]! (#[args[5]!] ++ ys)
  | ``congrFun', 6 => toIffApp args[4]! (#[args[5]!] ++ ys)
  | ``congr, 8 =>
    let r₁ ← toIffApp args[6]! (#[args[4]!] ++ ys)
    let r₂ ← congThroughFn args[0]! args[4]! args[5]!
      (fun z => (mkAppN (mkApp args[3]! z) ys).headBeta) args[7]!
    return mkTrans r₁ r₂
  | ``funext, 5 =>
    if ys.isEmpty then giveUp "eq-proof:funext-unapplied"
    toIffApp (mkApp args[4]! ys[0]!).headBeta (ys.extract 1 ys.size)
  | ``eq_true, 2 =>
    unless ys.isEmpty do giveUp "eq-proof:eq_true-applied"
    return IffPrf.mk lhs rhs (mkApp2 (mkConst ``hTrueIntro) args[0]! args[1]!)
  | ``eq_false, 2 =>
    unless ys.isEmpty do giveUp "eq-proof:eq_false-applied"
    return IffPrf.mk lhs rhs (mkApp2 (mkConst ``hFalseIntro) args[0]! args[1]!)
  | ``eq_false', 2 =>
    unless ys.isEmpty do giveUp "eq-proof:eq_false-applied"
    return IffPrf.mk lhs rhs (mkApp2 (mkConst ``hFalseIntro) args[0]! args[1]!)
  | ``eq_true_of_decide, 3 =>
    unless ys.isEmpty do giveUp "eq-proof:eq_true_of_decide-applied"
    return IffPrf.mk lhs rhs (mkApp2 (mkConst ``hTrueIntro) args[0]! (mkApp3 (mkConst ``of_decide_eq_true) args[0]! args[1]! args[2]!))
  | ``eq_false_of_decide, 3 =>
    unless ys.isEmpty do giveUp "eq-proof:eq_false_of_decide-applied"
    return IffPrf.mk lhs rhs (mkApp2 (mkConst ``hFalseIntro) args[0]! (mkApp3 (mkConst ``of_decide_eq_false) args[0]! args[1]! args[2]!))
  | ``implies_congr, 6 =>
    unless ys.isEmpty && ls == [Level.zero, Level.zero] do giveUp "eq-proof:implies_congr-nonprop"
    let r₁ ← toIffApp args[4]! #[]
    let r₂ ← toIffApp args[5]! #[]
    return IffPrf.mk lhs rhs (mkApp6 (mkConst ``hImp) r₁.lhs r₁.rhs r₂.lhs r₂.rhs r₁.proof r₂.proof)
  | ``implies_congr_ctx, 6 =>
    unless ys.isEmpty do giveUp "eq-proof:implies_congr_ctx-applied"
    let r₁ ← toIffApp args[4]! #[]
    let prf₂ ← withLocalDeclD `h args[1]! fun hx => do
      let r₂ ← toIffApp (mkApp args[5]! hx).headBeta #[]
      mkLambdaFVars #[hx] r₂.proof
    return IffPrf.mk lhs rhs (mkApp6 (mkConst ``hImpCtx) args[0]! args[1]! args[2]! args[3]! r₁.proof prf₂)
  | ``forall_congr, 4 =>
    unless ys.isEmpty do giveUp "eq-proof:forall_congr-applied"
    let prf ← withLocalDeclD `a args[0]! fun a => do
      let r ← toIffApp (mkApp args[3]! a).headBeta #[]
      mkLambdaFVars #[a] r.proof
    return IffPrf.mk lhs rhs (mkApp4 (mkConst ``hForall ls) args[0]! args[1]! args[2]! prf)
  | _, _ =>
    if ys.isEmpty then
      if let some (comp, arity) := (← get).companion[c]? then
        if arity == args.size then
          return IffPrf.mk lhs rhs (mkAppN (mkConst comp ls) args)
      -- `decide` on an equality of propositions, decided through the instance for `↔`
      if c == ``of_decide_eq_true && args.size == 3 then
        if args[1]!.isAppOfArity ``instDecidableEqOfIff 3 then
          let ia := args[1]!.getAppArgs
          let iffTy := mkApp2 (mkConst ``Iff) ia[0]! ia[1]!
          return IffPrf.mk lhs rhs (mkApp3 (mkConst ``of_decide_eq_true) iffTy ia[2]! (stripWrap args[2]!))
      -- consumers whose result is itself an equality of propositions
      if c == ``of_eq_true && args.size == 2 then
        let (r, _) ← eqEqToIffIff args[1]!
        unless r.rhs.isConstOf ``True do giveUp "eq-eq:of_eq_true-rhs"
        return IffPrf.mk lhs rhs (mkApp2 (mkConst ``hOfIffTrue) r.lhs r.proof)
      if c == ``Eq.mpr && args.size == 4 && ls == [Level.zero] then
        -- Eq.mpr : (X = Y) → Y → X, with X the equality of propositions being proved
        let (r, rhsIsEq) ← eqEqToIffIff args[2]!
        let p₂ ← if rhsIsEq then (do let r₂ ← toIffApp args[3]! #[]; pure r₂.proof) else pure args[3]!
        return IffPrf.mk lhs rhs (mkApp4 (mkConst ``hMpr) r.lhs r.rhs r.proof p₂)
      -- eliminators whose motive ends in an equality of propositions
      if c == ``Eq.ndrec && args.size ≥ 6 then
        return IffPrf.mk lhs rhs (← eqRecToIff false ls args)
      if c == ``Eq.rec && args.size ≥ 6 then
        return IffPrf.mk lhs rhs (← eqRecToIff true ls args)
      if isCasesOnRecursor (← getEnv) c then
        if let .str ind _ := c then
          if let some (.inductInfo iv) := (← getEnv).find? ind then
            let mpos := iv.numParams
            let minorStart := iv.numParams + 1 + iv.numIndices + 1
            if args.size ≥ minorStart + iv.numCtors then
              let mut args' := args
              args' := args'.set! mpos (← retargetMotive args[mpos]!)
              for i in [minorStart:minorStart + iv.numCtors] do
                args' := args'.set! i (← translateMinor args[i]!)
              return IffPrf.mk lhs rhs (mkAppN (mkConst c ls) args')
      if let some app ← matchMatcherApp? e then
        let motive ← retargetMotive app.motive
        let alts ← app.alts.mapM translateMinor
        return IffPrf.mk lhs rhs ({ app with motive := motive, alts := alts }.toExpr)
    giveUp s!"eq-proof:{← origOf c}"

/-- `fun xs => ∀ ys, @Eq Prop a b` becomes `fun xs => ∀ ys, a ↔ b`. -/
partial def retargetMotive (motive : Expr) : M Expr :=
  lambdaTelescope motive fun xs body =>
    forallTelescope body fun zs concl => do
      let some (α, a, b) := concl.consumeMData.headBeta.eq? | giveUp "motive:not-an-eq"
      unless α.isProp do giveUp "motive:not-a-prop-eq"
      mkLambdaFVars xs (← mkForallFVars zs (mkApp2 (mkConst ``Iff) a b))

/-- A minor premise proving `∀ zs, a = b` becomes a proof of `∀ zs, a ↔ b`. -/
partial def translateMinor (prf : Expr) : M Expr := do
  let ty ← inferType prf
  forallTelescopeReducing ty fun zs _ => do
    let r ← toIffApp (prf.beta zs) #[]
    mkLambdaFVars zs r.proof

/-- `Eq.ndrec` / `Eq.rec` whose result is an equality of propositions. Either a congruence in
disguise (the minor premise is `Eq.refl`), or a transport whose motive is retargeted. -/
partial def eqRecToIff (isRec : Bool) (ls : List Level) (args : Array Expr) : M Expr := do
  -- Eq.ndrec: α a motive m b h ; Eq.rec: α a motive refl b t
  let α := args[0]!
  let a := args[1]!
  let b := args[4]!
  let h := args[5]!
  let extra := args.extract 6 args.size
  let motive1 ← if isRec then
      match args[2]! with
      | .lam n t (.lam _ _ body _) bi =>
        if body.hasLooseBVar 0 then giveUp "eq-proof:Eq.rec-dependent-motive"
        pure (Expr.lam n t (body.lowerLooseBVars 1 1) bi)
      | _ => giveUp "eq-proof:Eq.rec-motive-shape"
    else pure args[2]!
  let minor := stripWrap (mkAppN args[3]! extra).headBeta
  if minor.isAppOfArity ``Eq.refl 2 || minor.isAppOfArity ``rfl 2 then
    let ctx (z : Expr) : Expr :=
      let t := (instPis (mkApp motive1 z).headBeta extra).headBeta
      match t.eq? with
      | some (_, _, r) => r
      | none => t
    let probe := (instPis (mkApp motive1 a).headBeta extra).headBeta
    if probe.eq?.isSome then
      let r ← congThroughFn α a b ctx h
      return r.proof
  let motive' ← retargetMotive args[2]!
  let minor' ← translateMinor args[3]!
  return mkAppN (mkConst (if isRec then ``Eq.rec else ``Eq.ndrec) ls)
    (#[α, a, motive', minor', b, h] ++ extra)

/-- `h : (a = b) = r` with `a b : Prop` and `r` either `True` or another equality of propositions
`c = d`. Returns a proof of `(a ↔ b) ↔ True`, respectively `(a ↔ b) ↔ (c ↔ d)`. -/
partial def eqEqToIffIff (h0 : Expr) : M (IffPrf × Bool) := do
  let h := stripWrap h0
  let args := h.getAppArgs
  let .const c _ := h.getAppFn | giveUp s!"eq-eq:{headKey h}"
  let components (hf : Expr) : M (Option IffPrf) := do
    -- hf : @Eq Prop a = @Eq Prop a'
    let hf := stripWrap hf
    if hf.isAppOfArity ``congrArg 6 then
      let fa := hf.getAppArgs
      if fa[4]!.isAppOfArity ``Eq 1 && fa[4]!.appArg!.isProp then
        return some (← toIffApp fa[5]! #[])
    return none
  match c, args.size with
  | ``Eq.trans, 6 =>
    let (r₁, midIsEq) ← eqEqToIffIff args[4]!
    if midIsEq then
      let (r₂, rhsIsEq) ← eqEqToIffIff args[5]!
      return (mkTrans r₁ r₂, rhsIsEq)
    else
      let r₂ ← toIffApp args[5]! #[]
      if (r₂.rhs.eq?.map fun t => t.1.isProp) == some true then giveUp "eq-eq:trans-back-to-eq"
      return (mkTrans r₁ r₂, false)
  | ``eq_self, 2 =>
    unless args[0]!.isProp do giveUp "eq-eq:eq_self-nonprop"
    let iffSelf := mkApp2 (mkConst ``Iff) args[1]! args[1]!
    return (IffPrf.mk iffSelf (mkConst ``True)
      (mkApp2 (mkConst ``hTrueIntro) iffSelf (mkApp (mkConst ``hRefl) args[1]!)), false)
  | ``congrFun', 6 | ``congrFun, 6 =>
    let some rA ← components args[4]! | giveUp "eq-eq:congrFun-shape"
    let rB := mkRefl args[5]!
    return (IffPrf.mk (mkApp2 (mkConst ``Iff) rA.lhs rB.lhs) (mkApp2 (mkConst ``Iff) rA.rhs rB.rhs)
      (mkApp6 (mkConst ``hIff) rA.lhs rA.rhs rB.lhs rB.rhs rA.proof rB.proof), true)
  | ``congr, 8 =>
    let some rA ← components args[6]! | giveUp "eq-eq:congr-shape"
    let rB ← toIffApp args[7]! #[]
    return (IffPrf.mk (mkApp2 (mkConst ``Iff) rA.lhs rB.lhs) (mkApp2 (mkConst ``Iff) rA.rhs rB.rhs)
      (mkApp6 (mkConst ``hIff) rA.lhs rA.rhs rB.lhs rB.rhs rA.proof rB.proof), true)
  | ``congrArg, 6 =>
    -- f = fun x => @Eq Prop L[x] R[x], or the partial application `@Eq Prop a`
    let f := args[4]!
    let probe := (mkApp f args[2]!).headBeta
    let some (ty, _, _) := probe.eq? | giveUp "eq-eq:congrArg-shape"
    unless ty.isProp do giveUp "eq-eq:congrArg-nonprop"
    let side (pick : Expr × Expr × Expr → Expr) (z : Expr) : Expr :=
      match (mkApp f z).headBeta.eq? with
      | some t => pick t
      | none => z
    let rA ← congThroughFn args[0]! args[2]! args[3]! (side fun t => t.2.1) args[5]!
    let rB ← congThroughFn args[0]! args[2]! args[3]! (side fun t => t.2.2) args[5]!
    return (IffPrf.mk (mkApp2 (mkConst ``Iff) rA.lhs rB.lhs) (mkApp2 (mkConst ``Iff) rA.rhs rB.rhs)
      (mkApp6 (mkConst ``hIff) rA.lhs rA.rhs rB.lhs rB.rhs rA.proof rB.proof), true)
  | _, _ =>
    -- `eq_iff_iff._simp_1 : (a = b) = (a ↔ b)`
    if c == (``eq_iff_iff).str "_simp_1" && args.size == 2 then
      let t := mkApp2 (mkConst ``Iff) args[0]! args[1]!
      return (mkRefl t, false)
    giveUp s!"eq-eq:{← origOf c}"

/-- `e0 : u = v` in `α`; `ctx z` is a proposition. Returns a proof of `ctx u ↔ ctx v`. -/
partial def congThroughFn (α u v : Expr) (ctx : Expr → Expr) (e0 : Expr) : M IffPrf := do
  withLocalDeclD `z α fun z => do
    let C := ctx z
    let lhs := (C.replaceFVar z u).headBeta
    let rhs := (C.replaceFVar z v).headBeta
    if !(← isTainted e0) then
      let f ← mkLambdaFVars #[z] C
      let prf ← mkCongrArg f e0
      return IffPrf.mk lhs rhs (mkApp3 (mkConst ``hOfEq) lhs rhs prf)
    let isPred ← forallTelescopeReducing α fun _ r => pure r.isProp
    unless isPred do
      let mut keys : Array String := #[]
      for c in e0.getUsedConstants do
        if (← carriesPropext c) then
          let k := s!"data-eq:{← origOf c}"
          unless keys.contains k do keys := keys.push k
      giveUpMany (keys.qsort (· < ·))
    congThrough z u v e0 C

partial def congThrough (z u v e0 : Expr) (C0 : Expr) : M IffPrf := do
  let C := (C0.consumeMData).headBeta
  let zid := z.fvarId!
  let inst (X w : Expr) : Expr := (X.replaceFVar z w).headBeta
  if !C.containsFVar zid then return mkRefl C
  let fn := C.getAppFn
  let args := C.getAppArgs
  if fn == z then
    if args.any (·.containsFVar zid) then giveUp "ctx:hole-in-hole-args"
    return ← toIffApp e0 args
  match C with
  | .letE _ _ v' b _ => congThrough z u v e0 (b.instantiate1 v')
  | .forallE n d b bi =>
    if d.containsFVar zid then
      if b.hasLooseBVars then giveUp "ctx:dependent-arrow"
      unless (← isProp d) do giveUp "ctx:binder-domain"
      let r₁ ← congThrough z u v e0 d
      let r₂ ← congThrough z u v e0 b
      return IffPrf.mk (inst C u) (inst C v) (mkApp6 (mkConst ``hImp) r₁.lhs r₁.rhs r₂.lhs r₂.rhs r₁.proof r₂.proof)
    else
      let lvl ← getLevel d
      withLocalDecl n bi d fun y => do
        let r ← congThrough z u v e0 (b.instantiate1 y)
        let p ← mkLambdaFVars #[y] r.lhs
        let q ← mkLambdaFVars #[y] r.rhs
        let h ← mkLambdaFVars #[y] r.proof
        return IffPrf.mk (inst C u) (inst C v) (mkApp4 (mkConst ``hForall [lvl]) d p q h)
  | _ =>
    match fn, args.size with
    | .const ``And _, 2 =>
      let r₁ ← congThrough z u v e0 args[0]!
      let r₂ ← congThrough z u v e0 args[1]!
      return IffPrf.mk (inst C u) (inst C v) (mkApp6 (mkConst ``hAnd) r₁.lhs r₁.rhs r₂.lhs r₂.rhs r₁.proof r₂.proof)
    | .const ``Or _, 2 =>
      let r₁ ← congThrough z u v e0 args[0]!
      let r₂ ← congThrough z u v e0 args[1]!
      return IffPrf.mk (inst C u) (inst C v) (mkApp6 (mkConst ``hOr) r₁.lhs r₁.rhs r₂.lhs r₂.rhs r₁.proof r₂.proof)
    | .const ``Iff _, 2 =>
      let r₁ ← congThrough z u v e0 args[0]!
      let r₂ ← congThrough z u v e0 args[1]!
      return IffPrf.mk (inst C u) (inst C v) (mkApp6 (mkConst ``hIff) r₁.lhs r₁.rhs r₂.lhs r₂.rhs r₁.proof r₂.proof)
    | .const ``Not _, 1 =>
      let r ← congThrough z u v e0 args[0]!
      return IffPrf.mk (inst C u) (inst C v) (mkApp3 (mkConst ``hNot) r.lhs r.rhs r.proof)
    | .const ``Exists lvls, 2 =>
      let β := args[0]!
      if β.containsFVar zid then giveUp "ctx:Exists-domain"
      withLocalDeclD `y β fun y => do
        let r ← congThrough z u v e0 (mkApp args[1]! y).headBeta
        let p ← mkLambdaFVars #[y] r.lhs
        let q ← mkLambdaFVars #[y] r.rhs
        let h ← mkLambdaFVars #[y] r.proof
        return IffPrf.mk (inst C u) (inst C v) (mkApp4 (mkConst ``hExists lvls) β p q h)
    | _, _ => giveUp s!"ctx:{headKey C}"

end

def bumpGiveUp (key : String) : M Unit :=
  modify fun s =>
    let s := if s.curGiveUps.contains key then s else { s with curGiveUps := s.curGiveUps.push key }
    if s.inTarget then { s with giveUp := s.giveUp.insert key (s.giveUp.getD key 0 + 1) }
    else s

/-- One consumer site: `eqPrf` is the equality proof being consumed, `build` constructs the
replacement. The site is left untouched when the equality proof does not carry `propext`, or
when translation gives up. -/
def attemptSite (e eqPrf : Expr) (build : M Expr) : M TransformStep := do
  if !(← isTainted eqPrf) then return .done e
  modify fun s => { s with lastGiveUp := #[] }
  try
    let r ← build
    modify fun s => { s with fired := s.fired + 1 }
    return .done r
  catch _ =>
    let ks := (← get).lastGiveUp
    if ks.isEmpty then bumpGiveUp "meta-exception"
    else for k in ks do bumpGiveUp k
    return .done e

def p4Site (e : Expr) : M TransformStep := do
  let .const cRaw ls := e.getAppFn | return .done e
  let c ← origOf cRaw
  let args := e.getAppArgs
  let n := args.size
  let rest (k : Nat) : Array Expr := args.extract k n
  match c with
  | ``Eq.mpr =>
    if n ≥ 4 && ls == [Level.zero] then
      attemptSite e args[2]! do
        let r ← toIffApp args[2]! #[]
        return mkAppN (mkApp4 (mkConst ``hMpr) args[0]! args[1]! r.proof args[3]!) (rest 4)
    else return .done e
  | ``Eq.mp =>
    if n ≥ 4 && ls == [Level.zero] then
      attemptSite e args[2]! do
        let r ← toIffApp args[2]! #[]
        return mkAppN (mkApp4 (mkConst ``hMp) args[0]! args[1]! r.proof args[3]!) (rest 4)
    else return .done e
  | ``cast =>
    if n ≥ 4 && ls == [Level.zero] then
      attemptSite e args[2]! do
        let r ← toIffApp args[2]! #[]
        return mkAppN (mkApp4 (mkConst ``hMp) args[0]! args[1]! r.proof args[3]!) (rest 4)
    else return .done e
  | ``Eq.mpr_prop =>
    if n ≥ 4 then
      attemptSite e args[2]! do
        let r ← toIffApp args[2]! #[]
        return mkAppN (mkApp4 (mkConst ``hMpr) args[0]! args[1]! r.proof args[3]!) (rest 4)
    else return .done e
  | ``Eq.mpr_not =>
    if n ≥ 4 then
      attemptSite e args[2]! do
        let r ← toIffApp args[2]! #[]
        let nr := mkApp3 (mkConst ``hNot) args[0]! args[1]! r.proof
        return mkAppN (mkApp4 (mkConst ``hMpr) (mkNot args[0]!) (mkNot args[1]!) nr args[3]!) (rest 4)
    else return .done e
  | ``of_eq_true =>
    if n ≥ 2 then
      attemptSite e args[1]! do
        let r ← toIffApp args[1]! #[]
        return mkAppN (mkApp2 (mkConst ``hOfIffTrue) args[0]! r.proof) (rest 2)
    else return .done e
  | ``of_eq_false =>
    if n ≥ 2 then
      attemptSite e args[1]! do
        let r ← toIffApp args[1]! #[]
        return mkAppN (mkApp2 (mkConst ``hOfIffFalse) args[0]! r.proof) (rest 2)
    else return .done e
  | ``Iff.of_eq | ``Eq.to_iff | ``iff_of_eq =>
    if n ≥ 3 then
      attemptSite e args[2]! do
        let r ← toIffApp args[2]! #[]
        return mkAppN r.proof (rest 3)
    else return .done e
  | ``Eq.ndrec =>
    -- @Eq.ndrec α a motive m b h
    if n ≥ 6 && ls.head? == some Level.zero then
      attemptSite e args[5]! do
        let r ← congThroughFn args[0]! args[1]! args[4]! (fun z => (mkApp args[2]! z).headBeta) args[5]!
        return mkAppN (mkApp4 (mkConst ``hMp) r.lhs r.rhs r.proof args[3]!) (rest 6)
    else return .done e
  | ``Eq.rec =>
    -- @Eq.rec α a motive refl b t, motive : (x : α) → a = x → Sort u
    if n ≥ 6 && ls.head? == some Level.zero then
      attemptSite e args[5]! do
        let motive := args[2]!
        let body ← match motive with
          | .lam _ _ (.lam _ _ b _) _ =>
            if b.hasLooseBVar 0 then giveUp "site:Eq.rec-dependent-motive"
            pure (b.lowerLooseBVars 1 1)
          | _ => giveUp "site:Eq.rec-motive-shape"
        let r ← congThroughFn args[0]! args[1]! args[4]! (fun z => (body.instantiate1 z).headBeta) args[5]!
        return mkAppN (mkApp4 (mkConst ``hMp) r.lhs r.rhs r.proof args[3]!) (rest 6)
    else return .done e
  | ``Eq.subst =>
    -- @Eq.subst α motive a b h₁ h₂
    if n ≥ 6 then
      attemptSite e args[4]! do
        let r ← congThroughFn args[0]! args[2]! args[3]! (fun z => (mkApp args[1]! z).headBeta) args[4]!
        return mkAppN (mkApp4 (mkConst ``hMp) r.lhs r.rhs r.proof args[5]!) (rest 6)
    else return .done e
  | ``ite_eq_left_of_eq_true | ``ite_cond_eq_true =>
    -- @ite_eq_left_of_eq_true α c inst a b h
    if n ≥ 6 then
      attemptSite e args[5]! do
        let r ← toIffApp args[5]! #[]
        return mkAppN (mkConst ``hItePos ls) (args.extract 0 5 ++ #[r.proof] ++ rest 6)
    else return .done e
  | ``ite_eq_right_of_eq_false | ``ite_cond_eq_false =>
    if n ≥ 6 then
      attemptSite e args[5]! do
        let r ← toIffApp args[5]! #[]
        return mkAppN (mkConst ``hIteNeg ls) (args.extract 0 5 ++ #[r.proof] ++ rest 6)
    else return .done e
  | ``dite_eq_left_of_eq_true | ``dite_cond_eq_true =>
    -- @dite_eq_left_of_eq_true α c inst t e h
    if n ≥ 6 then
      attemptSite e args[5]! do
        let r ← toIffApp args[5]! #[]
        return mkAppN (mkConst ``hDitePos ls) (args.extract 0 5 ++ #[r.proof] ++ rest 6)
    else return .done e
  | ``dite_eq_right_of_eq_false | ``dite_cond_eq_false =>
    if n ≥ 6 then
      attemptSite e args[5]! do
        let r ← toIffApp args[5]! #[]
        return mkAppN (mkConst ``hDiteNeg ls) (args.extract 0 5 ++ #[r.proof] ++ rest 6)
    else return .done e
  | ``Decidable.decide.congr_simp =>
    -- @Decidable.decide.congr_simp p p' e self self'
    if n ≥ 5 then
      attemptSite e args[2]! do
        let r ← toIffApp args[2]! #[]
        return mkAppN (mkConst ``hDecideCongr) (#[args[0]!, args[1]!, r.proof, args[3]!, args[4]!] ++ rest 5)
    else return .done e
  | ``ite_congr =>
    -- @ite_congr α b c x y u v s inst h₁ h₂ h₃
    if n ≥ 12 then
      attemptSite e args[9]! do
        let r ← toIffApp args[9]! #[]
        return mkAppN (mkConst ``hIteCongr ls) (args.extract 0 9 ++ #[r.proof] ++ rest 10)
    else return .done e
  | ``ite_cond_congr =>
    -- @ite_cond_congr α b c s inst x y h₁
    if n ≥ 8 then
      attemptSite e args[7]! do
        let r ← toIffApp args[7]! #[]
        return mkAppN (mkConst ``hIteCondCongr ls) (args.extract 0 7 ++ #[r.proof] ++ rest 8)
    else return .done e
  | ``dite_congr =>
    -- @dite_congr b c α s inst x u y v h₁ h₂ h₃
    if n ≥ 12 then
      attemptSite e args[9]! do
        let r ← toIffApp args[9]! #[]
        return mkAppN (mkConst ``hDiteCongr ls) (args.extract 0 9 ++ #[r.proof] ++ rest 10)
    else return .done e
  | _ => return .done e

/-- Runs the site rewriting over a whole proof term; `none` when no site fired. -/
def p4Pass (v : Expr) : M (Option Expr) := do
  modify fun s => { s with fired := 0 }
  let v' ← Meta.transform v (post := p4Site)
  let v' ← instantiateMVars v'
  if (← get).fired == 0 then return none
  return some v'

/-! P2: classical lemma to its `Decidable` counterpart. -/

def synthDec? (p : Expr) : M (Option Expr) := do
  let r ← try synthInstance? (mkApp (mkConst ``Decidable) p) catch _ => pure none
  let some inst := r | return none
  let inst ← instantiateMVars inst
  if inst.hasMVar then return none
  if (inst.find? fun s => s.isConstOf ``Classical.propDecidable).isSome then return none
  return some inst

def decReplace (c d : Name) (ls : List Level) (args : Array Expr) : M (Option Expr) := do
  let dinfo ← getConstInfo d
  let arity := dinfo.type.getForallBinderNames.length
  let mut j := args.size + 1
  while j > 0 do
    j := j - 1
    let pre := mkAppN (mkConst c ls) (args.extract 0 j)
    let preTy ← instantiateMVars (← inferType pre)
    for k in [0:arity + 1] do
      let r ← withNewMCtxDepth do
        let dconst ← mkConstWithFreshMVarLevels d
        let dty ← inferType dconst
        let (ms, bis, body) ← forallMetaBoundedTelescope dty k
        if ms.size != k then return none
        unless (← isDefEq body preTy) do return none
        for i in [0:ms.size] do
          let m ← instantiateMVars ms[i]!
          if m.isMVar then
            if bis[i]!.isInstImplicit then
              let ty ← instantiateMVars (← inferType m)
              let inst? ← try synthInstance? ty catch _ => pure none
              let some inst := inst? | return none
              unless (← isDefEq m inst) do return none
            else return none
        let res ← instantiateMVars (mkAppN dconst ms)
        if res.hasMVar then return none
        if (res.find? fun s => s.isConstOf ``Classical.propDecidable).isSome then return none
        return some res
      if let some res := r then
        return some (mkAppN res (args.extract j args.size))
  return none

def p2Site (pairs : Std.HashMap Name Name) (unsound : Bool) (e : Expr) : M TransformStep := do
  let .const c ls := e.getAppFn | return .done e
  let args := e.getAppArgs
  if unsound then
    -- Test-only wrong rule: pretend every proposition is decidable by the instance for `True`.
    if c == ``Classical.em && args.size ≥ 1 then
      modify fun s => { s with fired := s.fired + 1 }
      return .done (mkAppN (mkApp2 (mkConst ``Decidable.em) args[0]! (mkConst ``instDecidableTrue))
        (args.extract 1 args.size))
    return .done e
  if c == ``Classical.propDecidable then
    if args.size ≥ 1 then
      if let some inst ← synthDec? args[0]! then
        modify fun s => { s with fired := s.fired + 1 }
        logSubst c (inst.getAppFn.constName?.getD `synthesized_instance)
        return .done (mkAppN inst (args.extract 1 args.size))
    return .done e
  let some d := pairs[c]? | return .done e
  let r ← try decReplace c d ls args catch _ => pure none
  match r with
  | some e' =>
    modify fun s => { s with fired := s.fired + 1 }
    logSubst c d
    return .done e'
  | none => return .done e

def p2Pass (pairs : Std.HashMap Name Name) (unsound : Bool) (v : Expr) : M (Option Expr) := do
  modify fun s => { s with fired := 0 }
  let v' ← Meta.transform v (post := p2Site pairs unsound)
  let v' ← instantiateMVars v'
  if (← get).fired == 0 then return none
  return some v'

/-! Module bookkeeping. -/

def importClosure (idx : Nat) : M (Std.HashSet Nat) := do
  if let some c := (← get).closures[idx]? then return c
  let env ← getEnv
  let mut seen : Std.HashSet Nat := {}
  let mut stack : Array Nat := #[idx]
  seen := seen.insert idx
  while !stack.isEmpty do
    let i := stack.back!
    stack := stack.pop
    for imp in env.header.moduleData[i]!.imports do
      if let some j := env.getModuleIdx? imp.module then
        unless seen.contains j.toNat do
          seen := seen.insert j.toNat
          stack := stack.push j.toNat
  modify fun s => { s with closures := s.closures.insert idx seen }
  return seen

def replaceConsts (e : Expr) (m : Std.HashMap Name Name) : Expr :=
  e.replace fun
    | .const c ls => match m[c]? with
      | some c' => some (.const c' ls)
      | none => none
    | _ => none

structure Ctx where
  cfg : Cfg
  targetMods : Std.HashSet Nat
  rootClosure : Std.HashSet Nat
  pairs : Std.HashMap Name Name

def isLocalConst (ctx : Ctx) (c : Name) : M Bool := do
  let c ← origOf c
  match (← getEnv).getModuleIdxFor? c with
  | some i => return ctx.targetMods.contains i.toNat
  | none => return false

def getTypeIndex (ctx : Ctx) : M (Std.HashMap UInt64 (Array Name)) := do
  if let some idx := (← get).typeIndex then return idx
  let env ← getEnv
  let mut idx : Std.HashMap UInt64 (Array Name) := {}
  for (nm, info) in env.constants.map₁.toList do
    if let .thmInfo tv := info then
      if let some mi := env.getModuleIdxFor? nm then
        if ctx.cfg.on "P3LEAK" || ctx.rootClosure.contains mi.toNat then
          let h := tv.type.hash
          idx := idx.insert h ((idx.getD h #[]).push nm)
  modify fun s => { s with typeIndex := some idx }
  return idx

/-- P3 visibility: `cand` is declared in a module strictly imported by the module of `thm`, or in
the same module at a source position that ends before `thm` begins. -/
def visibleTo (cand thm : Name) : M Bool := do
  let env ← getEnv
  let some mc := env.getModuleIdxFor? cand | return false
  let some mt := env.getModuleIdxFor? thm | return false
  if mc.toNat == mt.toNat then
    let some rc ← findDeclarationRanges? cand | return false
    let some rt ← findDeclarationRanges? thm | return false
    return rc.range.endPos.line < rt.range.pos.line
      || (rc.range.endPos.line == rt.range.pos.line && rc.range.endPos.column ≤ rt.range.pos.column)
  else
    return (← importClosure mt.toNat).contains mc.toNat

def p3Pass (ctx : Ctx) (thm : Name) (v : Expr) : M (Option Expr) := do
  let env ← getEnv
  let mut m : Std.HashMap Name Name := {}
  for c in v.getUsedConstants do
    let some cv ← proofConst? c | continue
    let cax ← axiomsOf c
    if cax.isEmpty then continue
    let idx ← getTypeIndex ctx
    let mut best : Option (Name × Array Name) := none
    for cand in idx.getD cv.type.hash #[] do
      if cand == c || cand == thm || cand == (← origOf c) then continue
      let some (.thmInfo dv) := env.find? cand | continue
      unless dv.type == cv.type && dv.levelParams == cv.levelParams do continue
      let dax ← axiomsOf cand
      unless strictSubset dax cax do continue
      unless ctx.cfg.on "P3LEAK" || (← visibleTo cand thm) do continue
      best := match best with
        | none => some (cand, dax)
        | some (b, bax) =>
          if dax.size < bax.size || (dax.size == bax.size && cand.toString < b.toString) then some (cand, dax)
          else some (b, bax)
    if let some (b, _) := best then
      m := m.insert c b
      logSubst (← origOf c) b
  if m.isEmpty then return none
  return some (replaceConsts v m)

/-! Per-theorem staged processing. -/

def statementIsPropEq (type : Expr) : Bool :=
  let rec go : Expr → Bool
    | .forallE _ _ b _ => go b
    | .mdata _ b => go b
    | e => match e.eq? with
      | some (α, _, _) => α.isProp
      | none => false
  go type

def buildCompanion (nm : Name) (tv : TheoremVal) (cur : Expr) : M Unit := do
  modify fun s => { s with lastGiveUp := #[] }
  try
    let cur := (← p4Pass cur).getD cur
    modify fun s => { s with lastGiveUp := #[] }
    let (ty, prf, arity) ← forallTelescope tv.type fun xs concl => do
      let some (_, a, b) := concl.consumeMData.eq? | giveUp "companion:conclusion-shape"
      let r ← toIffApp (cur.beta xs) #[]
      let ty ← mkForallFVars xs (mkApp2 (mkConst ``Iff) a b)
      let prf ← mkLambdaFVars xs r.proof
      return (← instantiateMVars ty, ← instantiateMVars prf, xs.size)
    let comp ← freshName "iff" nm
    match ← kernelAdd comp tv.levelParams ty prf with
    | none =>
      if (← axiomsOf comp).contains ``propext then
        modify fun s => { s with companionFail := s.companionFail.insert nm "companion:still-propext", companionGiveUp := s.companionGiveUp.insert "companion:still-propext" (s.companionGiveUp.getD "companion:still-propext" 0 + 1) }
      else
        modify fun s => { s with companion := s.companion.insert nm (comp, arity) }
    | some reason =>
      let k := s!"companion:kernel-rejected:{reason}"
      modify fun s => { s with companionFail := s.companionFail.insert nm k, companionGiveUp := s.companionGiveUp.insert k (s.companionGiveUp.getD k 0 + 1) }
  catch _ =>
    let ks := (← get).lastGiveUp
    let ks := if ks.isEmpty then #["meta-exception"] else ks
    for k in ks do
      modify fun s => { s with companionGiveUp := s.companionGiveUp.insert k (s.companionGiveUp.getD k 0 + 1) }
    modify fun s => { s with companionFail := s.companionFail.insert nm (", ".intercalate ks.toList) }

def processTheorem (ctx : Ctx) (nm : Name) (tv : TheoremVal) (isTarget : Bool) : M ThmRec := do
  let env ← getEnv
  let kind := match env.find? nm with
    | some (.thmInfo _) => "theorem"
    | _ => "definition"
  modify fun s => { s with curGiveUps := #[] }
  let cfg := ctx.cfg
  let modStr := match env.getModuleIdxFor? nm with
    | some i => env.header.moduleNames[i.toNat]!.toString
    | none => ""
  let hasRange := (← findDeclarationRanges? nm).isSome
  let before ← axiomsOf nm
  let stmtAxioms ← exprAxioms #[tv.type]
  let stmtPropEq := statementIsPropEq tv.type
  modify fun s => { s with inTarget := isTarget }
  let mut cur := tv.value
  let mut curAx := before
  let mut lastKept : Option Name := none
  let mut stages : Array StageRec := #[]
  let mut dead : Array String := #[]
  for pass in #["UNSOUND", "P0", "P1", "P1X", "P2", "P3", "P4"] do
    if pass == "UNSOUND" then
      unless cfg.unsound do continue
    else
      unless cfg.on pass do continue
    -- P0 runs on every theorem; the other passes only while axioms remain.
    if pass != "P0" && curAx.isEmpty then continue
    modify fun s => { s with subsLog := #[] }
    let cand? : Option Expr ← tryCatchRuntimeEx (do
      match pass with
      | "UNSOUND" => p2Pass ctx.pairs true cur
      | "P0" =>
        let v := dce cur
        pure (if v == cur then none else some v)
      | "P1" | "P1X" =>
        let mut m : Std.HashMap Name Name := {}
        for c in cur.getUsedConstants do
          if let some c' := (← get).subst[c]? then
            if (← isLocalConst ctx c) == (pass == "P1") then
              m := m.insert c c'
              logSubst (← origOf c) (← origOf c')
        pure (if m.isEmpty then none else some (replaceConsts cur m))
      | "P2" =>
        if curAx.contains ``Classical.choice then p2Pass ctx.pairs false cur else pure none
      | "P3" => p3Pass ctx nm cur
      | "P4" =>
        if curAx.contains ``propext && !stmtAxioms.contains ``propext && !stmtPropEq then p4Pass cur
        else pure none
      | _ => pure none) (fun _ => do
        bumpGiveUp s!"pass-exception:{pass}"
        pure none)
    let some cand := cand? | continue
    let subs := (← get).subsLog.qsort fun x y =>
      x.1.toString < y.1.toString || (x.1 == y.1 && x.2.toString < y.2.toString)
    let claimed ← exprAxioms #[tv.type, cand]
    let newName ← freshName "thm" nm
    match ← kernelAdd newName tv.levelParams tv.type cand with
    | some reason =>
      stages := stages.push { pass, accepted := false, kept := false, improved := false, reason,
                              axBefore := curAx, axioms := claimed }
    | none =>
      let ax ← axiomsOf newName
      unless ax == claimed do
        throwError "internal inconsistency: claimed axioms {claimed} but collectAxioms returned {ax} for {nm} after {pass}"
      let kept := isSubset ax curAx
      let improved := strictSubset ax curAx
      stages := stages.push { pass, accepted := true, kept, improved, reason := "",
                              axBefore := curAx, axioms := ax, subs }
      if kept then
        if pass == "P0" then
          let d0 ← unusedPropHyps tv.type tv.value #[] #[]
          let d1 ← unusedPropHyps tv.type cand #[] #[]
          dead := d1.filter fun h => !d0.contains h
        cur := cand
        curAx := ax
        lastKept := some newName
  let certified := strictSubset curAx before
  if certified then
    if let some best := lastKept then
      modify fun s => { s with subst := s.subst.insert nm best }
  if cfg.on "P4" && stmtPropEq && curAx.contains ``propext then
    buildCompanion nm tv cur
  -- blame: constants referenced directly by the final term that carry each residual axiom
  let mut blame : Array (Name × Array (Name × String)) := #[]
  let used := cur.getUsedConstants
  for a in curAx do
    let mut entries : Array (Name × String) := #[]
    for c in used do
      if (← axiomsOf c).contains a then
        let o ← origOf c
        let scope := if (← isLocalConst ctx c) then "local" else "external"
        unless entries.any (fun x => x.1 == o) do
          entries := entries.push (o, scope)
    blame := blame.push (a, entries.qsort fun x y => x.1.toString < y.1.toString)
  return { name := nm, module := modStr, isTarget, hasRange, before, after := curAx, stmtAxioms,
           stmtPropEq, stages, deadAfterDce := dead, blame, kind,
           giveUps := (← get).curGiveUps.qsort (· < ·) }

/-! Independent re-check of the certified reductions. The axiom sets are recomputed by a direct
walk over the declarations of the kernel environment (`Environment.checked`), which neither calls
`Lean.collectAxioms` nor reads the per-module axiom summaries stored in imported `.olean` files,
and statement and universe parameters are compared with `Expr.equal` (binder names and binder
annotations included). -/

partial def walkAx (c : Name) : StateT (Std.HashMap Name (Array Name)) MetaM (Array Name) := do
  if let some r := (← get)[c]? then return r
  modify fun m => m.insert c #[]
  let env ← getEnv
  let addExpr (acc : NameSet) (e : Expr) : StateT (Std.HashMap Name (Array Name)) MetaM NameSet := do
    let mut acc := acc
    for d in e.getUsedConstants do
      for a in (← walkAx d) do acc := acc.insert a
    return acc
  let mut acc : NameSet := {}
  match env.checked.get.find? c with
  | some (.axiomInfo v) =>
    acc := acc.insert c
    acc ← addExpr acc v.type
  | some (.defnInfo v) =>
    acc ← addExpr acc v.type
    acc ← addExpr acc v.value
  | some (.thmInfo v) =>
    acc ← addExpr acc v.type
    acc ← addExpr acc v.value
  | some (.opaqueInfo v) =>
    acc ← addExpr acc v.type
    acc ← addExpr acc v.value
  | some (.ctorInfo v) => acc ← addExpr acc v.type
  | some (.recInfo v) => acc ← addExpr acc v.type
  | some (.inductInfo v) =>
    acc ← addExpr acc v.type
    for ct in v.ctors do
      for a in (← walkAx ct) do acc := acc.insert a
  | some (.quotInfo v) => acc ← addExpr acc v.type
  | none => throwError "independent check: {c} is not in the kernel environment"
  let r := sortNames acc.toArray
  modify fun m => m.insert c r
  return r

/-- Returns the number of certified reductions re-checked and the list of disagreements. -/
def independentCheck : M (Nat × Array String) := do
  let env ← getEnv
  let mut walkSt : Std.HashMap Name (Array Name) := {}
  let mut mism : Array String := #[]
  let mut checkedN : Nat := 0
  for (nm, best) in ((← get).subst.toArray.qsort fun a b => a.1.toString < b.1.toString) do
    let (a1, s1) ← (walkAx nm).run walkSt
    let (a2, s2) ← (walkAx best).run s1
    walkSt := s2
    checkedN := checkedN + 1
    let c1 ← axiomsOf nm
    let c2 ← axiomsOf best
    if a1 != c1 || a2 != c2 then
      mism := mism.push s!"{nm}: walk {a1} -> {a2}, collectAxioms {c1} -> {c2}"
    unless strictSubset a2 a1 do
      mism := mism.push s!"{nm}: walked axiom sets {a1} -> {a2} are not a strict subset"
    match env.checked.get.find? nm, env.checked.get.find? best with
    | some i1, some i2 =>
      unless i1.type.equal i2.type && i1.levelParams == i2.levelParams do
        mism := mism.push s!"{nm}: statement or universe parameters differ"
    | _, _ => mism := mism.push s!"{nm}: missing from the kernel environment"
  return (checkedN, mism)

/-! Driver. -/

def namesJson (a : Array Name) : Json := Json.arr (a.map fun n => Json.str n.toString)

def countsJson (m : Std.HashMap String Nat) : Json :=
  let pairs := m.toArray.qsort fun a b => a.1 < b.1
  Json.mkObj (pairs.toList.map fun (k, v) => (k, Json.num v))

def recJson (r : ThmRec) : Json :=
  let kept := r.stages.filter fun s => s.accepted && s.kept
  let rejected := r.stages.filter fun s => !s.accepted
  let discarded := r.stages.filter fun s => s.accepted && !s.kept
  Json.mkObj [
    ("name", Json.str r.name.toString),
    ("kind", Json.str r.kind),
    ("p4_give_up", Json.arr (r.giveUps.map Json.str)),
    ("module", Json.str r.module),
    ("has_source_range", Json.bool r.hasRange),
    ("axioms_before", namesJson r.before),
    ("axioms_after", namesJson r.after),
    ("statement_axioms", namesJson r.stmtAxioms),
    ("statement_is_prop_eq", Json.bool r.stmtPropEq),
    ("passes_applied", Json.arr (kept.map fun s => Json.str s.pass)),
    ("reductions", Json.arr ((kept.filter fun s => s.improved).map fun s => Json.mkObj [
      ("pass", Json.str s.pass), ("from", namesJson s.axBefore), ("to", namesJson s.axioms)])),
    ("kernel_rejected", Json.arr (rejected.map fun s => Json.mkObj [
      ("pass", Json.str s.pass), ("reason", Json.str s.reason),
      ("claimed_axioms", namesJson s.axioms)])),
    ("discarded", Json.arr (discarded.map fun s => Json.mkObj [
      ("pass", Json.str s.pass), ("axioms", namesJson s.axioms)])),
    ("substitutions", Json.arr (kept.flatMap fun s => s.subs.map fun (a, b) => Json.mkObj [
      ("pass", Json.str s.pass), ("from", Json.str a.toString), ("to", Json.str b.toString)])),
    ("certified", Json.bool (strictSubset r.after r.before)),
    ("dead_after_dce", Json.arr (r.deadAfterDce.map Json.str)),
    ("blame", Json.mkObj (r.blame.toList.map fun (a, es) =>
      (a.toString, Json.arr (es.map fun (c, sc) =>
        Json.mkObj [("name", Json.str c.toString), ("scope", Json.str sc)]))))
  ]

def run (cfg : Cfg) : M Json := do
  let env ← getEnv
  for h in helperNames do
    unless (← axiomsOf h).isEmpty do
      throwError "helper lemma {h} is not axiom-free"
  let modNames := env.header.moduleNames
  let some rootIdx := env.getModuleIdx? cfg.rootMod
    | throwError "root module {cfg.rootMod} is not loaded"
  let rootClosure ← importClosure rootIdx.toNat
  let mut targetMods : Std.HashSet Nat := {}
  for i in [0:modNames.size] do
    if rootClosure.contains i && cfg.prefixes.any (fun p => p.isPrefixOf modNames[i]!) then
      targetMods := targetMods.insert i
  -- Classical.X / Decidable.X pairs present in the environment
  let mut pairs : Std.HashMap Name Name := {}
  let mut targets : Array Name := #[]
  for (nm, info) in env.constants.map₁.toList do
    if let .thmInfo _ := info then
      if let .str (.str .anonymous "Classical") s := nm then
        let d := Name.mkStr (Name.mkStr .anonymous "Decidable") s
        if env.contains d then pairs := pairs.insert nm d
    if let some mi := env.getModuleIdxFor? nm then
      if targetMods.contains mi.toNat then
        if (← proofConst? nm).isSome then targets := targets.push nm
  targets := sortNames targets
  let ctx : Ctx := { cfg, targetMods, rootClosure, pairs }
  let targetSet : Std.HashSet Name := targets.foldl (init := {}) fun s n => s.insert n
  -- dependency order (iterative post-order DFS over theorem references)
  let depsOf (c : Name) : M (Array Name) := do
    let some tv ← proofConst? c | return #[]
    let mut out : Array Name := #[]
    for d in tv.value.getUsedConstants do
      unless (← proofConst? d).isSome do continue
      if (← axiomsOf d).isEmpty then continue
      if targetSet.contains d || cfg.on "P1X" then out := out.push d
    return sortNames out
  let mut order : Array Name := #[]
  let mut seen : Std.HashSet Name := {}
  for t in targets do
    if seen.contains t then continue
    seen := seen.insert t
    let mut stack : Array (Name × Array Name × Nat) := #[(t, ← depsOf t, 0)]
    while !stack.isEmpty do
      let (c, ds, i) := stack.back!
      if i < ds.size then
        stack := stack.set! (stack.size - 1) (c, ds, i + 1)
        let d := ds[i]!
        unless seen.contains d do
          seen := seen.insert d
          stack := stack.push (d, ← depsOf d, 0)
      else
        stack := stack.pop
        order := order.push c
  let mut recs : Array Json := #[]
  let mut ext : Array Json := #[]
  let mut extVisited : Nat := 0
  for c in order do
    let some tv ← proofConst? c | continue
    let isT := targetSet.contains c
    let r ← processTheorem ctx c tv isT
    if isT then recs := recs.push (recJson r)
    else
      extVisited := extVisited + 1
      if strictSubset r.after r.before then ext := ext.push (recJson r)
  let byName (a b : Json) : Bool :=
    (a.getObjValAs? String "name").toOption.getD "" < (b.getObjValAs? String "name").toOption.getD ""
  let (indepChecked, indepMism) ← independentCheck
  let st ← get
  return Json.mkObj [
    ("independent_check", Json.mkObj [
      ("checked", Json.num indepChecked),
      ("mismatches", Json.arr (indepMism.map Json.str))]),
    ("root_module", Json.str cfg.rootMod.toString),
    ("module_prefixes", namesJson cfg.prefixes),
    ("passes_enabled", Json.arr (cfg.passes.map Json.str)),
    ("unsound_test_rule", Json.bool cfg.unsound),
    ("p3_scope_disabled_for_test", Json.bool (cfg.on "P3LEAK")),
    ("target_modules", Json.arr ((targetMods.toArray.map fun i => modNames[i]!.toString).qsort (· < ·) |>.map Json.str)),
    ("classical_decidable_pairs", Json.num pairs.size),
    ("theorems", Json.arr (recs.qsort byName)),
    ("external_visited", Json.num extVisited),
    ("external_certified", Json.arr (ext.qsort byName)),
    ("iff_companions", Json.num st.companion.size),
    ("p4_give_up", countsJson st.giveUp),
    ("p4_companion_give_up", countsJson st.companionGiveUp),
    ("p4_companion_failures", Json.mkObj ((st.companionFail.toArray.qsort fun a b => a.1.toString < b.1.toString).toList.map fun (k, v) => (k.toString, Json.str v)))
  ]

def main : CommandElabM Unit := do
  let cfg : Cfg := {
    rootMod := "__ROOT__".toName
    prefixes := ("__PREFIXES__".splitOn ",").toArray.map String.toName
    passes := ("__PASSES__".splitOn ",").toArray
    unsound := "__UNSOUND__" == "true"
  }
  let j ← liftTermElabM ((run cfg).run' {})
  IO.println ("VERGE_M9V2_PRUNE_JSON:" ++ j.compress)

#eval main

end VergeM9Prune
"""


def _valid_module_name(name: str) -> bool:
    return bool(name) and name.replace(".", "").replace("_", "").isalnum()


def _axiom_key(axioms: list[str]) -> str:
    return ",".join(sorted(axioms))


def summarize_prune(parsed: dict) -> dict:
    """Exact integer summary of the per-theorem records emitted by the metaprogram."""
    records = parsed["theorems"]
    by_pass: Counter[str] = Counter()
    applied_by_pass: Counter[str] = Counter()
    rejected: Counter[str] = Counter()
    transitions: Counter[tuple[str, str]] = Counter()
    blame: dict[str, Counter[tuple[str, str]]] = {}
    residual: Counter[str] = Counter()
    kinds: Counter[str] = Counter()
    certified_kinds: Counter[str] = Counter()
    with_axioms = 0
    with_axioms_and_range = 0
    with_range = 0
    certified_total = 0
    certified_with_range = 0
    became_axiom_free = 0
    discarded = 0
    statement_propext = 0
    statement_prop_eq = 0
    p4_not_attempted_statement = 0
    dead_after_dce = []
    for rec in records:
        before = list(rec["axioms_before"])
        after = list(rec["axioms_after"])
        require(set(after) <= set(before), f"axiom set grew for {rec['name']}")
        strict = set(after) < set(before)
        require(bool(rec["certified"]) == strict, f"certified flag inconsistent for {rec['name']}")
        kinds[rec["kind"]] += 1
        if rec["has_source_range"]:
            with_range += 1
        if before:
            with_axioms += 1
            if rec["has_source_range"]:
                with_axioms_and_range += 1
        if strict:
            certified_total += 1
            certified_kinds[rec["kind"]] += 1
            if rec["has_source_range"]:
                certified_with_range += 1
            if not after:
                became_axiom_free += 1
            transitions[(_axiom_key(before), _axiom_key(after))] += 1
        current = set(before)
        for red in rec["reductions"]:
            require(set(red["from"]) == current, f"reduction chain broken for {rec['name']}")
            require(set(red["to"]) < current, f"non-strict reduction recorded for {rec['name']}")
            current = set(red["to"])
            by_pass[red["pass"]] += 1
        require(current == set(after), f"reduction chain does not end at axioms_after for {rec['name']}")
        for p in rec["passes_applied"]:
            applied_by_pass[p] += 1
        for rej in rec["kernel_rejected"]:
            rejected[f"{rej['pass']}:{rej['reason']}"] += 1
        discarded += len(rec["discarded"])
        if "propext" in rec["statement_axioms"]:
            statement_propext += 1
        if rec["statement_is_prop_eq"]:
            statement_prop_eq += 1
        if "propext" in after and ("propext" in rec["statement_axioms"] or rec["statement_is_prop_eq"]):
            p4_not_attempted_statement += 1
        if rec["dead_after_dce"]:
            dead_after_dce.append({"name": rec["name"], "hypotheses": list(rec["dead_after_dce"])})
        for ax in after:
            residual[ax] += 1
        for ax, entries in rec["blame"].items():
            bucket = blame.setdefault(ax, Counter())
            for entry in entries:
                bucket[(entry["name"], entry["scope"])] += 1

    blame_top = {}
    for ax in sorted(blame):
        ranked = sorted(blame[ax].items(), key=lambda kv: (-kv[1], kv[0][0], kv[0][1]))
        blame_top[ax] = [
            {"name": name, "scope": scope, "theorems": count} for (name, scope), count in ranked[:BLAME_TOP]
        ]

    return {
        "proof_constants": len(records),
        "theorems": kinds.get("theorem", 0),
        "prop_typed_definitions": kinds.get("definition", 0),
        "with_source_range": with_range,
        "with_axioms": with_axioms,
        "with_axioms_and_source_range": with_axioms_and_range,
        "certified_reductions_total": certified_total,
        "certified_reductions_theorems": certified_kinds.get("theorem", 0),
        "certified_reductions_prop_typed_definitions": certified_kinds.get("definition", 0),
        "certified_reductions_with_source_range": certified_with_range,
        "certified_reduction_steps_by_pass": {p: by_pass[p] for p in STAGE_ORDER if by_pass[p]},
        "kept_rewrites_by_pass": {p: applied_by_pass[p] for p in STAGE_ORDER if applied_by_pass[p]},
        "became_axiom_free": became_axiom_free,
        "axiom_set_transitions": [
            {"before": b.split(",") if b else [], "after": a.split(",") if a else [], "count": n}
            for (b, a), n in sorted(transitions.items(), key=lambda kv: (-kv[1], kv[0]))
        ],
        "kernel_rejected_candidates": sum(rejected.values()),
        "kernel_rejected_by_pass_and_reason": dict(sorted(rejected.items())),
        "discarded_candidates": discarded,
        "statement_carries_propext": statement_propext,
        "statement_is_prop_eq": statement_prop_eq,
        "propext_left_and_p4_not_attempted_because_of_statement": p4_not_attempted_statement,
        "residual_axiom_counts": dict(sorted(residual.items())),
        "residual_blame_top": blame_top,
        "dead_after_dce": dead_after_dce,
        "p4_give_up_histogram": dict(sorted(parsed["p4_give_up"].items())),
        "p4_companion_give_up_histogram": dict(sorted(parsed["p4_companion_give_up"].items())),
        "iff_companions_built": int(parsed["iff_companions"]),
        "external_helpers_visited": int(parsed["external_visited"]),
        "external_helpers_certified": len(parsed["external_certified"]),
    }


def check_independent(indep: dict, summary: dict, external_certified: int) -> dict:
    """The metaprogram re-checks every certified reduction (target and external helper) by a direct
    walk over the kernel environment; every one must have been checked and none may disagree."""
    mismatches = list(indep["mismatches"])
    require(mismatches == [], f"independent re-check disagrees: {mismatches[:5]}")
    expected = summary["certified_reductions_total"] + external_certified
    require(
        int(indep["checked"]) == expected,
        f"independent re-check covered {indep['checked']} reductions, expected {expected}",
    )
    return {"independent_check_covered": int(indep["checked"]), "independent_check_mismatches": len(mismatches)}


def _run_lean_subprocess(
    cmd: list[str], cwd: Path, env: dict[str, str], timeout_seconds: int, label: str
) -> tuple[int, str, str]:
    """Runs a Lean/Lake command in its own process group; on timeout the whole group (lake and the
    lean process it starts) is killed and a RuntimeError is raised."""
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


def prune_lean_library(
    project_dir: Path,
    root_module: str,
    module_prefixes: list[str] | None = None,
    passes: tuple[str, ...] | list[str] = ALL_PASSES,
    build_first: bool = False,
    timeout_seconds: int = 1800,
    _unsound_test_rule: bool = False,
    _disable_p3_scope_for_test: bool = False,
) -> dict:
    """
    Runs the pruning metaprogram sequentially (`LEAN_NUM_THREADS=1`) against a compiled Lake
    project and returns the report. Does not write any files into `project_dir`.

    `root_module` is imported by the runner; its transitive import closure is the library under
    study. `module_prefixes` selects the target modules inside that closure (default: the root
    module name itself as a prefix). The two underscore arguments exist for negative controls in
    the test and must not be used otherwise: one injects a deliberately wrong rewrite rule, the
    other removes the scope restriction of P3.
    """
    project_path = Path(project_dir).resolve()
    require(project_path.is_dir(), f"Lean project directory does not exist: {project_path}")
    require(
        isinstance(timeout_seconds, int) and not isinstance(timeout_seconds, bool) and timeout_seconds > 0,
        f"timeout_seconds must be a positive int, got {timeout_seconds!r}",
    )
    require(_valid_module_name(root_module), f"Invalid Lean module identifier: {root_module}")
    prefixes = list(module_prefixes) if module_prefixes else [root_module]
    for p in prefixes:
        require(_valid_module_name(p), f"Invalid Lean module prefix: {p}")
    pass_list = [p for p in ALL_PASSES if p in passes]
    require(len(pass_list) == len(set(passes)), f"Unknown pass in {list(passes)}; known: {list(ALL_PASSES)}")
    lean_passes = list(pass_list)
    if _disable_p3_scope_for_test:
        lean_passes.append(_P3_SCOPE_OFF)
    if not lean_passes:
        lean_passes = ["NONE"]

    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = "1"

    if build_first:
        build_rc, build_out, build_err = _run_lean_subprocess(
            ["lake", "build", root_module], project_path, env, timeout_seconds, "lake build"
        )
        require(
            build_rc == 0,
            f"lake build {root_module} failed (rc={build_rc}): {build_err[-800:] or build_out[-800:]}",
        )

    script_src = (
        _LEAN_PRUNE_TEMPLATE.lstrip("\n")
        .replace("__IMPORT__", root_module)
        .replace("__ROOT__", root_module)
        .replace("__PREFIXES__", ",".join(prefixes))
        .replace("__PASSES__", ",".join(lean_passes))
        .replace("__UNSOUND__", "true" if _unsound_test_rule else "false")
    )
    with tempfile.TemporaryDirectory(prefix="verge_m9v2_prune_") as tmp_dir:
        script_path = Path(tmp_dir) / "VergeM9PruneRunner.lean"
        script_path.write_text(script_src, encoding="utf-8")
        rc, out, err = _run_lean_subprocess(
            ["lake", "env", "lean", str(script_path)], project_path, env, timeout_seconds, "pruning metaprogram"
        )
        require(rc == 0, f"Lean M9 v2 pruning metaprogram failed (rc={rc}): {(out + err)[:1500]}")

    raw_json = None
    for line in out.splitlines():
        if line.startswith(JSON_MARKER):
            raw_json = line[len(JSON_MARKER) :]
            break
    require(raw_json is not None, f"Pruning metaprogram did not emit {JSON_MARKER} marker")
    parsed = json.loads(raw_json)

    require(bool(parsed["unsound_test_rule"]) == bool(_unsound_test_rule), "unsound switch not echoed")
    require(
        bool(parsed["p3_scope_disabled_for_test"]) == bool(_disable_p3_scope_for_test),
        "P3 scope switch not echoed",
    )
    require(
        len(parsed["target_modules"]) > 0,
        f"No module of the import closure of {root_module} matches the prefixes {prefixes}",
    )
    theorems = sorted(parsed["theorems"], key=lambda t: t["name"])
    parsed["theorems"] = theorems
    external = [
        {
            "name": t["name"],
            "module": t["module"],
            "axioms_before": list(t["axioms_before"]),
            "axioms_after": list(t["axioms_after"]),
        }
        for t in sorted(parsed["external_certified"], key=lambda t: t["name"])
    ]

    summary = summarize_prune(parsed)
    summary.update(check_independent(parsed["independent_check"], summary, len(external)))
    return {
        "schema_version": SCHEMA_VERSION,
        "root_module": parsed["root_module"],
        "module_prefixes": list(parsed["module_prefixes"]),
        "passes_enabled": pass_list,
        "unsound_test_rule": bool(parsed["unsound_test_rule"]),
        "p3_scope_disabled_for_test": bool(parsed["p3_scope_disabled_for_test"]),
        "target_modules": list(parsed["target_modules"]),
        "classical_decidable_pairs": int(parsed["classical_decidable_pairs"]),
        "summary": summary,
        "theorems": theorems,
        "external_certified": external,
        "p4_companion_failures": dict(sorted(parsed["p4_companion_failures"].items())),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Kernel-certified transitive axiom pruning for a compiled Lean 4 Lake library (M9 v2)."
    )
    parser.add_argument("--project", type=Path, required=True, help="Path to Lake project directory.")
    parser.add_argument("--module", type=str, required=True, help="Root Lean module name (e.g. VergeCore).")
    parser.add_argument(
        "--prefix",
        action="append",
        default=None,
        help="Module-name prefix selecting target modules inside the import closure (repeatable).",
    )
    parser.add_argument(
        "--passes",
        type=str,
        default=",".join(ALL_PASSES),
        help="Comma-separated subset of " + ",".join(ALL_PASSES) + ".",
    )
    parser.add_argument("--build", action="store_true", help="Run `LEAN_NUM_THREADS=1 lake build` before pruning.")
    parser.add_argument("--timeout", type=int, default=1800, help="Timeout in seconds per Lean process.")
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON report path.")
    args = parser.parse_args(argv)

    report = prune_lean_library(
        args.project,
        args.module,
        module_prefixes=args.prefix,
        passes=[p for p in args.passes.split(",") if p],
        build_first=args.build,
        timeout_seconds=args.timeout,
    )
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    s = report["summary"]
    print(
        f"VERGE_M9V2_LEAN_PRUNE [{report['root_module']} / {','.join(report['module_prefixes'])}]: "
        f"proof_constants={s['proof_constants']} with_axioms={s['with_axioms']} "
        f"certified_reductions={s['certified_reductions_total']} "
        f"became_axiom_free={s['became_axiom_free']} "
        f"steps_by_pass={s['certified_reduction_steps_by_pass']} "
        f"kernel_rejected={s['kernel_rejected_candidates']} "
        f"independent_check_covered={s['independent_check_covered']} "
        f"independent_check_mismatches={s['independent_check_mismatches']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
