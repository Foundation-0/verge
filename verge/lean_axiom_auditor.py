"""
Stage-2 Live Lean 4 Proof-Term, Axiom-Footprint, Unused-Hypothesis & Extended-Frege Auditor (M9 + M3 + DI-1).

Runs a real Lean 4 metaprogram against any compiled Lake library (.olean environment) via
`LEAN_NUM_THREADS=1 lake env lean` in an isolated temporary directory (zero modifications to
the target repository). Computes in exact integer / Fraction arithmetic (zero floats, zero bare asserts):
  1. Exact kernel axiom footprint per theorem via `Lean.CollectAxioms.collect` (`[]` vs `propext`,
     `Classical.choice`, `Quot.sound`, `sorryAx`, or custom axioms).
  2. Exact unused-binder / dead-hypothesis detection (`M9`) by lockstep traversal of each theorem's
     type (`Expr.forallE`) and kernel proof term (`Expr.lam`), separating provably dead `Prop`
     hypotheses from unused value parameters.
  3. Exact proof-DAG & inter-theorem Extended-Frege lemma-reuse compression ratios (`M3`):
       - intra-proof kernel DAG sharing ratio: sum(tree_nodes) / sum(dag_nodes)
       - inter-theorem EF lemma-reuse ratio (DAG call-site inlining, charging full library def cost)
       - full unfactored tree vs factored library DAG ratio
  4. DI-1 axiom-inflation guard comparing a baseline library audit against a candidate audit.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from verge.exact import frac_str, require


class LeanMemoryLimitExceededError(RuntimeError):
    """Raised when the Lean audit subprocess hits the configured `lean -M` allocator ceiling."""

    def __init__(self, message: str, max_memory_mib: int) -> None:
        super().__init__(message)
        self.max_memory_mib = max_memory_mib

JSON_MARKER = "VERGE_M9_AUDIT_JSON:"

STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

DEFAULT_MAX_TREE_DAG_NODES = 100_000
DEFAULT_MAX_TREE_NODES = 10**18

_LEAN_AUDIT_TEMPLATE = r"""import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Lean.DeclarationRange
import Lean.Data.Json
import __MODULE__

open Lean Meta Elab Command

namespace VergeM9Audit

private def stripMData : Expr → Expr
  | .mdata _ e => stripMData e
  | e => e

private def childExprs : Expr → Array Expr
  | .app f a => #[f, a]
  | .lam _ t b _ => #[t, b]
  | .forallE _ t b _ => #[t, b]
  | .letE _ t v b _ => #[t, v, b]
  | .mdata _ e => #[e]
  | .proj _ _ s => #[s]
  | _ => #[]

private structure ExprStats where
  dagNodes : Nat
  treeNodes : Nat
  localDagEdges : Std.HashMap Name Nat
  localTreeCalls : Std.HashMap Name Nat
  treeCapped : Bool
  treeCapReason : String

private structure DagBuildState where
  nodeIdx : Std.HashMap Expr Nat
  children : Array (Array Nat)
  constThm : Array (Option Name)
  postOrder : Array Nat
  dagEdges : Std.HashMap Name Nat

private partial def buildDag (e0 : Expr) (localThms : Std.HashSet Name) (st : DagBuildState)
    : Nat × DagBuildState :=
  let e := stripMData e0
  match st.nodeIdx[e]? with
  | some idx => (idx, st)
  | none =>
    let idx := st.children.size
    let thmOpt : Option Name :=
      match e with
      | .const nm _ => if localThms.contains nm then some nm else none
      | _ => none
    let st1 : DagBuildState :=
      { st with
        nodeIdx := st.nodeIdx.insert e idx
        children := st.children.push #[]
        constThm := st.constThm.push thmOpt }
    let chExprs := childExprs e
    let (chIds, st2) := chExprs.foldl (init := (#[], st1)) fun (ids, s) c0 =>
      let c := stripMData c0
      let sEdge :=
        match c with
        | .const nm _ =>
          if localThms.contains nm then
            { s with dagEdges := s.dagEdges.insert nm (s.dagEdges.getD nm 0 + 1) }
          else s
        | _ => s
      let (cid, s') := buildDag c localThms sEdge
      (ids.push cid, s')
    let st3 :=
      { st2 with
        children := st2.children.set! idx chIds
        postOrder := st2.postOrder.push idx }
    (idx, st3)

/-- Bounded O(N) DAG-based expression analyser.
    Replaces per-node HashMap memoisation (`O(N * K)` memory) with single-pass DAG
    construction followed by top-down topological multiplicity propagation (`Array Nat`,
    `O(N)` memory) guarded by `dagOnly`, `maxTreeDagNodes`, and `maxTreeNodes`. -/
private def analyzeExpr (root : Expr) (localThms : Std.HashSet Name)
    (dagOnly : Bool) (maxTreeDagNodes : Nat) (maxTreeNodes : Nat) : ExprStats :=
  let rootClean := stripMData root
  let initEdges : Std.HashMap Name Nat :=
    match rootClean with
    | .const nm _ =>
      if localThms.contains nm then ({} : Std.HashMap Name Nat).insert nm 1 else {}
    | _ => {}
  let initState : DagBuildState :=
    { nodeIdx := {}
      children := #[]
      constThm := #[]
      postOrder := #[]
      dagEdges := initEdges }
  let (rootId, st) := buildDag rootClean localThms initState
  let n := st.children.size
  if dagOnly then
    { dagNodes := n
      treeNodes := n
      localDagEdges := st.dagEdges
      localTreeCalls := st.dagEdges
      treeCapped := true
      treeCapReason := "dag_only" }
  else if maxTreeDagNodes > 0 && n > maxTreeDagNodes then
    { dagNodes := n
      treeNodes := n
      localDagEdges := st.dagEdges
      localTreeCalls := st.dagEdges
      treeCapped := true
      treeCapReason := "max_tree_dag_nodes" }
  else
    Id.run do
      let mut mult : Array Nat := Array.replicate n 0
      mult := mult.set! rootId 1
      let mut treeSz : Nat := 0
      let mut treeCalls : Std.HashMap Name Nat := {}
      let mut capped : Bool := false
      for k in [:n] do
        if capped then
          break
        let u := st.postOrder[n - 1 - k]!
        let mu := mult[u]!
        treeSz := treeSz + mu
        if maxTreeNodes > 0 && treeSz > maxTreeNodes then
          capped := true
          break
        match st.constThm[u]! with
        | some nm => treeCalls := treeCalls.insert nm (treeCalls.getD nm 0 + mu)
        | none => pure ()
        for v in st.children[u]! do
          let nextMu := mult[v]! + mu
          if maxTreeNodes > 0 && nextMu > maxTreeNodes then
            capped := true
            break
          mult := mult.set! v nextMu
      if capped then
        pure { dagNodes := n
               treeNodes := n
               localDagEdges := st.dagEdges
               localTreeCalls := st.dagEdges
               treeCapped := true
               treeCapReason := "max_tree_nodes" }
      else
        pure { dagNodes := n
               treeNodes := treeSz
               localDagEdges := st.dagEdges
               localTreeCalls := treeCalls
               treeCapped := false
               treeCapReason := "" }

private def binderInfoStr : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

private structure BinderAudit where
  totalBinders : Nat
  propHypotheses : Nat
  unusedPropHypotheses : Array (String × String)
  unusedValueBinders : Array (String × String)

private partial def auditBinders (ty val : Expr) (fvars : Array Expr) (acc : BinderAudit)
    : MetaM BinderAudit := do
  match stripMData ty, stripMData val with
  | .forallE n dom body bi, .lam _ _ valBody _ =>
    let domInst := dom.instantiateRev fvars
    let isP ← try Meta.isProp domInst catch _ => pure false
    let typeUses := body.hasLooseBVar 0
    let proofUses := valBody.hasLooseBVar 0
    let acc1 : BinderAudit :=
      { totalBinders := acc.totalBinders + 1
        propHypotheses := acc.propHypotheses + (if isP then 1 else 0)
        unusedPropHypotheses :=
          if isP && !typeUses && !proofUses then
            acc.unusedPropHypotheses.push (n.toString, binderInfoStr bi)
          else
            acc.unusedPropHypotheses
        unusedValueBinders :=
          if !isP && !typeUses && !proofUses then
            acc.unusedValueBinders.push (n.toString, binderInfoStr bi)
          else
            acc.unusedValueBinders }
    Meta.withLocalDecl n bi domInst fun fvar =>
      auditBinders body valBody (fvars.push fvar) acc1
  | _, _ => pure acc

private def isTargetModule (rootMod modName : Name) : Bool :=
  modName == rootMod || rootMod.isPrefixOf modName

private def countMapToJson (m : Std.HashMap Name Nat) : Json :=
  let pairs := m.toArray.qsort fun a b => a.1.toString < b.1.toString
  Json.mkObj (pairs.toList.map fun (k, v) => (k.toString, Json.str (toString v)))

private def pairsToJson (arr : Array (String × String)) : Json :=
  Json.arr (arr.map fun (n, bi) => Json.mkObj [("name", Json.str n), ("binder_info", Json.str bi)])

def runAudit : CommandElabM Unit := do
  let env ← getEnv
  let rootMod : Name := `__MODULE__
  let modNames := env.header.moduleNames
  let mut targetModIdxs : Std.HashSet Nat := {}
  for i in [:modNames.size] do
    if isTargetModule rootMod modNames[i]! then
      targetModIdxs := targetModIdxs.insert i

  let mut localThms : Std.HashSet Name := {}
  let mut userEntries : Array (Name × String × Bool × TheoremVal) := #[]
  let mut synthEntries : Array (Name × String) := #[]
  for (nm, info) in env.constants.map₁.toList do
    match info with
    | .thmInfo tv =>
      match env.getModuleIdxFor? nm with
      | some midx =>
        if targetModIdxs.contains midx.toNat then
          let modStr := modNames[midx.toNat]!.toString
          let hasRange := (← Lean.findDeclarationRanges? nm).isSome
          if hasRange then
            let isPriv := isPrivateName nm
            localThms := localThms.insert nm
            userEntries := userEntries.push (nm, modStr, isPriv, tv)
          else
            synthEntries := synthEntries.push (nm, modStr)
      | none => pure ()
    | _ => pure ()

  let sortedEntries := userEntries.qsort fun a b => a.1.toString < b.1.toString
  let mut records : Array Json := #[]
  for (nm, modStr, isPriv, tv) in sortedEntries do
    let axiomsRaw ← Lean.collectAxioms nm
    let axiomsArr := axiomsRaw.qsort fun a b => a.toString < b.toString
    let bAudit ← liftTermElabM do
      auditBinders tv.type tv.value #[] {
        totalBinders := 0
        propHypotheses := 0
        unusedPropHypotheses := #[]
        unusedValueBinders := #[]
      }
    let eStats := analyzeExpr tv.value localThms __DAG_ONLY__ __MAX_TREE_DAG_NODES__ __MAX_TREE_NODES__
    let recJson := Json.mkObj [
      ("name", Json.str nm.toString),
      ("module", Json.str modStr),
      ("is_private", Json.bool isPriv),
      ("axioms", Json.arr (axiomsArr.map fun a => Json.str a.toString)),
      ("total_binders", Json.num bAudit.totalBinders),
      ("prop_hypotheses", Json.num bAudit.propHypotheses),
      ("unused_prop_hypotheses", pairsToJson bAudit.unusedPropHypotheses),
      ("unused_value_binders", pairsToJson bAudit.unusedValueBinders),
      ("expr_dag_nodes", Json.num eStats.dagNodes),
      ("expr_tree_nodes", Json.str (toString eStats.treeNodes)),
      ("tree_capped", Json.bool eStats.treeCapped),
      ("tree_cap_reason", Json.str eStats.treeCapReason),
      ("local_dag_edges", countMapToJson eStats.localDagEdges),
      ("local_tree_calls", countMapToJson eStats.localTreeCalls)
    ]
    records := records.push recJson

  let sortedSynth := synthEntries.qsort fun a b => a.1.toString < b.1.toString
  let mut synthRecords : Array Json := #[]
  for (nm, modStr) in sortedSynth do
    let axiomsRaw ← Lean.collectAxioms nm
    let axiomsArr := axiomsRaw.qsort fun a b => a.toString < b.toString
    synthRecords := synthRecords.push (Json.mkObj [
      ("name", Json.str nm.toString),
      ("module", Json.str modStr),
      ("axioms", Json.arr (axiomsArr.map fun a => Json.str a.toString))
    ])

  let payload := Json.mkObj [
    ("root_module", Json.str rootMod.toString),
    ("target_modules_count", Json.num targetModIdxs.size),
    ("theorems", Json.arr records),
    ("compiler_synthesized", Json.arr synthRecords)
  ]
  IO.println ("VERGE_M9_AUDIT_JSON:" ++ payload.compress)

#eval runAudit

end VergeM9Audit
"""


def _classify_axioms(axioms: list[str]) -> str:
    aset = set(axioms)
    if not aset:
        return "pure_empty"
    if "sorryAx" in aset:
        return "sorry_tainted"
    if not aset.issubset(STANDARD_AXIOMS):
        return "custom_axiom"
    if "Classical.choice" in aset:
        return "classical_choice"
    if "Quot.sound" in aset:
        return "quot_sound"
    if aset == {"propext"}:
        return "propext_only"
    return "other_standard"


def _compute_ef_metrics(theorems: list[dict]) -> dict:
    """
    Exact arbitrary-precision integer & Fraction calculation of intra-proof DAG sharing
    and inter-theorem Extended-Frege lemma-reuse compression ratios.
    """
    by_name = {t["name"]: t for t in theorems}
    names = sorted(by_name.keys())

    # Memoized exact topological DP for inlined DAG cost and inlined tree cost.
    # Cycle-safe guard (Lean forbids cyclic theorem deps, but defend explicitly).
    memo_dag: dict[str, int] = {}
    memo_tree: dict[str, int] = {}

    def inlined_dag(name: str, stack: set[str]) -> int:
        if name in memo_dag:
            return memo_dag[name]
        require(name not in stack, f"Unexpected cyclic theorem dependency on {name}")
        t = by_name[name]
        stack.add(name)
        total = int(t["expr_dag_nodes"])
        for ref_name, cnt_str in t["local_dag_edges"].items():
            if ref_name in by_name and ref_name != name:
                cnt = int(cnt_str)
                ref_cost = inlined_dag(ref_name, stack)
                total += cnt * (ref_cost - 1)
        stack.remove(name)
        memo_dag[name] = total
        return total

    def inlined_tree(name: str, stack: set[str]) -> int:
        if name in memo_tree:
            return memo_tree[name]
        require(name not in stack, f"Unexpected cyclic theorem dependency on {name}")
        t = by_name[name]
        stack.add(name)
        total = int(t["expr_tree_nodes"])
        for ref_name, cnt_str in t["local_tree_calls"].items():
            if ref_name in by_name and ref_name != name:
                cnt = int(cnt_str)
                ref_cost = inlined_tree(ref_name, stack)
                total += cnt * (ref_cost - 1)
        stack.remove(name)
        memo_tree[name] = total
        return total

    for nm in names:
        inlined_dag(nm, set())
        inlined_tree(nm, set())

    public_names = [nm for nm in names if not by_name[nm]["is_private"]]
    eval_names = public_names if public_names else names

    all_dag_sum = sum(int(by_name[nm]["expr_dag_nodes"]) for nm in names)
    public_dag_sum = sum(int(by_name[nm]["expr_dag_nodes"]) for nm in eval_names)
    public_tree_sum = sum(int(by_name[nm]["expr_tree_nodes"]) for nm in eval_names)
    public_inlined_dag_sum = sum(memo_dag[nm] for nm in eval_names)
    public_inlined_tree_sum = sum(memo_tree[nm] for nm in eval_names)

    # Top reused local lemmas across all theorems (by DAG call-site references)
    reuse_counts: Counter[str] = Counter()
    reused_by_theorems: Counter[str] = Counter()
    for nm in names:
        for ref_name, cnt_str in by_name[nm]["local_dag_edges"].items():
            if ref_name in by_name:
                reuse_counts[ref_name] += int(cnt_str)
                reused_by_theorems[ref_name] += 1

    top_reused = [
        {
            "theorem": lemma,
            "dag_call_sites": count,
            "referencing_theorems": reused_by_theorems[lemma],
            "lemma_dag_nodes": int(by_name[lemma]["expr_dag_nodes"]),
        }
        for lemma, count in sorted(
            reuse_counts.items(), key=lambda kv: (-kv[1], kv[0])
        )[:10]
    ]

    tree_exact = all(not bool(t.get("tree_capped", False)) for t in theorems)
    intra_ratio = (
        Fraction(public_tree_sum, public_dag_sum) if public_dag_sum > 0 else Fraction(0)
    )
    ef_dag_ratio = (
        Fraction(public_inlined_dag_sum, all_dag_sum) if all_dag_sum > 0 else Fraction(0)
    )
    ef_tree_ratio = (
        Fraction(public_inlined_tree_sum, all_dag_sum) if all_dag_sum > 0 else Fraction(0)
    )

    per_theorem_expansion = []
    for nm in eval_names:
        dag_n = int(by_name[nm]["expr_dag_nodes"])
        inl_n = memo_dag[nm]
        per_theorem_expansion.append(
            {
                "name": nm,
                "dag_nodes": dag_n,
                "inlined_dag_nodes": inl_n,
                "expansion_ratio_exact": frac_str(Fraction(inl_n, dag_n)) if dag_n > 0 else "0",
            }
        )
    max_expanded = max(
        per_theorem_expansion,
        key=lambda r: (Fraction(r["inlined_dag_nodes"], max(1, r["dag_nodes"])), r["name"]),
        default=None,
    )

    return {
        "total_library_theorems_all": len(names),
        "total_library_dag_nodes_all": all_dag_sum,
        "public_theorems_count": len(eval_names),
        "public_dag_nodes": public_dag_sum,
        "public_tree_nodes": str(public_tree_sum) if tree_exact else None,
        "public_tree_nodes_lower_bound": str(public_tree_sum),
        "public_inlined_dag_nodes": str(public_inlined_dag_sum),
        "public_inlined_tree_nodes": str(public_inlined_tree_sum) if tree_exact else None,
        "public_inlined_tree_nodes_lower_bound": str(public_inlined_tree_sum),
        "tree_metrics_exact": tree_exact,
        "intra_dag_sharing_ratio_exact": frac_str(intra_ratio) if tree_exact else None,
        "intra_dag_sharing_ratio_decimal_3dp": _frac_decimal(intra_ratio, 3) if tree_exact else None,
        "intra_dag_sharing_ratio_lower_bound_exact": frac_str(intra_ratio),
        "intra_dag_sharing_ratio_lower_bound_decimal_3dp": _frac_decimal(intra_ratio, 3),
        "ef_lemma_reuse_ratio_exact": frac_str(ef_dag_ratio),
        "ef_lemma_reuse_ratio_decimal_3dp": _frac_decimal(ef_dag_ratio, 3),
        "ef_full_tree_vs_library_dag_exact": frac_str(ef_tree_ratio) if tree_exact else None,
        "ef_full_tree_vs_library_dag_decimal_3dp": _frac_decimal(ef_tree_ratio, 3) if tree_exact else None,
        "ef_full_tree_vs_library_dag_lower_bound_exact": frac_str(ef_tree_ratio),
        "ef_full_tree_vs_library_dag_lower_bound_decimal_3dp": _frac_decimal(ef_tree_ratio, 3),
        "max_single_theorem_dag_expansion": max_expanded,
        "top_reused_lemmas": top_reused,
    }


def _frac_decimal(q: Fraction, places: int = 3) -> str:
    """Exact integer-scaled decimal string rounded half-up (zero IEEE-754 floats)."""
    q = Fraction(q)
    neg = q < 0
    q = abs(q)
    scale = 10**places
    scaled = q * scale
    num = scaled.numerator
    den = scaled.denominator
    # Round half-up using exact integer arithmetic
    whole, rem = divmod(num, den)
    if 2 * rem >= den:
        whole += 1
    int_part, frac_part = divmod(whole, scale)
    sign = "-" if neg and (int_part > 0 or frac_part > 0) else ""
    return f"{sign}{int_part}.{frac_part:0{places}d}"


def check_di1_axiom_inflation(base_report: dict, candidate_report: dict) -> dict:
    """
    DI-1 (M3 x M9) Guard: verifies that a candidate/compressed Lean module does not
    silently introduce axioms outside the baseline module's axiom union.
    """
    base_axioms = set(base_report["summary"]["axiom_union"])
    cand_axioms = set(candidate_report["summary"]["axiom_union"])
    inflated = sorted(cand_axioms - base_axioms)
    admitted = len(inflated) == 0
    return {
        "base_module": base_report["root_module"],
        "candidate_module": candidate_report["root_module"],
        "base_axiom_union": sorted(base_axioms),
        "candidate_axiom_union": sorted(cand_axioms),
        "inflated_axioms": inflated,
        "admitted": admitted,
        "verdict": "ADMITTED" if admitted else "AXIOM_INFLATION_DETECTED_REJECTED",
    }


def audit_lean_library(
    project_dir: Path,
    root_module: str,
    build_first: bool = False,
    timeout_seconds: int = 180,
    dag_only: bool = False,
    max_tree_dag_nodes: int = DEFAULT_MAX_TREE_DAG_NODES,
    max_tree_nodes: int = DEFAULT_MAX_TREE_NODES,
    max_memory_mib: int | None = None,
) -> dict:
    """
    Audits a compiled Lean 4 Lake library sequentially (`LEAN_NUM_THREADS=1`).
    Does not write any files into `project_dir`.

    Memory / tree-expansion safeguards:
      - `dag_only`: skip tree-unrolling multiplicity pass completely (pure DAG audit).
      - `max_tree_dag_nodes`: cap single-theorem DAG size for tree unrolling (0 = unbounded).
      - `max_tree_nodes`: cap single-theorem unrolled tree size / node multiplicity (0 = unbounded;
        default 10^18 keeps every Lean Nat multiplicity unboxed in 64-bit registers).
      - `max_memory_mib`: optional hard Lean allocator ceiling via `lean -M <MiB>`.
    """
    project_path = Path(project_dir).resolve()
    require(project_path.is_dir(), f"Lean project directory does not exist: {project_path}")
    require(
        root_module.replace(".", "").replace("_", "").isalnum(),
        f"Invalid Lean module identifier: {root_module}",
    )
    require(
        isinstance(dag_only, bool),
        f"dag_only must be bool, got {type(dag_only).__name__}",
    )
    require(
        isinstance(max_tree_dag_nodes, int) and not isinstance(max_tree_dag_nodes, bool) and max_tree_dag_nodes >= 0,
        f"max_tree_dag_nodes must be a non-negative int, got {max_tree_dag_nodes!r}",
    )
    require(
        isinstance(max_tree_nodes, int) and not isinstance(max_tree_nodes, bool) and max_tree_nodes >= 0,
        f"max_tree_nodes must be a non-negative int, got {max_tree_nodes!r}",
    )
    if max_memory_mib is not None:
        require(
            isinstance(max_memory_mib, int) and not isinstance(max_memory_mib, bool) and max_memory_mib > 0,
            f"max_memory_mib must be a positive int or None, got {max_memory_mib!r}",
        )

    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = "1"

    if build_first:
        build_proc = subprocess.run(
            ["lake", "build", root_module],
            cwd=str(project_path),
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            check=False,
        )
        require(
            build_proc.returncode == 0,
            f"lake build {root_module} failed (rc={build_proc.returncode}): "
            f"{build_proc.stderr[-800:] or build_proc.stdout[-800:]}",
        )

    script_src = (
        _LEAN_AUDIT_TEMPLATE.replace("__MODULE__", root_module)
        .replace("__DAG_ONLY__", "true" if dag_only else "false")
        .replace("__MAX_TREE_DAG_NODES__", str(max_tree_dag_nodes))
        .replace("__MAX_TREE_NODES__", str(max_tree_nodes))
    )
    with tempfile.TemporaryDirectory(prefix="verge_m9_audit_") as tmp_dir:
        script_path = Path(tmp_dir) / "VergeM9AuditRunner.lean"
        script_path.write_text(script_src, encoding="utf-8")
        lean_cmd = ["lake", "env", "lean"]
        if max_memory_mib is not None:
            lean_cmd.extend(["-M", str(max_memory_mib)])
        lean_cmd.append(str(script_path))
        proc = subprocess.run(
            lean_cmd,
            cwd=str(project_path),
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            check=False,
        )
        combined_out = proc.stdout + proc.stderr
        if proc.returncode != 0 and max_memory_mib is not None:
            low_out = combined_out.lower()
            if (
                "excessive memory consumption" in low_out
                or "out of memory" in low_out
                or proc.returncode in (-9, 137)
            ):
                raise LeanMemoryLimitExceededError(
                    f"Lean M9 audit metaprogram exceeded max_memory_mib={max_memory_mib} "
                    f"(rc={proc.returncode}): {combined_out[:1500]}",
                    max_memory_mib=max_memory_mib,
                )
        require(
            proc.returncode == 0,
            f"Lean M9 audit metaprogram failed (rc={proc.returncode}): "
            f"{combined_out[:1500]}",
        )

    raw_json = None
    for line in proc.stdout.splitlines():
        if line.startswith(JSON_MARKER):
            raw_json = line[len(JSON_MARKER) :]
            break
    require(raw_json is not None, "Audit metaprogram did not emit VERGE_M9_AUDIT_JSON marker")
    parsed = json.loads(raw_json)

    all_theorems = parsed["theorems"]
    compiler_synthesized = parsed.get("compiler_synthesized", [])
    public_theorems = [t for t in all_theorems if not t["is_private"]]
    private_theorems = [t for t in all_theorems if t["is_private"]]

    axiom_classes: Counter[str] = Counter()
    axiom_union: set[str] = set()
    private_axiom_union: set[str] = set()
    for t in private_theorems:
        private_axiom_union.update(t["axioms"])
    synth_non_empty = [
        {"name": s["name"], "module": s["module"], "axioms": list(s["axioms"])}
        for s in compiler_synthesized
        if s["axioms"]
    ]
    unused_prop_theorems: list[dict] = []
    unused_value_theorems: list[dict] = []
    total_binders = 0
    total_prop_hyps = 0
    total_unused_prop_hyps = 0
    total_unused_val_binders = 0

    enriched_public = []
    tree_capped_theorems: list[dict] = []
    for t in all_theorems:
        if t.get("tree_capped", False):
            tree_capped_theorems.append(
                {
                    "name": t["name"],
                    "dag_nodes": int(t["expr_dag_nodes"]),
                    "reason": str(t.get("tree_cap_reason", "")),
                }
            )
    for t in public_theorems:
        axs = list(t["axioms"])
        cls = _classify_axioms(axs)
        axiom_classes[cls] += 1
        axiom_union.update(axs)
        total_binders += int(t["total_binders"])
        total_prop_hyps += int(t["prop_hypotheses"])
        u_props = list(t["unused_prop_hypotheses"])
        u_vals = list(t["unused_value_binders"])
        total_unused_prop_hyps += len(u_props)
        total_unused_val_binders += len(u_vals)
        if u_props:
            unused_prop_theorems.append({"name": t["name"], "unused_prop_hypotheses": u_props})
        if u_vals:
            unused_value_theorems.append({"name": t["name"], "unused_value_binders": u_vals})
        enriched_public.append(
            {
                "name": t["name"],
                "module": t["module"],
                "axioms": axs,
                "axiom_class": cls,
                "total_binders": int(t["total_binders"]),
                "prop_hypotheses": int(t["prop_hypotheses"]),
                "unused_prop_hypotheses": u_props,
                "unused_value_binders": u_vals,
                "expr_dag_nodes": int(t["expr_dag_nodes"]),
                "expr_tree_nodes": str(t["expr_tree_nodes"]),
                "tree_capped": bool(t.get("tree_capped", False)),
                "tree_cap_reason": str(t.get("tree_cap_reason", "")),
                "local_dag_edge_count": sum(int(v) for v in t["local_dag_edges"].values()),
            }
        )

    ef_metrics = _compute_ef_metrics(all_theorems)
    ef_metrics["tree_metrics_exact"] = len(tree_capped_theorems) == 0
    pure_count = axiom_classes.get("pure_empty", 0)

    return {
        "schema_version": "verge-stage2-lean-m9-audit-v1",
        "root_module": parsed["root_module"],
        "target_modules_count": int(parsed["target_modules_count"]),
        "audit_limits": {
            "dag_only": dag_only,
            "max_tree_dag_nodes": max_tree_dag_nodes,
            "max_tree_nodes": str(max_tree_nodes),
            "max_memory_mib": max_memory_mib,
            "tree_capped_theorems_count": len(tree_capped_theorems),
            "tree_capped_theorems": tree_capped_theorems,
        },
        "summary": {
            "public_theorems": len(public_theorems),
            "private_theorems": len(private_theorems),
            "total_user_theorems": len(all_theorems),
            "pure_empty_axiom_theorems": pure_count,
            "all_public_pure_empty": pure_count == len(public_theorems),
            "all_user_pure_empty": (pure_count == len(public_theorems)) and (len(private_axiom_union) == 0),
            "axiom_class_counts": dict(sorted(axiom_classes.items())),
            "axiom_union": sorted(axiom_union),
            "private_axiom_union": sorted(private_axiom_union),
            "compiler_synthesized_count": len(compiler_synthesized),
            "compiler_synthesized_non_empty_axioms": synth_non_empty,
            "total_public_binders": total_binders,
            "total_public_prop_hypotheses": total_prop_hyps,
            "unused_prop_hypotheses_count": total_unused_prop_hyps,
            "unused_value_binders_count": total_unused_val_binders,
            "theorems_with_unused_prop_hypotheses": unused_prop_theorems,
            "theorems_with_unused_value_binders": unused_value_theorems,
        },
        "ef_compression": ef_metrics,
        "public_theorems": enriched_public,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Live M9 Lean 4 axiom, unused-hypothesis, and proof-DAG compression auditor."
    )
    parser.add_argument("--project", type=Path, required=True, help="Path to Lake project directory.")
    parser.add_argument("--module", type=str, required=True, help="Root Lean module name (e.g. VergeCore).")
    parser.add_argument("--build", action="store_true", help="Run `LEAN_NUM_THREADS=1 lake build` first.")
    parser.add_argument("--dag-only", action="store_true", help="Skip tree unrolling; audit DAG metrics only.")
    parser.add_argument(
        "--max-tree-dag-nodes",
        type=int,
        default=DEFAULT_MAX_TREE_DAG_NODES,
        help="Cap single-theorem DAG size for tree unrolling (0 = unbounded).",
    )
    parser.add_argument(
        "--max-tree-nodes",
        type=int,
        default=DEFAULT_MAX_TREE_NODES,
        help="Cap single-theorem unrolled tree size / node multiplicity (0 = unbounded).",
    )
    parser.add_argument(
        "--max-memory-mib",
        type=int,
        default=None,
        help=(
            "Optional Lean allocator memory ceiling in MiB (`lean -M`). "
            "Values below the Lean environment import baseline (roughly 800 MiB for VergeCore) "
            "fail before theorem auditing with LeanMemoryLimitExceededError."
        ),
    )
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON report path.")
    args = parser.parse_args(argv)

    report = audit_lean_library(
        args.project,
        args.module,
        build_first=args.build,
        dag_only=args.dag_only,
        max_tree_dag_nodes=args.max_tree_dag_nodes,
        max_tree_nodes=args.max_tree_nodes,
        max_memory_mib=args.max_memory_mib,
    )
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    s = report["summary"]
    ef = report["ef_compression"]
    lim = report["audit_limits"]
    intra_str = (
        f"intra_dag={ef['intra_dag_sharing_ratio_decimal_3dp']}x"
        if ef["tree_metrics_exact"]
        else f"intra_dag_lower_bound>={ef['intra_dag_sharing_ratio_lower_bound_decimal_3dp']}x(capped)"
    )
    print(
        f"VERGE_M9_LEAN_AUDIT [{report['root_module']}]: "
        f"public_thms={s['public_theorems']} private_thms={s['private_theorems']} "
        f"pure_empty={s['pure_empty_axiom_theorems']}/{s['public_theorems']} "
        f"axiom_union={s['axiom_union']} "
        f"unused_prop_hyps={s['unused_prop_hypotheses_count']} "
        f"unused_val_binders={s['unused_value_binders_count']} "
        f"{intra_str} "
        f"ef_reuse={ef['ef_lemma_reuse_ratio_decimal_3dp']}x "
        f"tree_capped={lim['tree_capped_theorems_count']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
