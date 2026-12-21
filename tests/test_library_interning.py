#!/usr/bin/env python3
"""
Tests for library-wide interning of Lean proof terms and for closed-subterm factoring.

Synthetic term graphs check the greedy planner without Lean. Small Lean libraries check which terms
are merged and which stay apart. A fixture library and VergeCore itself are then factored, rebuilt,
compared with the original by the DI-1 gate and replayed with `leanchecker --fresh`.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from verge.exact import require
from verge.lean_axiom_auditor import _compute_ef_metrics, audit_lean_library, check_di1_axiom_inflation
from verge.subterm_factoring import (
    Closed,
    Declaration,
    TermGraph,
    closed_subterm_score,
    declaration_cost,
    factor_library,
    greedy_factor,
    load_term_table,
    term_source,
)


# --- Synthetic term graphs -------------------------------------------------------------------------


def _spine(graph: TermGraph, head: str, length: int) -> int:
    """`head a0 a1 ...`, a closed term with `2 * length + 1` nodes."""
    node = graph.add("c", head, source=f"@{head}")
    for i in range(length):
        arg = graph.add("c", f"{head}.a{i}", source=f"@{head}.a{i}")
        node = graph.add("a", "", (node, arg))
    return node


def test_greedy_planner() -> dict:
    graph = TermGraph()
    prop = graph.add("c", "P", source="@P")
    shared = _spine(graph, "s", 4)
    decls = []
    for i in range(3):
        head = graph.add("c", f"use{i}", source=f"@use{i}")
        decls.append(Declaration(f"t{i}", "M", prop, graph.add("a", "", (head, shared)), rewritable=True))
    closed = {shared: Closed(prop, True)}
    before = [(d.name, d.type_root, d.value_root) for d in decls]
    plan = greedy_factor(graph, decls, closed)

    # Nine nodes used three times, with a one-node type: (3 - 1) * 9 - 3 - 1 = 14.
    require(closed_subterm_score(3, 9, 1) == 14, "Score formula")
    require([(p.size, p.uses, p.score, p.gain) for p in plan.picks] == [(9, 3, 14, 14)], f"{plan.picks}")
    require((plan.base_total, plan.total) == (36, 22), f"Totals {plan.base_total}, {plan.total}")
    require(
        plan.total == sum(declaration_cost(graph, d) for d in plan.declarations),
        "The total must be a fresh count over all declarations",
    )
    require([(d.name, d.type_root, d.value_root) for d in decls] == before, "The input was modified")
    require([d.type_root for d in plan.declarations[:3]] == [prop] * 3, "A statement was rewritten")

    # Nothing is factored if it has one user, if its users may not be rewritten, if they sit in
    # different modules, or if the new constant costs as much as it saves.
    def no_picks(label: str, changed: list[Declaration], table: dict[int, Closed]) -> None:
        got = greedy_factor(graph, changed, table)
        require(got.picks == [] and got.total == got.base_total, f"{label}: {got.picks}")

    no_picks("one user", decls[:1], closed)
    no_picks("frozen", [Declaration(d.name, "M", prop, d.value_root) for d in decls], closed)
    no_picks("modules", [Declaration(d.name, d.name, prop, d.value_root, True) for d in decls], closed)
    pair = _spine(graph, "q", 1)
    small = [
        Declaration(f"q{i}", "M", prop, graph.add("a", "", (graph.add("c", f"v{i}"), pair)), True)
        for i in range(2)
    ]
    require(closed_subterm_score(2, 3, 1) == 0, "Break-even score")
    no_picks("break-even", small, {pair: Closed(prop, True)})

    # The score overestimates when the proof still needs part of the subterm elsewhere.
    inner = graph.nodes[shared][2][0]
    overlapping = [
        Declaration(f"o{i}", "M", prop, graph.add("a", "", (graph.add("a", "", (inner, prop)), d.value_root)), True)
        for i, d in enumerate(decls)
    ]
    require(greedy_factor(graph, overlapping, closed).picks == [], "Overlap was counted as a gain")
    return {"planned_gain": plan.delta_k}


def test_binders_and_source() -> dict:
    graph = TermGraph()
    nat = graph.add("c", "Nat", source="@Nat")
    b0, b1 = graph.add("b", "0"), graph.add("b", "1")
    inner = graph.add("f", "", (nat, b1))
    outer = graph.add("f", "", (nat, inner))
    require([graph.loose[n] for n in (b0, b1, inner, outer)] == [1, 2, 1, 0], "Loose variable ranges")
    refused = 0
    for old, new in ((b0, nat), (nat, inner)):
        try:
            graph.replace(outer, old, new)
        except RuntimeError:
            refused += 1
    try:
        load_term_table({"rows": [["b 0", [], ""], ["c Nat ", [], "@Nat"]], "closed": [[0, 1, False]]})
    except RuntimeError:
        refused += 1
    require(refused == 3, "Open subterms must never be replaced or offered as closed")

    # Every lambda and let needs `@`, and one in head position also needs parentheses.
    applied = graph.add("a", "", (outer, nat))
    require(term_source(graph, outer) == "@(fun (_x0 : @Nat) => @(fun (_x1 : @Nat) => @_x0))", "Lambda source")
    require(term_source(graph, applied).startswith("((@(fun "), term_source(graph, applied))
    let = graph.add("l", "", (nat, nat, b0))
    require(term_source(graph, let) == "@(let _x0 : @Nat := @Nat; @_x0)", "Let source")
    return {"open_subterms_refused": refused}


def test_closure_and_inlining_metrics() -> dict:
    """`T` uses `M` twice and `L` three times, and `M` uses `L` once through two edges."""

    def thm(name: str, nodes: int, edges: dict[str, int], private: bool = False) -> dict:
        return {
            "name": name,
            "is_private": private,
            "expr_dag_nodes": nodes,
            "expr_tree_nodes": str(nodes),
            "local_dag_edges": edges,
            "local_tree_calls": edges,
            "local_const_nodes": {k: 1 for k in edges},
            "beta_inlined_dag_nodes": None,
            "beta_inlined_capped": True,
            "tree_capped": False,
        }

    theorems = [
        thm("L", 10, {}, private=True),
        thm("M", 20, {"L": 2}, private=True),
        thm("T", 30, {"L": 3, "M": 2}),
    ]
    metrics = _compute_ef_metrics(theorems, 45)
    # Inlined: M = 20 + 2*10 - 1 = 39 and T = 30 + 3*10 - 1 + 2*39 - 1 = 136. Closure of T: 60.
    require(metrics["public_inlined_dag_nodes"] == "136", f"Inlined: {metrics}")
    require(metrics["public_shared_closure_dag_nodes"] == "60", f"Closure: {metrics}")
    require(metrics["ef_lemma_reuse_ratio_exact"] == "34/15", f"Reuse: {metrics}")
    require(metrics["ef_shared_closure_ratio_exact"] == "1", f"Closure ratio: {metrics}")
    require(metrics["library_interning_ratio_exact"] == "4/3", f"Interning ratio: {metrics}")
    require(metrics == _compute_ef_metrics(theorems[::-1], 45), "Metrics depend on the theorem order")
    refused = False
    try:
        _compute_ef_metrics(theorems, 61)
    except RuntimeError:
        refused = True
    require(refused, "An interned library larger than the sum of its proofs must be refused")
    return {"inlined": 136, "shared_closure": 60}


# --- Lean fixtures ---------------------------------------------------------------------------------

_SUPPORT = """import Lean
open Lean Elab Command Term

/-- Wrap a term in metadata, which the kernel ignores. -/
elab "md% " t:term:max : term <= ty => return .mdata (KVMap.empty.insert `verge (.ofBool true)) (← elabTermEnsuringType t ty)

/-- Fail the build unless the stored proof really contains metadata. -/
elab "#require_mdata " n:ident : command => do
  match ← getConstInfo n.getId with
  | .thmInfo v => unless (v.value.find? (·.isMData)).isSome do throwError "no metadata left"
  | _ => throwError "not a theorem"
"""

_XYZ = [
    "theorem {} (a b : Nat) (h : a = b) : b = a := @Eq.symm Nat a b h",
    "theorem {} (a b c : Nat) (h : a = b) (k : b = c) : a = c := @Eq.trans Nat a b c h k",
    "theorem {} (p q : Prop) (h : p ∧ q) : q ∧ p := @And.intro q p (@And.right p q h) (@And.left p q h)",
]

# Library: (source, nodes of each proof, nodes of the interned library).
_INTERNING_CASES: dict[str, tuple[str, list[int], int]] = {
    "Mdata": (
        "import Support\n"
        "theorem plain (a b : Nat) (h : a = b) : b = a := @Eq.symm Nat a b h\n"
        "theorem tagged (a b : Nat) (h : a = b) : b = a := md% (@Eq.symm Nat (md% a) b (md% (md% h)))\n"
        "#require_mdata tagged\n",
        [16, 16],
        16,
    ),
    "Binders": (
        "theorem named : ∀ (p : Prop), p → p := fun p h => h\n"
        "theorem renamed : ∀ (q : Prop), q → q := fun q k => k\n"
        "theorem implicit : ∀ {r : Prop}, r → r := @fun {r} m => m\n",
        [4, 4, 4],
        4,
    ),
    # Only the two bound variables are equal: `Type` and `Type 1` are different sorts.
    "Levels": (
        "theorem low : ∀ (α : Type) (a : α), a = a := fun α a => @rfl.{1} α a\n"
        "theorem high : ∀ (α : Type 1) (a : α), a = a := fun α a => @rfl.{2} α a\n",
        [8, 8],
        14,
    ),
    # `Nat`, `@rfl` and `@rfl Nat` are shared. The proofs differ in one loose variable.
    "Loose": (
        "theorem outer : ∀ (a b : Nat), a = a := fun a b => @rfl Nat a\n"
        "theorem inner : ∀ (a b : Nat), b = b := fun a b => @rfl Nat b\n",
        [7, 7],
        11,
    ),
    "OrderA": ("\n".join(t.format(n) for t, n in zip(_XYZ, "abc")), [16, 22, 23], 52),
    "OrderB": ("\n".join(t.format(n) for t, n in zip(_XYZ[::-1], "abc")), [23, 22, 16], 52),
}

# Closed proofs that several theorems repeat, under implicit binders, a `let`, universe levels and
# `Classical.em`. `pureA` and `pureB` must not pick up the axioms of the other two.
# Give the let in pureB an expected type so both chains elaborate with the same numeral indices.
_CHAIN = "(Nat.le_succ_of_le " * 5 + "(Nat.le_refl 3)" + ")" * 5
# The proposition's nodes remain in both statements after extraction. Use enough proof-only
# applications to pay for the new declaration, including those retained nodes.
_CHOICE = "(Or.symm " * 24 + "(Classical.em (3 ≤ 8))" + ")" * 24
_LEVELS = "(Eq.symm " * 4 + "(@rfl (Type u → Type u) id)" + ")" * 4
_FACTOR_SOURCE = f"""namespace Fac

/-- A comment with theorem decoy : False in it. -/
theorem pureA {{a : Nat}} (h : a ≤ 3) : a ≤ 8 := Nat.le_trans h {_CHAIN}

theorem pureB : ∀ {{b : Nat}}, b ≤ 3 → b ≤ 8 ∧ True :=
  fun {{b}} h => let k : b ≤ 8 := Nat.le_trans h {_CHAIN}; ⟨k, trivial⟩

theorem choiceA : True ∧ (3 ≤ 8 ∨ ¬ 3 ≤ 8) := ⟨trivial, {_CHOICE}⟩

theorem choiceB : (3 ≤ 8 ∨ ¬ 3 ≤ 8) ∧ True := ⟨{_CHOICE}, trivial⟩

theorem levelA.{{u}} {{α : Type u}} (a : α) : a = a ∧ (id : Type u → Type u) = id := ⟨rfl, {_LEVELS}⟩

theorem levelB.{{u}} {{α : Type u}} (a : α) : (id : Type u → Type u) = id ∧ a = a := ⟨{_LEVELS}, rfl⟩

end Fac
"""


def _write_project(root: Path, sources: dict[str, str]) -> None:
    root.mkdir()
    (root / "lean-toolchain").write_bytes((REPO_ROOT / "lean" / "lean-toolchain").read_bytes())
    lakefile = 'name = "fixture"\n'
    for name, text in sources.items():
        (root / f"{name}.lean").write_text(text, encoding="utf-8")
        lakefile += f'\n[[lean_lib]]\nname = "{name}"\n'
    (root / "lakefile.toml").write_text(lakefile, encoding="utf-8")


def _interning_fixtures(tmp: Path) -> dict:
    project = tmp / "interning"
    _write_project(project, {"Support": _SUPPORT, **{k: v[0] for k, v in _INTERNING_CASES.items()}})
    results = {}
    for name, (_, per_theorem, library) in _INTERNING_CASES.items():
        report = audit_lean_library(
            project, name, build_first=True, dag_only=True, inline_beta=False, emit_term_table=True
        )
        ef = report["ef_compression"]
        nodes = [int(t["expr_dag_nodes"]) for t in report["public_theorems"]]
        got = ef["library_interned_proof_nodes"]
        by_source = nodes if name.startswith("Order") else sorted(nodes)
        require(by_source == per_theorem, f"{name}: proofs have {nodes} nodes, expected {per_theorem}")
        require(got == library, f"{name}: library has {got} nodes, expected {library}")
        require(got <= sum(nodes), f"{name}: interning added nodes")
        require(
            ef["library_interned_declaration_nodes"] <= ef["total_declaration_nodes"],
            f"{name}: interning added declaration nodes",
        )
        graph, _, closed = load_term_table(report["term_table"])
        require(len(set(graph.nodes)) == len(graph.nodes), f"{name}: duplicate row in the term table")
        require(all(graph.is_closed(n) for n in closed), f"{name}: open subterm offered as closed")
        results[name] = {"per_theorem_nodes": nodes, "library_nodes": got}
    return results


def _factor_and_check(project: Path, module: str, out: Path) -> dict:
    """Run the factoring and check the rebuilt library again from separate audits."""
    result = factor_library(project, module, out)
    require(result["verified"] is True, f"{module}: not verified: {result}")
    require(result["kernel_replay_verified"] is True, f"{module}: `leanchecker --fresh` failed")
    with ThreadPoolExecutor(max_workers=2) as pool:
        base, cand = pool.map(
            lambda p: audit_lean_library(p, module, build_first=False, dag_only=True, inline_beta=False),
            (project, out),
        )
    after = {d["key"]: d for d in cand["declarations"]}
    for d in base["declarations"]:
        new = after.get(d["key"])
        require(new is not None, f"{module}: {d['name']} disappeared")
        require(new["statement_digest"] == d["statement_digest"], f"{module}: {d['name']} changed its statement")
        require(set(new["axioms"]) <= set(d["axioms"]), f"{module}: {d['name']} gained an axiom")
    base_total = sum(d["cost_nodes"] for d in base["declarations"])
    ef_total = sum(d["cost_nodes"] for d in cand["declarations"])
    require(ef_total < base_total, f"{module}: {ef_total} nodes after factoring, {base_total} before")
    require(
        (base_total, ef_total) == (result["base_total_nodes"], result["planned_total_nodes"]),
        f"{module}: Lean counts {base_total} and {ef_total}, planned {result}",
    )
    gate = check_di1_axiom_inflation(cand, base)
    require(gate["admitted"] is False, f"{module}: the gate must reject undoing the factoring")
    return {
        "base_total": base_total,
        "ef_total": ef_total,
        "new_constants": len(result["picks"]),
        "delta_k": base_total - ef_total,
        "shorter_theorems": sum(
            after[d["key"]]["cost_nodes"] < d["cost_nodes"] for d in base["declarations"]
        ),
        "axioms_by_theorem": {
            d["name"]: after[d["key"]]["axioms"] for d in base["declarations"] if d["axioms"]
        },
    }


def _factoring_fixture(tmp: Path) -> dict:
    project = tmp / "factoring"
    _write_project(project, {"Fac": _FACTOR_SOURCE})
    result = _factor_and_check(project, "Fac", tmp / "factored")
    axioms = result.pop("axioms_by_theorem")
    require(result["shorter_theorems"] == 6, f"Every theorem repeats a closed proof: {result}")
    # Classical.em has three transitive axiom dependencies.
    expected = ["Classical.choice", "Quot.sound", "propext"]
    require(
        axioms == {"Fac.choiceA": expected, "Fac.choiceB": expected},
        f"Axioms after factoring: {axioms}",
    )
    return result


def _nothing_to_factor(tmp: Path) -> dict:
    project, out = tmp / "single", tmp / "single_out"
    _write_project(project, {"Single": "theorem only (p : Prop) (h : p) : p := h\n"})
    result = factor_library(project, "Single", out)
    require(result["picks"] == [] and result["verified"] is False, f"Nothing to factor: {result}")
    require(not out.exists(), "No project may be written without a gain")
    return {"picks": 0}


def _vergecore(tmp: Path) -> dict:
    result = _factor_and_check(REPO_ROOT / "lean", "VergeCore", tmp / "vergecore")
    # The user declarations are axiom-free. Lean's generated injectivity theorems use propext.
    expected = {
        f"VergeCore.{name}.injEq": ["propext"]
        for name in (
            "CompressionState.mk", "EFCompressionSpec.mk", "EqModel.mk", "EqTerm.add",
            "EqTerm.const", "EqTerm.mul", "EqTerm.var", "Equation.mk", "Z.mk",
        )
    }
    axioms = result.pop("axioms_by_theorem")
    require(axioms == expected, f"VergeCore axiom footprint changed: {axioms}")
    return result


def test_lean_libraries() -> dict:
    jobs = {
        "interning": _interning_fixtures,
        "factored_fixture": _factoring_fixture,
        "nothing_to_factor": _nothing_to_factor,
        "factored_vergecore": _vergecore,
    }
    with tempfile.TemporaryDirectory(prefix="verge_interning_") as tmp_dir:
        # Separate projects. Each job runs one single-threaded Lean process at a time, or two audits.
        with ThreadPoolExecutor(max_workers=len(jobs)) as pool:
            futures = {name: pool.submit(job, Path(tmp_dir)) for name, job in jobs.items()}
            return {name: future.result() for name, future in futures.items()}


def main() -> int:
    tests = [
        test_greedy_planner,
        test_binders_and_source,
        test_closure_and_inlining_metrics,
        test_lean_libraries,
    ]
    results = {test.__name__: test() for test in tests}
    print(json.dumps({"verdict": "PASS", "tests": len(tests), "results": results}, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
