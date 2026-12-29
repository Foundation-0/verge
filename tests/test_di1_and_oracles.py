#!/usr/bin/env python3
"""
Lean-free regression tests for the DI-1 gate and the synthetic Suite B and Suite C oracles.

Each test shows that a check can fail: forged proof steps, partly symmetric definitions, null banks
that really do factor their targets, and altered audit reports. The DI-1 cases that need a real Lean
environment are in `test_lean_axiom_auditor.py`.
"""

from __future__ import annotations

from collections.abc import Callable
import copy
from fractions import Fraction
import json
from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from verge.ef_compression import (
    ProofDAG,
    build_frege_dag,
    eval_asymmetric_target_control,
    eval_random_null_definitions,
    ground_target_polys,
    is_sn_invariant,
    null_definition_weights,
    p_add,
    p_swap_vars,
    p_var,
    sum_chain,
)
from verge.exact import require
from verge.lean_axiom_auditor import _statement_digests, check_di1_axiom_inflation
from verge.reverse_math import ALL_AXIOMS, check_proof_term


def _one_step(lhs: str, rhs: str, axiom: str, definitions: dict[str, str] | None = None) -> str:
    term = {
        "name": "one_step",
        "goal_lhs": lhs,
        "goal_rhs": rhs,
        "steps": [{"lhs": lhs, "rhs": rhs, "axiom": axiom}],
    }
    if definitions is not None:
        term["definitions"] = definitions
    ok, reason = check_proof_term(set(ALL_AXIOMS), term)
    require(ok == (reason == "OK"), f"Inconsistent verdict: {ok}, {reason}")
    return reason


def test_step_checker() -> dict:
    genuine = {
        "ADD_COMM": ("x + y", "y + x"),
        "ADD_ASSOC": ("(x + y) + z", "x + (y + z)"),
        "MUL_COMM": ("x*y", "y*x"),
        "DISTRIB": ("x*(y + z)", "x*y + x*z"),
        "ZERO_ID": ("x + 0", "x"),
        "ADD_INV": ("x + -x", "0"),
    }
    for axiom, (lhs, rhs) in genuine.items():
        require(_one_step(lhs, rhs, axiom) == "OK", f"Rejected a genuine {axiom} step")

    rejected = 0
    for label in [*ALL_AXIOMS, "REFL"]:
        reason = _one_step("0", "1", label)
        require(reason == f"AXIOM_MISMATCH_AT_0:{label}", f"0 = 1 by {label}: {reason}")
        rejected += 1
        for axiom, (lhs, rhs) in genuine.items():
            if axiom != label:
                reason = _one_step(lhs, rhs, label)
                require(reason == f"AXIOM_MISMATCH_AT_0:{label}", f"{axiom} step as {label}: {reason}")
                rejected += 1

    require(_one_step("x", "x", "ADD_COMM") != "OK", "A step that does nothing must not add an axiom")
    require(_one_step("x + ", "x", "ZERO_ID") == "SYNTAX_ERROR_AT_0", "Accepted malformed syntax")
    require(_one_step("f(x) + y", "y + f(x)", "ADD_COMM", {"f(x)": "x*x"}) == "OK", "Definition rejected")
    for definitions in ({"0": "1"}, {"0 = ": ""}, {"x + y": "0"}):
        reason = _one_step("0", "1", "REFL", definitions)
        require(reason == "SYNTAX_ERROR_AT_0", f"Definitions {definitions} redefined syntax: {reason}")
    return {"genuine_steps_accepted": len(genuine), "mislabeled_steps_rejected": rejected}


def test_symmetry_check() -> dict:
    partial = p_add(p_var(0), p_var(1))
    require(p_swap_vars(partial, 0, 1) == partial, "x0 + x1 must be fixed by the first swap")
    require(is_sn_invariant(partial, 2), "x0 + x1 is symmetric at N=2")
    require(not is_sn_invariant(partial, 3), "x0 + x1 must be rejected at N=3")
    for n in range(3, 7):
        full = p_var(0)
        for i in range(1, n):
            full = p_add(full, p_var(i))
        require(is_sn_invariant(full, n), f"The full sum is symmetric at N={n}")
        for block in range(1, n):
            head = p_var(0)
            for i in range(1, block):
                head = p_add(head, p_var(i))
            require(not is_sn_invariant(head, n), f"A sum of {block} variables passed at N={n}")
    return {"x0_plus_x1_rejected_at_n3": True}


def test_nulls_can_fail() -> dict:
    n, seed = 6, 1
    weights = null_definition_weights(n, seed)

    # The expanded proof of r1*r2, where r1 = sum w_i*x_i and r2 = sum w_i*x_i^2 are in the bank.
    dag = ProofDAG(n)
    terms = [
        dag.scale(Fraction(weights[i] * weights[j]), dag.mul(dag.var(i), dag.square(dag.var(j))))
        for i in range(n)
        for j in range(n)
    ]
    product = dag.poly_of(sum_chain(dag, terms))
    planted = eval_random_null_definitions(
        n, len(dag.nodes), n_seeds=seed, targets={"P": product}, baseline_nodes={"P": len(dag.nodes)}
    )
    require(planted["max_delta_k"] > 0, f"Planted factorable null must compress: {planted}")
    require(planted["all_strictly_negative"] is False, "The null flag must report the planted factoring")

    targets = ground_target_polys(n)
    frege_nodes = build_frege_dag(n, targets)["total_nodes"]
    real = eval_random_null_definitions(n, frege_nodes, n_seeds=5)
    require(real["all_strictly_negative"] is True, f"Real null unexpectedly compressed: {real}")

    asymmetric = eval_asymmetric_target_control(8)
    require(
        asymmetric["asymmetric_targets_break_SN"] is True and asymmetric["non_compressing_verified"] is True,
        f"Asymmetric control: {asymmetric}",
    )
    symmetric = eval_asymmetric_target_control(8, lambda i, j: 1, lambda i, j: 1)
    require(
        symmetric["asymmetric_targets_break_SN"] is False
        and symmetric["delta_k"] > 0
        and symmetric["non_compressing_verified"] is False,
        f"Symmetric targets must compress over the symmetric bank: {symmetric}",
    )
    return {
        "planted_random_null_delta_k": planted["max_delta_k"],
        "real_random_null_max_delta_k": real["max_delta_k"],
        "planted_symmetric_target_delta_k": symmetric["delta_k"],
        "asymmetric_target_delta_k": asymmetric["delta_k"],
    }


def _raw(key: str, statement: str, refs: list[str]) -> dict:
    return {"key": key, "statement": statement, "statement_refs": refs}


def test_statement_digests() -> dict:
    # `T` is stated with `D`, which uses the mutually recursive pair `I` and `I.mk`.
    decls = [
        _raw("T", "theorem", ["D"]),
        _raw("D", "def", ["I"]),
        _raw("I", "induct", ["I.mk"]),
        _raw("I.mk", "ctor", ["I"]),
        _raw("U", "theorem", []),
    ]
    before = _statement_digests(decls)
    require(before == _statement_digests(decls[::-1]), "Digests must not depend on the input order")
    for edited, affected in (("D", {"D", "T"}), ("I.mk", {"I.mk", "I", "D", "T"}), ("U", {"U"})):
        changed = copy.deepcopy(decls)
        next(d for d in changed if d["key"] == edited)["statement"] += " edited"
        after = _statement_digests(changed)
        moved = {k for k in before if before[k] != after[k]}
        require(moved == affected, f"Editing {edited} changed {moved}, expected {affected}")

    depth = 5000
    chain = [_raw(f"c{i}", "def", [f"c{i + 1}"] if i + 1 < depth else []) for i in range(depth)]
    require(len(_statement_digests(chain)) == depth, "A deep definition chain must not hit recursion limits")
    return {"definition_bodies_covered": True, "chain_depth": depth}


def _decl(name: str, cost: int, axioms: tuple[str, ...] = (), **extra: object) -> dict:
    return {
        "key": name,
        "name": name,
        "module": "M",
        "kind": "theorem",
        "is_private": False,
        "is_synthesized": False,
        "axioms": list(axioms),
        "cost_nodes": cost,
        "statement_digest": f"digest of {name}",
        "refs": [],
        **extra,
    }


def _report(*decls: dict) -> dict:
    user = [d for d in decls if not d["is_synthesized"]]
    return {
        "root_module": "M",
        "summary": {
            "axiom_union": sorted({ax for d in user for ax in d["axioms"]}),
            "total_user_theorems": sum(1 for d in user if d["kind"] == "theorem"),
        },
        "declarations": list(decls),
        "import_environment": {"external_modules": ["Init"], "local_dependency_sha256": {}},
    }


def test_gate_on_reports() -> dict:
    choice = ("Classical.choice",)
    base = _report(_decl("A", 50, choice), _decl("B", 50))
    helper = _decl("h", 5, choice, is_private=True)
    synthesized = _decl("s", 5, choice, is_synthesized=True)
    small_b = _decl("B", 20)
    cases: list[tuple[str, dict, list[str]]] = [
        ("smaller", _report(_decl("A", 50, choice), small_b), []),
        ("used helper", _report(_decl("A", 40, choice, refs=["h"]), _decl("B", 50), helper), []),
        ("one node smaller", _report(_decl("A", 50, choice), _decl("B", 49)), []),
        ("equal size", base, ["NO_STRICT_DECREASE"]),
        ("one node larger", _report(_decl("A", 50, choice), _decl("B", 51)), ["NO_STRICT_DECREASE"]),
        ("B gains choice", _report(_decl("A", 50, choice), _decl("B", 20, choice)), ["AXIOM_INFLATION"]),
        ("unused helper", _report(_decl("A", 50, choice), small_b, helper), ["AXIOM_INFLATION"]),
        ("unused synthesized", _report(_decl("A", 50, choice), small_b, synthesized), ["AXIOM_INFLATION"]),
        (
            "changed statement",
            _report(_decl("A", 50, choice), _decl("B", 20, statement_digest="other")),
            ["STATEMENT_MISMATCH"],
        ),
        ("missing B", _report(_decl("A", 50, choice)), ["MISSING_THEOREM"]),
    ]
    for name, cand, expected in cases:
        got = check_di1_axiom_inflation(base, cand)
        require(
            got["rejection_reasons"] == expected and got["admitted"] is (not expected),
            f"{name}: expected {expected}, got {got}",
        )

    for key in ("declarations", "import_environment"):
        old_report = {k: v for k, v in base.items() if k != key}
        refused = False
        try:
            check_di1_axiom_inflation(base, old_report)
        except RuntimeError:
            refused = True
        require(refused, f"A report without {key} must be refused, not admitted")
    return {
        "admitted": sum(1 for _, _, expected in cases if not expected),
        "rejected": sum(1 for _, _, expected in cases if expected),
        "incomplete_reports_refused": 2,
    }


TESTS: list[Callable[[], dict]] = [
    test_step_checker,
    test_symmetry_check,
    test_nulls_can_fail,
    test_statement_digests,
    test_gate_on_reports,
]


def main() -> int:
    results = {test.__name__: test() for test in TESTS}
    print(json.dumps({"verdict": "PASS", "tests": len(TESTS), "results": results}, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
