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
    OPCODE_BITS,
    ProofDAG,
    build_ef_quotient_dag,
    build_frege_dag,
    build_frege_proofs,
    eval_asymmetric_target_control,
    eval_random_null_definitions,
    ground_target_polys,
    is_sn_invariant,
    literal_bits,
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
    product = sum_chain(dag, terms)
    planted = eval_random_null_definitions(
        n, len(dag.nodes), n_seeds=seed, proofs=(dag, {"P": product})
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


# N: (Frege nodes, Frege steps without interning, EF nodes, EF steps without interning)
_NODE_COUNTS = {
    3: (148, 413, 28, 36),
    4: (293, 866, 32, 40),
    5: (505, 1556, 36, 44),
    6: (796, 2531, 40, 48),
    8: (1663, 5528, 48, 56),
    10: (2990, 10241, 56, 64),
    12: (4873, 17054, 64, 72),
}


def test_interned_proof_dags() -> dict:
    """No step is stored twice, and interning changes the node count but no proved polynomial."""
    for n, (frege_nodes, frege_steps, ef_nodes, ef_steps) in _NODE_COUNTS.items():
        targets = ground_target_polys(n)
        shared, shared_roots = build_frege_proofs(n, targets)
        raw, raw_roots = build_frege_proofs(n, targets, intern=False)
        keys = [(op, args) for op, args, _ in shared.nodes]
        require(len(set(keys)) == len(keys), f"Duplicate node key at N={n}")
        require(
            len({(op, args) for op, args, _ in raw.nodes}) < len(raw.nodes),
            f"The raw proofs at N={n} repeat no key, so the check above cannot fail",
        )
        for label, target in targets.items():
            require(
                shared.poly_of(shared_roots[label]) == raw.poly_of(raw_roots[label]) == target,
                f"Interning changed {label} at N={n}",
            )
        ef = build_ef_quotient_dag(n, targets)
        ef_raw = build_ef_quotient_dag(n, targets, intern=False)
        got = (len(shared.nodes), len(raw.nodes), ef["total_nodes"], ef_raw["total_nodes"])
        require(got == (frege_nodes, frege_steps, ef_nodes, ef_steps), f"N={n}: node counts {got}")
        require(shared.emitted_steps == frege_steps, f"N={n}: {shared.emitted_steps} emitted steps")
        require(ef["emitted_steps"] == ef_steps, f"N={n}: {ef['emitted_steps']} emitted EF steps")
    return {"grid": sorted(_NODE_COUNTS), "duplicate_keys": 0}


def test_interning_keys() -> dict:
    """Only steps with the same operation and the same arguments are merged."""
    dag = ProofDAG(2)
    x, y = dag.var(0), dag.var(1)
    xy = dag.mul(x, y)
    require(dag.mul(x, y) == xy, "A repeated step must return the existing node")
    require(dag.mul(y, x) != xy, "Commuted factors are a different step")
    require(dag.scale(Fraction(2, 4), x) == dag.scale(Fraction(1, 2), x), "Equal literals must merge")
    require(dag.scale(Fraction(1, 3), x) != dag.scale(Fraction(1, 2), x), "Unequal literals merged")
    require(dag.mul(x, x) != dag.square(x), "Different operations with equal values must stay apart")

    dag.nodes[xy] = ("MUL", (x, y), dag.poly_of(x))
    refused = False
    try:
        dag.mul(x, y)
    except RuntimeError:
        refused = True
    require(refused, "A key whose stored polynomial changed must be refused")
    return {"forged_value_refused": True}


def test_bit_costs() -> dict:
    expected_literals = {"0": 3, "1": 5, "-1": 5, "2": 5, "3": 7, "1/2": 7, "-7/12": 15}
    for text, bits in expected_literals.items():
        got = literal_bits(Fraction(text))
        require(got == bits, f"Literal {text} costs {got} bits, expected {bits}")

    # x0, x1, x0 + x1, 3*(x0 + x1): four nodes, so 2-bit pointers and 1-bit variable indices.
    dag = ProofDAG(2)
    dag.scale(Fraction(3), dag.add(dag.var(0), dag.var(1)))
    costs = dag.bit_costs()
    require(costs["opcode_bits"] == 4 * OPCODE_BITS, f"Opcodes: {costs}")
    require(costs["pointer_bits"] == (2 + 1) * 2, f"Pointers: {costs}")
    require(costs["literal_bits"] == 1 + 1 + literal_bits(Fraction(3)), f"Literals: {costs}")
    require(costs["coeff_bits"] == 14, f"Coefficient widths: {costs}")
    require(
        costs["proof_bits"] == costs["opcode_bits"] + costs["pointer_bits"] + costs["literal_bits"]
        and costs["total_bits"] == costs["proof_bits"] + costs["coeff_bits"],
        f"The parts must add up: {costs}",
    )

    # A reference costs one opcode and one pointer, however large the definition is.
    reference_costs = set()
    for n_terms in (2, 5):
        dag = ProofDAG(5)
        total = sum_chain(dag, [dag.var(i % n_terms) for i in range(5)])
        dag.def_intro("d", dag.scale(Fraction(10**6 + n_terms), total))
        while len(dag.nodes) < 14:
            dag.const(Fraction(len(dag.nodes)))
        before = dag.bit_costs()
        dag.def_ref("d")
        after = dag.bit_costs()
        reference_costs.add(tuple(after[k] - before[k] for k in sorted(after)))
        added = {k: after[k] - before[k] for k in after}
        require(
            added["opcode_bits"] == OPCODE_BITS
            and added["pointer_bits"] == 4
            and added["literal_bits"] == added["coeff_bits"] == 0,
            f"DEF_REF to a {n_terms}-variable definition added {added}",
        )
    require(len(reference_costs) == 1, f"DEF_REF cost depends on the definition: {reference_costs}")
    return {"opcode_bits": OPCODE_BITS, "def_ref_cost_is_fixed": True}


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
    test_interned_proof_dags,
    test_interning_keys,
    test_bit_costs,
    test_statement_digests,
    test_gate_on_reports,
]


def main() -> int:
    results = {test.__name__: test() for test in TESTS}
    print(json.dumps({"verdict": "PASS", "tests": len(TESTS), "results": results}, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
