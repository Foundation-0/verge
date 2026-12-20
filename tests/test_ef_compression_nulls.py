#!/usr/bin/env python3
"""Suite B checks that must be able to fail.

1. Pins the engine's node counts to closed forms for N = 2..13.
2. The membership procedure finds a planted expressible target and rejects planted
   non-expressible ones with a functional that is checked here.
3. A bank of the null's shape that is S_N-invariant (all weights 1, or all 2) comes out
   with Delta-K > 0, so the random-bank null is not negative by construction.
4. The S_N check rejects polynomials invariant under (0 1) only, or under the N-cycle only.
5. Edge inputs fail with a message naming the problem.
6. Every gate in verge/ef_compression.py fails on an input made to violate it.
7. The Suite B functions of tests/test_verge_independent.py accept the real
   certificate and reject edited node counts, edited ratios and edited null outcomes.

Prints a deterministic JSON summary; exits 1 on the first failed check.
"""

from __future__ import annotations

import copy
from fractions import Fraction
import importlib.util
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from verge import ef_compression as E  # noqa: E402


class CheckFailed(RuntimeError):
    """Raised when a Suite B check does not behave as required."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise CheckFailed(msg)


def expect_error(fn, exc_type: type, fragment: str, label: str) -> str:
    try:
        fn()
    except exc_type as exc:
        require(fragment in str(exc), f"{label}: message {str(exc)!r} lacks {fragment!r}")
        return label
    except Exception as exc:
        raise CheckFailed(f"{label}: raised {type(exc).__name__}: {exc}") from exc
    raise CheckFailed(f"{label}: no error raised")


def load_verifier():
    spec = importlib.util.spec_from_file_location(
        "suite_b_independent_verifier", ROOT / "tests" / "test_verge_independent.py"
    )
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# 1. closed forms --------------------------------------------------------------------

def closed_forms(n: int) -> dict[str, int]:
    """Twice the cubic counts are integer polynomials: 2*tree = 16n^3 + 29n^2 - n - 8,
    2*shared = 4n^3 + 15n^2 + 9n - 10."""
    return {
        "tree_nodes": (16 * n**3 + 29 * n * n - n - 8) // 2,
        "shared_nodes": (4 * n**3 + 15 * n * n + 9 * n - 10) // 2,
        "bank_nodes": 4 * n + 16,
        "bank_tree_nodes": 5 * n + 24,
        "bank_definition_nodes": 4 * n + 9,
        "hand_written_bank_nodes": 4 * n + 16,
        "split_hand_written_nodes": 4 * n + 14,
    }


def check_closed_forms() -> dict:
    for n in range(2, 14):
        t = E.ground_target_polys(n)
        base = E.measure_baseline(n, t, E.build_expanded_target, check=False)
        meas = E.measure_bank(n, t, E.build_expanded_target, E.real_bank(n), base)
        got = {
            "tree_nodes": base["tree_nodes"],
            "shared_nodes": base["shared_nodes"],
            "bank_nodes": meas["with_bank_shared_nodes"],
            "bank_tree_nodes": meas["with_bank_tree_nodes"],
            "bank_definition_nodes": meas["definition_nodes"],
            "hand_written_bank_nodes": E.hand_written_bank_nodes(n, E.real_bank(n), t),
            "split_hand_written_nodes": E.hand_written_bank_nodes(n, E.split_bank(n), t),
        }
        require(got == closed_forms(n), f"N={n}: engine {got} != closed forms {closed_forms(n)}")
    # Thresholds of the closed forms, stated in N without truncated subtraction:
    # bank < shared  <=>  2(4n+16) + 10 < 4n^3 + 15n^2 + 9n
    # bank < tree    <=>  2(4n+16) + n + 8 < 16n^3 + 29n^2
    def below_shared(n: int) -> bool:
        return 2 * (4 * n + 16) + 10 < 4 * n**3 + 15 * n * n + 9 * n

    def below_tree(n: int) -> bool:
        return 2 * (4 * n + 16) + n + 8 < 16 * n**3 + 29 * n * n

    n0 = min(n for n in range(0, 50) if all(below_shared(m) for m in range(n, 50)))
    n1 = min(n for n in range(0, 50) if all(below_tree(m) for m in range(n, 50)))
    return {
        "pinned_ns": [2, 13],
        "closed_forms_bank_below_shared_from_n_checked_below_50": n0,
        "closed_forms_bank_below_tree_from_n_checked_below_50": n1,
    }


# 2. membership ----------------------------------------------------------------------

def check_functional(res: dict, defs: list, target: dict, n: int) -> None:
    lam = res["functional"]
    pts = E.evaluation_points(n, len(lam))
    for e in res["candidates"]:
        s = Fraction(0)
        for li, pt in zip(lam, pts):
            v = li
            for d, ej in zip(defs, e):
                v *= E.p_eval(d, pt) ** ej
            s += v
        require(s == 0, f"functional does not vanish on {e}")
    require(sum((li * E.p_eval(target, pt) for li, pt in zip(lam, pts)), Fraction(0)) != 0,
            "functional vanishes on the target")


def check_membership() -> dict:
    n = 5
    dag = E.ProofDAG(n)
    intro = E.build_bank(dag, E.real_bank(n))
    defs = [dag.value(i) for i in intro]
    p1, p2, e2, d2 = defs
    planted = E.p_add(E.p_sub(E.p_scale(Fraction(3), E.p_mul(p1, p2)), E.p_scale(Fraction(5), e2)),
                      E.p_scale(Fraction(7, 2), E.p_mul(d2, d2)))
    res = E.decide_membership(planted, defs, n)
    require(res["member"], "planted expressible target not found")
    total = E.p_zero()
    for e, c in zip(res["candidates"], res["coefficients"]):
        term = E.p_const(c)
        for d, ej in zip(defs, e):
            for _ in range(ej):
                term = E.p_mul(term, d)
        total = E.p_add(total, term)
    require(total == planted, "returned coefficients do not expand to the planted target")
    x = [E.p_var(i) for i in range(n)]
    p3 = E.p_zero()
    for v in x:
        p3 = E.p_add(p3, E.p_mul(v, E.p_mul(v, v)))
    rejected = []
    for label, target in (("x0^2", E.p_mul(x[0], x[0])), ("p3", p3), ("x0*x1", E.p_mul(x[0], x[1]))):
        r = E.decide_membership(target, defs, n)
        require(not r["member"], f"{label} wrongly reported as a polynomial in the bank")
        check_functional(r, defs, target, n)
        rejected.append(label)
    one_term = E.decide_membership(d2, defs, n)
    basis_only = E.decide_membership(d2, defs, n, max_support=0)
    require(sum(1 for c in one_term["coefficients"] if c != 0) == 1, "Delta_2 not found as one term")
    require(sum(1 for c in basis_only["coefficients"] if c != 0) > 1,
            "without the support search Delta_2 should need more than one term")
    return {"planted_member_terms": sum(1 for c in res["coefficients"] if c != 0),
            "planted_non_members_rejected": rejected}


# 3. the null can come out positive ------------------------------------------------------

def check_null_can_be_positive() -> dict:
    n = E.CONTROL_N
    t = E.ground_target_polys(n)
    base = E.measure_baseline(n, t, E.build_expanded_target, check=False)
    out = {}
    for w in (1, 2):
        bank = E.power_sum_shape_bank(n, [w] * n, E.RANDOM_BANK_NAMES)
        meas = E.measure_bank(n, t, E.build_expanded_target, bank, base)
        require(all(meas["definitions_sn_invariant"]), f"weights all {w}: bank should be invariant")
        require(all(ev["member"] for ev in meas["targets"].values()), f"weights all {w}: targets not found")
        require(meas["delta_k_shared"] > 0, f"weights all {w}: Delta-K {meas['delta_k_shared']} not > 0")
        out[f"weights_all_{w}_delta_k_shared"] = meas["delta_k_shared"]
    return out


# 4. S_N invariance -----------------------------------------------------------------------

def check_sn() -> dict:
    x = [E.p_var(i) for i in range(3)]
    swap_only = E.p_add(E.p_add(x[0], x[1]), E.p_scale(Fraction(5), x[2]))
    cyclic_only = E.p_zero()
    for i in range(3):
        cyclic_only = E.p_add(cyclic_only, E.p_mul(E.p_mul(x[i], x[i]), x[(i + 1) % 3]))
    p1 = E.p_add(E.p_add(x[0], x[1]), x[2])
    require(not E.is_sn_invariant(swap_only, 3), "x0 + x1 + 5 x2 accepted as S_3-invariant")
    require(not E.is_sn_invariant(cyclic_only, 3), "cyclic sum x_i^2 x_(i+1) accepted as S_3-invariant")
    require(E.is_sn_invariant(p1, 3), "p1 rejected")
    require(E.is_sn_invariant(E.p_mul(E.p_var(0), E.p_var(0)), 1), "N=1: every polynomial is invariant")
    require(not E.is_sn_invariant(E.p_var(0), 2), "N=2: x0 accepted")
    return {"rejected": ["x0+x1+5*x2", "x0^2*x1+x1^2*x2+x2^2*x0", "x0 at N=2"]}


# 5. edge inputs --------------------------------------------------------------------------

def check_edges() -> list:
    RE = RuntimeError
    dag = E.ProofDAG(3)
    a = dag.var(0)
    done = [
        expect_error(lambda: E.ground_target_polys(1), RE, "N must be an integer >= 2", "ground N=1"),
        expect_error(lambda: E.ground_target_polys(0), RE, "N must be an integer >= 2", "ground N=0"),
        expect_error(lambda: E.ground_target_polys(True), RE, "N must be an integer", "ground N=True"),
        expect_error(lambda: E.scaling_row(1), RE, "N must be an integer >= 2", "scaling N=1"),
        expect_error(lambda: E.eval_random_bank_null(1), RE, "N must be an integer >= 2", "null N=1"),
        expect_error(lambda: E.eval_random_bank_null(8, 0), RE, "n_seeds must be an integer >= 1", "seeds=0"),
        expect_error(lambda: E.eval_random_bank_null(8, -3), RE, "n_seeds must be an integer >= 1", "seeds<0"),
        expect_error(lambda: E.eval_asymmetric_target_control(2), RE, "N must be an integer >= 3", "asym N=2"),
        expect_error(lambda: E.eval_split_bank_control(1), RE, "N must be an integer >= 2", "split N=1"),
        expect_error(lambda: E.random_bank_weights(0, 3), RE, "seed must be >= 1", "seed=0"),
        expect_error(lambda: E.ProofDAG(0), RE, "N must be an integer >= 1", "dag N=0"),
        expect_error(lambda: dag.add(-1, a), RE, "invalid node id -1", "negative id"),
        expect_error(lambda: dag.mul(a, 99), RE, "invalid node id 99", "id past end"),
        expect_error(lambda: dag.square(True), RE, "invalid node id True", "bool id"),
        expect_error(lambda: dag.scale(Fraction(0), a), RE, "SCALE by 0", "scale 0"),
        expect_error(lambda: dag.var(3), RE, "out of bounds", "var 3 of 3"),
        expect_error(lambda: dag.def_ref("nope"), RE, "Unknown definition", "unknown def"),
        expect_error(lambda: E.decide_membership({}, [E.p_var(0)], 3), RE, "non-zero", "zero target"),
    ]
    b = dag.var(1)
    s = dag.add(a, b)
    dag.verify_poly_eq(s, {((1, 1),): Fraction(1), ((0, 1),): Fraction(1)}, "reordered keys")
    dag.verify_poly_eq(s, {((0, 1), (1, 0)): Fraction(1), ((1, 1),): Fraction(1)}, "zero exponent")
    done.append("non-canonical monomial keys accepted")
    return done


# 6. engine gates -----------------------------------------------------------------------

def check_engine_gates() -> list:
    RE = RuntimeError
    done = []
    t = E.ground_target_polys(3)
    bad = dict(t)
    bad["T6"] = E.p_scale(Fraction(3, 2), t["T6"])
    done.append(expect_error(lambda: E.measure_baseline(3, bad, E.build_expanded_target), RE,
                             "Ring identity verification failed for expanded_T6_N3", "baseline identity"))
    base = E.measure_baseline(3, t, E.build_expanded_target)
    real = E.decide_membership

    def doubled(target, defs, n, max_support=2, cache=None):
        r = real(target, defs, n, max_support, cache)
        if r["member"]:
            r = dict(r)
            r["coefficients"] = [2 * c for c in r["coefficients"]]
        return r

    E.decide_membership = doubled
    try:
        done.append(expect_error(lambda: E.measure_bank(3, t, E.build_expanded_target, E.real_bank(3), base),
                                 RE, "Ring identity verification failed for bank_T1_N3",
                                 "bank identity (wrong coefficients)"))
    finally:
        E.decide_membership = real
    done.append(expect_error(lambda: E.hand_written_bank_nodes(3, E.real_bank(3), bad), RE,
                             "Ring identity verification failed for hand_T6_N3", "hand-written identity"))
    done.append(expect_error(lambda: E.scaling_row(3, bank=E.split_bank(3)), RE,
                             "is not S_N-invariant", "scaling: non-invariant bank"))
    def never_member(target, defs, n, max_support=2, cache=None):
        r = real(target, defs, n, max_support, cache)
        return {"member": False, "candidates": r["candidates"], "functional": [Fraction(1)]}

    E.decide_membership = never_member
    try:
        done.append(expect_error(lambda: E.scaling_row(3), RE, "is not a polynomial in the power-sum bank",
                                 "scaling: non-member"))
    finally:
        E.decide_membership = real
    rows = [E.scaling_row(n) for n in (3, 4, 10)]
    E.check_scaling_gates(rows)
    no_search = [E.scaling_row(3, max_support=0)]
    done.append(expect_error(lambda: E.check_scaling_gates(no_search), RE,
                             "membership procedure larger than the hand-written derivation", "gate: hand-written"))

    def edited(i: int, key: str, value) -> list:
        r = copy.deepcopy(rows)
        r[i][key] = value
        return r

    done.append(expect_error(lambda: E.check_scaling_gates(edited(0, "delta_k_shared", 0)), RE,
                             "Delta-K not positive", "gate: Delta-K > 0"))
    done.append(expect_error(lambda: E.check_scaling_gates(edited(1, "delta_k_tree", rows[0]["delta_k_tree"])),
                             RE, "delta_k_tree not strictly increasing", "gate: increasing Delta-K"))
    done.append(expect_error(lambda: E.check_scaling_gates(edited(1, "ratio_shared_over_bank", "1")), RE,
                             "ratio_shared_over_bank not strictly increasing", "gate: increasing ratio"))
    done.append(expect_error(lambda: E.check_scaling_gates(edited(2, "ratio_shared_over_bank", "19/2")), RE,
                             "N=10: shared baseline / bank < 10", "gate: 10x at N=10"))
    return done


# 7. the independent verifier rejects edited certificates -------------------------------------

def fix_ratios(row: dict) -> None:
    row["delta_k_tree"] = row["tree_nodes"] - row["bank_nodes"]
    row["delta_k_shared"] = row["shared_nodes"] - row["bank_nodes"]
    row["ratio_tree_over_bank"] = E.frac_str(Fraction(row["tree_nodes"], row["bank_nodes"]))
    row["ratio_shared_over_bank"] = E.frac_str(Fraction(row["shared_nodes"], row["bank_nodes"]))


def check_verifier(V, sb: dict) -> dict:
    VE = V.VerificationError
    summary = V.verify_suite_b(copy.deepcopy(sb))
    rejected = []

    def reject(label: str, fn, fragment: str = "") -> None:
        rejected.append(expect_error(fn, VE, fragment, label))

    row3 = sb["scaling"][0]

    def row_mut(label: str, mutate, fragment: str = "") -> None:
        r = copy.deepcopy(row3)
        mutate(r)
        reject(label, lambda: V.verify_suite_b_row(r, 3), fragment)

    def times_1000(r):
        r["tree_nodes"] *= 1000
        fix_ratios(r)

    def arbitrary(r):
        r["tree_nodes"], r["shared_nodes"], r["bank_nodes"] = 1000, 500, 20
        fix_ratios(r)

    def bank_one(r):
        r["bank_nodes"] = 1
        fix_ratios(r)

    row_mut("row: tree count x1000, ratios recomputed", times_1000, "delta_k_tree")
    row_mut("row: arbitrary counts, ratios recomputed", arbitrary, "scaling row N=3")
    row_mut("row: bank count 1", bank_one, "bank_nodes")
    row_mut("row: shared op count", lambda r: r["shared_op_counts"].__setitem__("ADD", 1), "shared_op_counts")
    row_mut("row: stored terms", lambda r: r.__setitem__("shared_stored_terms", 7), "shared_stored_terms")
    row_mut("row: max coefficient bits", lambda r: r.__setitem__("bank_max_coefficient_bits", 99),
            "bank_max_coefficient_bits")
    row_mut("row: oracle term ops", lambda r: r.__setitem__("bank_oracle_term_ops", 1), "bank_oracle_term_ops")
    row_mut("row: S_N flag", lambda r: r["bank_definitions_sn_invariant"].__setitem__(0, False),
            "bank_definitions_sn_invariant")
    row_mut("row: distinct targets", lambda r: r.__setitem__("distinct_target_polynomials", 6),
            "distinct_target_polynomials")
    row_mut("row: coefficient edited", lambda r: r["targets"]["T5"]["coefficients"][0].__setitem__(1, "13"),
            "do not expand")
    row_mut("row: member flipped", lambda r: r["targets"].__setitem__("T1", {"member": False, "functional": [1]}),
            "")
    row_mut("row: extra key", lambda r: r.__setitem__("note", 1), "keys")

    full = copy.deepcopy(sb)
    for r in full["scaling"]:
        times_1000(r)
    reject("certificate: every tree count x1000", lambda: V.verify_suite_b(full), "scaling row N=3")

    rows = [V.verify_suite_b_row(copy.deepcopy(r), r["N"]) for r in sb["scaling"][:2]]
    gated = copy.deepcopy(rows)
    gated[1]["delta_k_shared"] = gated[0]["delta_k_shared"]
    reject("gates: Delta-K not increasing", lambda: V.verify_suite_b_gates(gated), "not strictly increasing")

    cross = copy.deepcopy(sb["crossover"])
    cross["smallest_n_delta_k_shared_positive"] = 4
    reject("crossover edited", lambda: V.verify_suite_b_crossover(cross), "smallest_n_delta_k_shared_positive")

    def null_mut(label: str, mutate, fragment: str = "") -> None:
        sec = copy.deepcopy(sb["random_bank_null"])
        mutate(sec)
        reject(label, lambda: V.verify_suite_b_random_null(sec), fragment)

    def trial0(key, value):
        return lambda s: s["trials"][0].__setitem__(key, value)

    def first_functional(s):
        return s["trials"][0]["targets"]["T1"]["functional"]

    null_mut("null: trial Delta-K +10^6", trial0("delta_k_shared", 10**6), "delta_k_shared")
    null_mut("null: trial weights", trial0("weights", [1] * 8), "weights")
    null_mut("null: functional entry", lambda s: first_functional(s).__setitem__(0, first_functional(s)[0] + 1))
    null_mut("null: non-member claimed member",
             lambda s: s["trials"][0]["targets"].__setitem__(
                 "T5", {"member": True, "coefficients": [[[0, 1, 0, 0], "32"]]}), "do not expand")
    null_mut("null: distribution", lambda s: s["delta_k_shared_counts"].__setitem__("positive", 1),
             "delta_k_shared_counts")
    null_mut("null: trial dropped", lambda s: s["trials"].pop(), "")
    null_mut("null: evaluation point", lambda s: s["evaluation_points"][0].__setitem__(0, 30), "")

    def asym_mut(label: str, mutate, fragment: str = "") -> None:
        sec = copy.deepcopy(sb["asymmetric_target_control"])
        mutate(sec)
        reject(label, lambda: V.verify_suite_b_asymmetric(sec), fragment)

    asym_mut("asym: Delta-K", lambda s: s.__setitem__("delta_k_tree", 1), "delta_k_tree")
    asym_mut("asym: S_N flag", lambda s: s["targets_sn_invariant"].__setitem__(0, True), "targets_sn_invariant")
    asym_mut("asym: functional", lambda s: s["targets"]["A2"]["functional"].__setitem__(0, 0), "")

    def split_mut(label: str, mutate, fragment: str = "") -> None:
        sec = copy.deepcopy(sb["split_bank_control"])
        mutate(sec)
        reject(label, lambda: V.verify_suite_b_split(sec), fragment)

    split_mut("split: hand-written count", lambda s: s.__setitem__("hand_written_shared_nodes", 60),
              "hand_written_shared_nodes")
    split_mut("split: comparison flag", lambda s: s.__setitem__("split_bank_not_larger", False),
              "split_bank_not_larger")
    split_mut("split: statement", lambda s: s.__setitem__("statement", "no comparison"), "statement")
    return {"accepted_real_certificate_n10": summary["n10"], "rejected": rejected}


def main() -> int:
    out = {
        "closed_forms": check_closed_forms(),
        "membership": check_membership(),
        "null_positive_controls": check_null_can_be_positive(),
        "sn_invariance": check_sn(),
        "edge_inputs_rejected": check_edges(),
        "engine_gates_fail_on_violating_input": check_engine_gates(),
    }
    sb = json.loads(json.dumps(E.build_suite_b(), sort_keys=True))
    out["verifier"] = check_verifier(load_verifier(), sb)
    out["verdict"] = "PASS"
    print(json.dumps(out, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailed as exc:
        print(f"SUITE_B_CHECK_FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
