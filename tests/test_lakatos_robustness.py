#!/usr/bin/env python3
"""Regression and negative-control tests for Suite A (verge/lakatos.py) and its verifier.

Every section checks one group of findings from issue #4. Sections run independently;
the script prints a JSON summary of what each section checked and exits 1 if any section
failed. Output is deterministic (seeded generators, no clock).
"""

from __future__ import annotations

import copy
from fractions import Fraction as F
from functools import reduce
import importlib.util
import json
from math import gcd
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

import verge.lakatos as L  # noqa: E402


class CheckFailure(RuntimeError):
    """Raised when a check in this file fails (never stripped under python -O)."""


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise CheckFailure(msg)


def raises(fn, *args, exc: type[BaseException] = RuntimeError, **kwargs) -> str:  # type: ignore[no-untyped-def]
    try:
        fn(*args, **kwargs)
    except exc as e:
        return type(e).__name__
    raise CheckFailure(f"{getattr(fn, '__name__', fn)} accepted input it must reject")


def M(rows: list[list[object]]) -> list[list[F]]:
    return [[F(x) for x in r] for r in rows]  # type: ignore[arg-type]


def is_psd_minors(mat: list[list[F]]) -> bool:
    """Independent PSD test: all principal minors >= 0."""
    n = len(mat)
    for mask in range(1, 1 << n):
        idx = [i for i in range(n) if mask >> i & 1]
        if L.exact_det([[mat[i][j] for j in idx] for i in idx]) < 0:
            return False
    return True


def families() -> dict[str, tuple[list[list[F]], list[list[F]], F]]:
    return {name: (A, C, star) for name, A, C, star, _ in L._suite_a_families()}


# The root finder of commit 4d22f22, kept verbatim as the reference for agreement tests.
def _int_divisors_4d22f22(n: int) -> list[int]:
    n = abs(n)
    if n == 0:
        return [1]
    small: list[int] = []
    large: list[int] = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            small.append(d)
            if d != n // d:
                large.append(n // d)
        d += 1
    return small + large[::-1]


def _exact_rational_roots_4d22f22(poly: list[F]) -> list[F]:
    while len(poly) > 1 and poly[-1] == 0:
        poly = poly[:-1]
    if len(poly) <= 1:
        return []
    den = 1
    for c in poly:
        den = den * c.denominator // gcd(den, c.denominator)
    ints = [int(c * den) for c in poly]
    g = reduce(gcd, (abs(z) for z in ints if z != 0), 0)
    if g > 1:
        ints = [z // g for z in ints]
    roots: set[F] = set()
    while len(ints) > 1 and ints[0] == 0:
        roots.add(F(0))
        ints = ints[1:]
    if len(ints) <= 1:
        return sorted(roots)
    c0, cd = ints[0], ints[-1]
    if abs(c0) > 10**9 or abs(cd) > 10**9:
        return sorted(roots)
    f_ints = [F(z) for z in ints]
    for p in _int_divisors_4d22f22(c0):
        for q in _int_divisors_4d22f22(cd):
            if gcd(p, q) == 1:
                for sgn in (1, -1):
                    cand = F(sgn * p, q)
                    if L.poly_eval_1d(f_ints, cand) == 0:
                        roots.add(cand)
    return sorted(roots)


def _poly_from_roots(roots: list[F], extra: list[F], scale: F) -> list[F]:
    poly = [scale]
    for r in roots:
        poly = L.poly_mul(poly, [-r, F(1)])
    return L.poly_mul(poly, extra)


# ---------------------------------------------------------------- sections


def section_input_validation() -> dict:
    """F-lakatos-11, F-lakatos-15, F-lakatos-3, verifier additional finding 1."""
    A, C, _ = families()["Q_Schur"]
    out = {}
    out["nonsym_psd_check"] = raises(L.exact_psd_or_refute_all, M([[1, 2], [0, 1]]))
    out["nonsym_psd_check_2"] = raises(L.exact_psd_or_refute_all, M([[1, 0], [5, 1]]))
    out["nonsquare_psd_check"] = raises(L.exact_psd_or_refute_all, [[F(1), F(0), F(0)], [F(0), F(1), F(0)]])
    out["float_entry"] = raises(L.exact_psd_or_refute_all, [[float(3)]])
    out["loop_nonsym_C"] = raises(L.run_lakatos_loop, M([[1, 0], [0, 1]]), M([[-1, 0], [-5, -1]]), F(0), "multimode_rref")
    out["loop_size_mismatch"] = raises(L.run_lakatos_loop, A, M([[1, 0], [0, 1]]), F(0), "multimode_rref")
    out["dyadic_nonsym_C"] = raises(
        L.run_dyadic_bisection_baseline, M([[1, 0], [0, 1]]), M([[-1, 0], [-5, -1]]), F(0), F(10), F(7, 2)
    )
    out["reconstruction_nonsym_C"] = raises(
        L.run_bisection_reconstruction_baseline, M([[1, 0], [0, 1]]), M([[-1, 0], [-5, -1]]), F(0), F(10)
    )
    # Unknown strategy is an error even when the start is already PSD (old code returned it as converged).
    out["unknown_strategy_psd_start"] = raises(L.run_lakatos_loop, A, C, F(100), "no_such_strategy")
    out["unknown_strategy_refuted_start"] = raises(L.run_lakatos_loop, A, C, F(0), "no_such_strategy")
    # Indefinite A: the PSD set of the issue's pencil is [-3/2, -1]; old code returned -1.
    A_ind, C_ind = M([[-2, 2], [2, 2]]), M([[-1, 3], [3, 3]])
    check(is_psd_minors(L.pencil_mat(A_ind, C_ind, F(-3, 2))), "example: -3/2 should be PSD")
    check(not is_psd_minors(L.pencil_mat(A_ind, C_ind, F(-2))), "example: -2 should be refuted")
    for s in L.STRATEGIES:
        out[f"indefinite_A_{s}"] = raises(L.run_lakatos_loop, A_ind, C_ind, F(-9, 2), s)
    A4 = M([[0, 3, 33, -6], [3, 1, 1, 1], [33, 1, -5, 33], [-6, 1, 33, -10]])
    C4 = [[F(x) for x in r] for r in (
        [30, 4, -14, 28], [4, F(4, 3), F(-2, 3), F(10, 3)], [-14, F(-2, 3), F(26, 3), -14], [28, F(10, 3), -14, F(80, 3)]
    )]
    out["indefinite_A_ascending_order_case"] = raises(L.run_lakatos_loop, A4, C4, F(-3), "multimode_rref")
    out["dyadic_indefinite_A"] = raises(L.run_dyadic_bisection_baseline, A_ind, C_ind, F(-2), F(-1), F(-3, 2))
    return out


def section_result_semantics() -> dict:
    """F-lakatos-9 and decision 2: no alpha_star unless sharpness is certified."""
    out = {}
    fam = families()
    A, C, star = fam["Q_Schur"]
    for a0 in (F(100), F(9, 2)):
        r = L.run_lakatos_loop(A, C, a0, "multimode_rref")
        check(r["status"] == "PSD_AT_START" and "alpha_star" not in r and r["converged"] is False, "PSD start")
        check(F(r["upper_bound"]) == a0, "upper bound must be the start")
        check(L.verify_sos_exact(L.pencil_mat(A, C, a0), [(F(t["weight"]), [F(x) for x in t["linear_form"]]) for t in r["upper_bound_sos"]]), "upper-bound SOS")
    for name in ("Q_WCS", "Q_MM"):
        A, C, star = fam[name]
        r = L.run_lakatos_loop(A, C, star + 1, "multimode_rref")
        check(r["status"] == "PSD_AT_START" and "alpha_star" not in r, f"{name}: PSD start")
    converged = 0
    for name, (A, C, star) in fam.items():
        for s in L.STRATEGIES:
            r = L.run_lakatos_loop(A, C, F(0), s)
            if r["status"] != "CONVERGED":
                continue
            v = [F(x) for x in r["sharpness_vector"]]
            check(L.quad_eval(A, v) > 0, "sharpness vector A-norm")
            check(L.quad_eval(L.pencil_mat(A, C, F(r["alpha_star"])), v) == 0, "sharpness vector null")
            check(F(r["alpha_star"]) == star, "converged value")
            converged += 1
    out["converged_runs_with_sharpness_vector"] = converged
    return out


def section_rational_roots() -> dict:
    """F-lakatos-4 and decision 3."""
    out = {}
    rng = random.Random(20261219)
    irreducible = [[F(-2), F(0), F(1)], [F(1), F(0), F(1)], [F(1), F(1), F(1)], [F(-5), F(0), F(3)], [F(1)]]
    agree = 0
    while agree < 2000:
        k = rng.randint(0, 4)
        roots = []
        for _ in range(k):
            p, q = rng.randint(-12, 12), rng.randint(1, 12)
            roots.append(F(p, q))
        if rng.randrange(5) == 0 and roots:
            roots.append(roots[0])  # repeated root
        extra = irreducible[rng.randrange(len(irreducible))]
        scale = F(rng.choice([-7, -1, 1, 3, 11]), rng.choice([1, 2, 9]))
        poly = _poly_from_roots(roots, extra, scale)
        if len(poly) < 2:
            continue
        expected = sorted(set(roots))
        old = _exact_rational_roots_4d22f22(poly)
        new = L.exact_rational_roots(poly)
        check(old == expected, "reference function disagrees with the planted roots")
        check(new == expected, "new root finder disagrees with the planted roots")
        agree += 1
    out["agreement_with_4d22f22_below_cap"] = agree
    big = [F(10**30 + 7, 10**31 + 3), F(-(10**33) - 1, 7), F(3, 10**40 + 9)]
    poly = _poly_from_roots(big + [F(0), big[0]], [F(-2), F(0), F(1)], F(5, 3))
    check(L.exact_rational_roots(poly) == sorted({F(0)} | set(big)), "roots above 10^30")
    check(_exact_rational_roots_4d22f22(poly) == [F(0)], "reference: old function loses roots above its cap")
    out["roots_above_1e30"] = len(big)
    check(L.exact_rational_roots([F(-(10**9 + 7)), F(1)]) == [F(10**9 + 7)], "x - (10^9+7)")
    check(L.exact_rational_roots([F(7)]) == [], "constant")
    check(L.exact_rational_roots([F(0), F(0), F(1)]) == [F(0)], "double zero root")
    out["zero_polynomial"] = raises(L.exact_rational_roots, [F(0), F(0)], exc=L.ZeroPolynomialError)
    check(L.largest_real_root([F(-1), F(-1), F(1)])[0] == "IRRATIONAL", "golden ratio is irrational")
    check(L.largest_real_root([F(1), F(0), F(1)])[0] == "NONE", "x^2 + 1 has no real root")
    check(L.largest_real_root(_poly_from_roots([F(1, 3), F(5, 2)], [F(1)], F(1)))[1] == F(5, 2), "largest of 1/3, 5/2")
    # Units and shifts that crossed the old 10^9 cutoff (issue #4 item 7).
    A, C, star = families()["Q_MM"]
    for s_ in (208, 1000):
        As = [[x / s_ for x in r] for r in A]
        r = L.run_lakatos_loop(As, C, F(0), "multimode_rref")
        check(r["status"] == "CONVERGED" and F(r["alpha_star"]) == star * s_ and r["tightening_steps"] == 1, f"Q_MM A/{s_}")
    for name, t in (("Q_MM", 68), ("Q_WCS", 47)):
        A, C, star = families()[name]
        Ct = [[C[i][j] - t * A[i][j] for j in range(len(A))] for i in range(len(A))]
        r = L.run_lakatos_loop(A, Ct, F(t), "multimode_rref")
        check(r["status"] == "CONVERGED" and F(r["alpha_star"]) == star + t and r["tightening_steps"] == 1, f"{name} shift {t}")
    out["scale_and_shift_cases_converged_in_1_step"] = 4
    return out


def section_stop_reasons() -> dict:
    """F-lakatos-5, F-lakatos-8, verifier additional findings 2, 5, 6, 7."""
    out = {}
    # Irrational threshold: golden ratio. Bracket checked with x^2 - x - 1 (root (1+sqrt 5)/2).
    A, C = M([[1, 0], [0, 1]]), M([[0, -1], [-1, -1]])
    for s in L.STRATEGIES:
        r = L.run_lakatos_loop(A, C, F(-1), s)
        check(r["status"] == "THRESHOLD_NOT_RATIONAL" and "alpha_star" not in r, f"golden {s}")
        lo, hi = F(r["bracket_lo"]), F(r["bracket_hi"])
        check(lo > 0 and lo * lo - lo - 1 < 0 < hi * hi - hi - 1, "bracket must contain the golden ratio")
        check(hi - lo <= F(1, 2**32), "bracket width")
        w = [F(x) for x in r["bracket_lo_witness"]]
        check(L.quad_eval(L.pencil_mat(A, C, lo), w) < 0, "bracket_lo witness")
        sos = [(F(t["weight"]), [F(x) for x in t["linear_form"]]) for t in r["bracket_hi_sos"]]
        check(L.verify_sos_exact(L.pencil_mat(A, C, hi), sos), "bracket_hi SOS")
    out["golden_ratio_bracket_width_le_2^-32"] = True
    # Bit cap: Q_MM naive from 0 aborts on a 2001-bit candidate; max_alpha_bits counts evaluated alphas.
    A, C, _ = families()["Q_MM"]
    r = L.run_lakatos_loop(A, C, F(0), "naive_first_only")
    bits = [e["alpha_bits"] for e in r["trace"]]
    check(r["status"] == "BIT_CAP_REACHED" and bits == [1, 13, 7, 38, 131, 505], "Q_MM naive trace bits")
    check(r["max_alpha_bits"] == 505 and r["candidate_alpha_bits"] == 2001, "evaluated vs candidate bits")
    check(F(r["best_refuted_alpha"]) == F(r["trace"][-1]["alpha"]), "best refuted alpha")
    r200 = L.run_lakatos_loop(A, C, F(0), "naive_first_only", bit_cap=200)
    check(r200["status"] == "BIT_CAP_REACHED" and r200["candidate_alpha_bits"] == 505 and r200["max_alpha_bits"] == 131, "cap 200")
    out["q_mm_naive_evaluated_max_bits"] = r["max_alpha_bits"]
    out["q_mm_naive_candidate_bits"] = r["candidate_alpha_bits"]
    # Singular pencil (common kernel (1,-3,-1), threshold 1): every strategy converges now.
    A, C = M([[5, 2, -1], [2, 1, -1], [-1, -1, 2]]), M([[-1, 0, -1], [0, 0, 0], [-1, 0, -1]])
    steps = {}
    for s in L.STRATEGIES:
        r = L.run_lakatos_loop(A, C, F(-3), s)
        check(r["status"] == "CONVERGED" and F(r["alpha_star"]) == 1, f"singular {s}")
        steps[s] = r["tightening_steps"]
    check(any(e.get("common_kernel_dim", 0) > 0 for e in L.run_lakatos_loop(A, C, F(-3), "multimode_rref")["trace"]), "deflation used")
    out["singular_example_steps"] = steps
    # Seeded singular-pencil fuzz: PSD A with a common kernel with C.
    rng = random.Random(99)
    tally: dict[str, int] = {}
    for _ in range(60):
        n = rng.randint(2, 4)
        while True:
            P = [[F(rng.randint(-3, 3)) for _ in range(n)] for _ in range(n)]
            if L.exact_det(P) != 0:
                break
        k = rng.randint(1, n - 1)
        D = [F(0)] * k + [F(rng.randint(1, 3)) for _ in range(n - k)]
        Lam = [F(0)] * k + [F(rng.randint(-6, 6), rng.choice([1, 2, 3])) for _ in range(n - k)]
        star = max(Lam[i] / D[i] for i in range(k, n))
        A = L._congruence(P, L._diag(D))
        C = L._congruence(P, L._diag([-x for x in Lam]))
        for start in (star - 25, star - F(1, 7)):
            r = L.run_lakatos_loop(A, C, start, "multimode_rref")
            key = r["status"]
            if key == "CONVERGED":
                check(F(r["alpha_star"]) == star, "singular fuzz: wrong alpha*")
            if any(e.get("tighten_mode") == "RAYLEIGH_CUT_SUBSPACE_DET_ZERO" for e in r["trace"]):
                key += "+DET_ZERO_FALLBACK"
            tally[key] = tally.get(key, 0) + 1
    out["singular_fuzz_multimode_120_runs"] = dict(sorted(tally.items()))
    # Infeasible pencils with PSD A.
    r = L.run_lakatos_loop(M([[1, 0], [0, 0]]), M([[0, 1], [1, 0]]), F(0), "multimode_rref")
    check(r["status"] == "INFEASIBLE" and "alpha_star" not in r, "det -1 pencil")
    out["infeasible_det_minus_one"] = r["infeasible_reason"]
    r = L.run_lakatos_loop(M([[1, 0], [0, 0]]), M([[0, 0], [0, -1]]), F(0), "naive_first_only")
    check(r["status"] == "INFEASIBLE" and r["infeasible_reason"] == "WITNESS_WITH_ZERO_A_NORM", "zero A-norm witness")
    out["infeasible_zero_a_norm"] = r["infeasible_reason"]
    # Step limit.
    A, C, _ = families()["Q_WCS"]
    r = L.run_lakatos_loop(A, C, F(0), "sequential_novel", max_steps=2)
    check(r["status"] == "MAX_STEPS_REACHED" and r["tightening_steps"] == 2 and "alpha_star" not in r, "max steps")
    out["max_steps"] = r["status"]
    # Large inputs fail cleanly (old code: ValueError from int-to-str on a 6000-bit start).
    A, C, _ = families()["Q_MM"]
    big = F(7 * 2**5990 - 1, 3 * 2**5990)
    out["start_over_bit_cap"] = raises(L.run_lakatos_loop, A, C, big, "multimode_rref")
    out["bit_cap_over_max"] = raises(L.run_lakatos_loop, A, C, F(0), "multimode_rref", bit_cap=L.MAX_BIT_CAP + 1)
    mid = F(7 * 2**1990 - 1, 3 * 2**1990)
    r = L.run_lakatos_loop(A, C, mid, "multimode_rref", bit_cap=L.MAX_BIT_CAP)
    out["start_of_3990_bits_runs_to"] = r["status"]
    return out


def section_baselines() -> dict:
    """F-lakatos-2, F-claims-9, verifier additional finding 4, decision 5."""
    out = {}
    fam = families()
    A, C, star = fam["Q_Schur"]
    out["dyadic_lower_end_psd"] = raises(L.run_dyadic_bisection_baseline, A, C, F(5), F(10), star)
    out["dyadic_upper_end_refuted"] = raises(L.run_dyadic_bisection_baseline, A, C, F(0), F(4), star)
    out["reconstruction_lower_end_psd"] = raises(L.run_bisection_reconstruction_baseline, A, C, F(5), F(10))
    hits = {}
    for lo, hi in ((0, 8), (0, 9), (0, 10), (0, 16), (4, 5)):
        r = L.run_dyadic_bisection_baseline(A, C, F(lo), F(hi), star)
        depth = r["threshold_bisection_depth"]
        check(r["exact_hit"] is (depth is not None and depth <= 24), "exact hit iff star is a bisection point")
        hits[f"[{lo},{hi}]"] = r["exact_hit"]
    check(hits == {"[0,8]": True, "[0,9]": True, "[0,10]": False, "[0,16]": True, "[4,5]": True}, "Q_Schur brackets")
    out["q_schur_dyadic_exact_hit_by_bracket"] = hits
    depths = {}
    for name, (A, C, star) in fam.items():
        r = L.run_dyadic_bisection_baseline(A, C, F(0), F(10), star)
        depths[name] = r["threshold_bisection_depth"]
        check(depths[name] is None and r["exact_hit"] is False, "no family threshold is a bisection point of [0,10]")
        rb = L.run_bisection_reconstruction_baseline(A, C, F(0), F(10))
        check(rb["status"] == "CONVERGED" and F(rb["alpha_star"]) == star, f"{name}: reconstruction")
    out["bisection_depth_0_10"] = depths
    A, C = M([[1, 0], [0, 1]]), M([[0, -1], [-1, -1]])
    rb = L.run_bisection_reconstruction_baseline(A, C, F(0), F(10), max_rounds=20)
    check(rb["status"] == "ROUND_LIMIT_REACHED", "irrational threshold cannot be reconstructed")
    out["reconstruction_golden_ratio"] = rb["status"]
    rng = random.Random(7)
    compared = 0
    for _ in range(500):
        a = F(rng.randint(-60, 60), rng.randint(1, 13))
        b = a + F(rng.randint(1, 40), rng.randint(1, 50))
        got = L.simplest_rational_in(a, b)
        best = None
        q = 1
        while best is None:
            cands = [F(p, q) for p in range(-100 * q, 100 * q + 1) if a < F(p, q) <= b]
            if cands:
                best = min(cands, key=abs)
            q += 1
        check(got == best, "simplest rational disagrees with brute force")
        compared += 1
    out["simplest_rational_brute_force"] = compared
    return out


def section_witness_semantics() -> dict:
    """F-lakatos-13: the witness list is not a complete set of negative directions."""
    st, w = L.exact_psd_or_refute_all(M([[0, 1, 0], [1, 0, 0], [0, 0, -1]]))
    check(st == "REFUTED" and len(w) == 1, "two negative eigenvalues, one witness")
    st2, w2 = L.exact_psd_or_refute_all(M([[-1, 5], [5, -1]]))
    check(st2 == "REFUTED" and len(w2) == 2, "one negative eigenvalue, two witnesses")
    st3, w3 = L.exact_psd_or_refute_all(M([[0, 1, 1], [1, 0, 1], [1, 1, 0]]))
    check(st3 == "REFUTED" and len(w3) == 3 and L.basis_rank(w3) == 2, "three witnesses of rank 2")  # type: ignore[arg-type]
    return {"witness_counts": [len(w), len(w2), len(w3)]}


def section_suite_gates_can_fail() -> dict:
    """Every gate of build_suite_a fails on some input."""
    out = {}
    fam = families()
    A, C, star = fam["Q_Schur"]
    good = L.run_lakatos_loop(A, C, F(0), "multimode_rref")
    L._gate_converged_to("Q_Schur", "control", good, star)
    out["gate_converged_wrong_star"] = raises(L._gate_converged_to, "Q_Schur", "x", good, F(5))
    golden = L.run_lakatos_loop(M([[1, 0], [0, 1]]), M([[0, -1], [-1, -1]]), F(-1), "multimode_rref")
    out["gate_converged_not_converged"] = raises(L._gate_converged_to, "golden", "x", golden, F(1))
    L._gate_value_if_converged("Q_Schur", "control", good, star)
    out["gate_value_wrong_star"] = raises(L._gate_value_if_converged, "Q_Schur", "x", good, F(4))
    psd_start = L.run_lakatos_loop(A, C, F(5), "multimode_rref")
    out["gate_value_psd_start"] = raises(L._gate_value_if_converged, "Q_Schur", "x", psd_start, star)
    eps = [F(1), F(1, 10), F(1, 1000), F(1, 1000000)]
    L._sharpness_probes("Q_Schur", A, C, star, [2, 5, 4], eps)
    out["probes_star_too_high"] = raises(L._sharpness_probes, "Q_Schur", A, C, F(5), [2, 5, 4], eps)
    out["probes_star_too_low"] = raises(L._sharpness_probes, "Q_Schur", A, C, F(4), [2, 5, 4], eps)
    out["probes_bad_ray"] = raises(L._sharpness_probes, "Q_Schur", A, C, star, [1, 0, 0], eps)
    rb = L.run_bisection_reconstruction_baseline(A, C, F(0), F(10))
    out["gate_reconstruction_wrong_star"] = raises(L._gate_converged_to, "Q_Schur", "x", rb, F(4))
    return out


def _load_verifier():  # type: ignore[no-untyped-def]
    spec = importlib.util.spec_from_file_location("verge_independent_verifier", ROOT / "tests" / "test_verge_independent.py")
    check(spec is not None and spec.loader is not None, "cannot load the verifier")
    mod = importlib.util.module_from_spec(spec)  # type: ignore[arg-type]
    spec.loader.exec_module(mod)  # type: ignore[union-attr]
    return mod


def _reject_float(raw: str) -> object:
    raise CheckFailure(f"float in certificate: {raw}")


def section_verifier_mutants() -> dict:
    """F-lakatos-12, F-claims-2 (Suite A part), verifier additional finding 3, claims NEW 5."""
    tvi = _load_verifier()
    base = json.loads(json.dumps(L.build_suite_a(), sort_keys=True), parse_float=_reject_float)
    tvi.verify_suite_a(copy.deepcopy(base))

    def fam(c: dict, name: str) -> dict:
        return c["families"][name]

    def m_above_sos_emptied(c: dict) -> None:
        for f in c["families"].values():
            for p in f["sharpness_above_alpha_star"]:
                p["sos_certificate"] = []

    def m_above_sos_deleted(c: dict) -> None:
        for f in c["families"].values():
            for p in f["sharpness_above_alpha_star"]:
                del p["sos_certificate"]

    def m_naive_trace_empty(c: dict) -> None:
        fam(c, "Q_MM")["naive_first_only_ablation"]["trace"] = []

    def m_naive_nonsense(c: dict) -> None:
        for s in fam(c, "Q_MM")["naive_first_only_ablation"]["trace"]:
            s["rayleigh_cut"] = "-1"
            s["next_alpha"] = "-5"
            s["witness_values"] = ["7"] * len(s["witness_values"])
            s["primary_witness"] = [0, 0, 0, 0]

    def m_naive_counts(c: dict) -> None:
        na = fam(c, "Q_MM")["naive_first_only_ablation"]
        na["max_alpha_bits"] = 10**9
        na["tightening_steps"] = -3
        na["subspace_dim_reached"] = 99

    def m_naive_max_bits_candidate(c: dict) -> None:
        fam(c, "Q_MM")["naive_first_only_ablation"]["max_alpha_bits"] = 2001

    def m_naive_objects_replaced(c: dict) -> None:
        for n in ("Q_Schur", "Q_WCS"):
            fam(c, n)["naive_first_only_ablation"] = {"anything": True}

    def m_dyadic_steps(c: dict) -> None:
        for f in c["families"].values():
            f["dyadic_bisection_24_steps"]["steps"] = 1

    def m_dyadic_gap_bits(c: dict) -> None:
        for f in c["families"].values():
            f["dyadic_bisection_24_steps"]["upper_gap_bits"] = -1

    def m_dyadic_bracket(c: dict) -> None:
        d = fam(c, "Q_MM")["dyadic_bisection_24_steps"]
        d["bracket_hi"] = "7/3"
        d["exact_hit"] = True
        d["upper_gap_exact"] = "0"

    def m_tighten_mode(c: dict) -> None:
        for f in c["families"].values():
            for k in ("multimode_rref", "sequential_novel"):
                for s in f[k]["trace"][:-1]:
                    s["tighten_mode"] = "MADE_UP"

    def m_subspace_dim(c: dict) -> None:
        fam(c, "Q_WCS")["sequential_novel"]["trace"][1]["subspace_dim"] = 77

    def m_picked(c: dict) -> None:
        fam(c, "Q_WCS")["multimode_rref"]["trace"][0]["picked"] = [0]

    def m_alpha_bits(c: dict) -> None:
        fam(c, "Q_WCS")["sequential_novel"]["trace"][2]["alpha_bits"] = 0

    def m_next_alpha(c: dict) -> None:
        fam(c, "Q_WCS")["multimode_rref"]["trace"][0]["next_alpha"] = "1"

    def m_alpha_star_family(c: dict) -> None:
        fam(c, "Q_Schur")["A"][0][0] = "2"
        fam(c, "Q_Schur")["expected_alpha_star"] = "9/4"

    def m_sweep_steps(c: dict) -> None:
        fam(c, "Q_Cong5")["start_sweep"]["strategies"]["multimode_rref"]["runs"][30]["run"]["tightening_steps"] += 1

    def m_sweep_histogram(c: dict) -> None:
        h = fam(c, "Q_MM")["start_sweep"]["strategies"]["naive_first_only"]["histogram"]
        h["BIT_CAP_REACHED"] = h["BIT_CAP_REACHED"] - 1
        h["CONVERGED_IN_4"] = h["CONVERGED_IN_4"] + 1

    def m_sweep_trace(c: dict) -> None:
        run = fam(c, "Q_Cong5")["start_sweep"]["strategies"]["naive_first_only"]["runs"][7]["run"]
        run["trace"][0]["witnesses"][0] = [2 * x for x in run["trace"][0]["witnesses"][0]]

    def m_sweep_status_relabel(c: dict) -> None:
        entry = fam(c, "Q_MM")["start_sweep"]["strategies"]["multimode_rref"]["runs"][35]
        entry["run"]["status"] = "MAX_STEPS_REACHED"
        entry["outcome"] = "MAX_STEPS_REACHED"
        hist = fam(c, "Q_MM")["start_sweep"]["strategies"]["multimode_rref"]["histogram"]
        hist["BIT_CAP_REACHED"] -= 1
        hist["MAX_STEPS_REACHED"] = 1

    def m_orders_dropped(c: dict) -> None:
        c["q_mm_naive_coordinate_orders"]["orders"].pop()

    def m_orders_summary(c: dict) -> None:
        c["summary"]["q_mm_naive_coordinate_orders"] = {"BIT_CAP_REACHED": 24}

    def m_orders_trace(c: dict) -> None:
        c["q_mm_naive_coordinate_orders"]["orders"][3]["run"]["trace"][1]["rayleigh_cut"] = "2"

    def m_recon_checks(c: dict) -> None:
        fam(c, "Q_WCS")["bisection_reconstruction_baseline"]["psd_checks"] = 18
        c["summary"]["reconstruction_psd_checks"]["Q_WCS"] = 18

    def m_recon_round(c: dict) -> None:
        fam(c, "Q_MM")["bisection_reconstruction_baseline"]["rounds"][0]["simplest"] = "3"

    def m_step0_rank(c: dict) -> None:
        fam(c, "Q_Schur")["step0_from_zero"]["witness_rank"] = 3

    def m_sharpness_vector(c: dict) -> None:
        fam(c, "Q_MM")["multimode_rref"]["sharpness_vector"] = [1, 1, 1, 1]

    def m_boundary_vector(c: dict) -> None:
        fam(c, "Q_Cong5")["sequential_novel"]["trace"][1]["boundary_vector"] = [0, 1, 0, 0, 0]

    def m_candidate_bits(c: dict) -> None:
        fam(c, "Q_MM")["naive_first_only_ablation"]["candidate_alpha_bits"] = 3000

    def m_converged_flag(c: dict) -> None:
        fam(c, "Q_MM")["naive_first_only_ablation"]["converged"] = True

    def m_schur_alt_bracket(c: dict) -> None:
        c["dyadic_q_schur_bracket_0_16"]["exact_hit"] = False

    def m_summary_dyadic(c: dict) -> None:
        c["summary"]["dyadic_0_10_exact_hits"] = 3

    def k_sos_weight(c: dict) -> None:
        fam(c, "Q_MM")["multimode_rref"]["sos_certificate"][0]["weight"] = "1/7"

    def k_rayleigh(c: dict) -> None:
        fam(c, "Q_WCS")["multimode_rref"]["trace"][0]["rayleigh_cut"] = "1/3"

    def k_exact_hit(c: dict) -> None:
        fam(c, "Q_Schur")["dyadic_bisection_24_steps"]["exact_hit"] = True

    def k_below_witness(c: dict) -> None:
        fam(c, "Q_MM")["sharpness_below_alpha_star"][0]["synthesized_witness"] = [1, 1, 1, 1]

    mutants = [
        ("above-alpha* SOS certificates emptied", m_above_sos_emptied),
        ("above-alpha* SOS certificates deleted", m_above_sos_deleted),
        ("Q_MM naive trace := []", m_naive_trace_empty),
        ("Q_MM naive cuts, next_alpha, values, witness replaced by nonsense", m_naive_nonsense),
        ("Q_MM naive max_alpha_bits, steps, dim replaced", m_naive_counts),
        ("Q_MM naive max_alpha_bits := unevaluated candidate bits 2001", m_naive_max_bits_candidate),
        ("Q_Schur/Q_WCS naive objects replaced by {'anything': True}", m_naive_objects_replaced),
        ("dyadic steps := 1", m_dyadic_steps),
        ("dyadic upper_gap_bits := -1", m_dyadic_gap_bits),
        ("Q_MM dyadic bracket claims an exact hit", m_dyadic_bracket),
        ("converged runs: tighten_mode := MADE_UP", m_tighten_mode),
        ("Q_WCS sequential subspace_dim := 77", m_subspace_dim),
        ("Q_WCS multimode picked := [0]", m_picked),
        ("Q_WCS sequential alpha_bits := 0", m_alpha_bits),
        ("Q_WCS multimode step 0 next_alpha := 1", m_next_alpha),
        ("Q_Schur A[0][0] := 2 with alpha* := 9/4", m_alpha_star_family),
        ("Q_Cong5 sweep run steps edited", m_sweep_steps),
        ("Q_MM naive sweep histogram edited", m_sweep_histogram),
        ("Q_Cong5 sweep witness replaced", m_sweep_trace),
        ("Q_MM sweep run relabelled consistently", m_sweep_status_relabel),
        ("Q_MM coordinate order dropped", m_orders_dropped),
        ("Q_MM coordinate-order summary edited", m_orders_summary),
        ("Q_MM coordinate-order trace edited", m_orders_trace),
        ("Q_WCS reconstruction psd_checks := 18 (consistent summary)", m_recon_checks),
        ("Q_MM reconstruction round edited", m_recon_round),
        ("Q_Schur step-0 witness rank := 3", m_step0_rank),
        ("Q_MM multimode sharpness vector edited", m_sharpness_vector),
        ("Q_Cong5 sequential boundary vector edited", m_boundary_vector),
        ("Q_MM naive candidate_alpha_bits edited", m_candidate_bits),
        ("Q_MM naive converged := True", m_converged_flag),
        ("Q_Schur [0,16] exact_hit := False", m_schur_alt_bracket),
        ("summary dyadic_0_10_exact_hits := 3", m_summary_dyadic),
        ("control: SOS weight altered", k_sos_weight),
        ("control: multimode rayleigh_cut altered", k_rayleigh),
        ("control: Q_Schur dyadic exact_hit := True", k_exact_hit),
        ("control: below-alpha* witness altered", k_below_witness),
    ]
    rejected = {}
    for label, mut in mutants:
        c = copy.deepcopy(base)
        mut(c)
        check(c != base, f"mutant changes nothing: {label}")
        try:
            tvi.verify_suite_a(c)
        except (tvi.VerificationError, KeyError, TypeError) as e:
            rejected[label] = type(e).__name__
            continue
        raise CheckFailure(f"verifier accepted mutant: {label}")
    return {"mutants_rejected": len(rejected), "rejection_types": rejected}


SECTIONS = [
    ("input_validation", section_input_validation),
    ("result_semantics", section_result_semantics),
    ("rational_roots", section_rational_roots),
    ("stop_reasons", section_stop_reasons),
    ("baselines", section_baselines),
    ("witness_semantics", section_witness_semantics),
    ("suite_gates_can_fail", section_suite_gates_can_fail),
    ("verifier_mutants", section_verifier_mutants),
]


def main() -> int:
    results: dict[str, object] = {}
    failures: list[str] = []
    for name, fn in SECTIONS:
        try:
            results[name] = fn()
        except Exception as e:  # report every failing section, not only the first
            failures.append(f"{name}: {type(e).__name__}: {str(e)[:300]}")
    if failures:
        for f in failures:
            print(f"LAKATOS_ROBUSTNESS_FAILED {f}", file=sys.stderr)
        return 1
    results["verdict"] = "PASS"
    print(json.dumps(results, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
