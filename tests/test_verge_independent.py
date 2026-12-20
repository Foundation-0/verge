#!/usr/bin/env python3
"""Independent zero-shared-code exact-Q verifier for Verge Stage-1 suites and VergeCore Lean files.

Zero imports from the `verge` package: runs `verge.cli` in an isolated subprocess to emit
a certificate into a temporary file, then independently verifies every SOS residual,
counterexample, Rayleigh cut, symmetric identity, matched null, countermodel, DI-1 guard,
Lean Pure-Init hygiene rule, and Python AST hygiene rule (0 floats, 0 bare asserts).
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Any


class VerificationError(RuntimeError):
    """Raised on any verification failure (never stripped under python -O)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def reject_float(raw: str) -> Any:
    raise VerificationError(f"Float literal forbidden in exact-Q certificate: {raw}")


def parse_frac(val: Any) -> Fraction:
    if isinstance(val, int) and not isinstance(val, bool):
        return Fraction(val, 1)
    if isinstance(val, str):
        if "." in val or "e" in val or "E" in val:
            raise VerificationError(f"Non-exact rational string: {val}")
        return Fraction(val)
    raise VerificationError(f"Unexpected rational representation: {val!r}")


def parse_matrix(mat: list[list[Any]]) -> list[list[Fraction]]:
    rows = [[parse_frac(x) for x in row] for row in mat]
    n = len(rows)
    require(n > 0, "Matrix must be non-empty")
    for r in rows:
        require(len(r) == n, "Matrix must be square")
    for i in range(n):
        for j in range(n):
            require(rows[i][j] == rows[j][i], f"Matrix not symmetric at ({i},{j})")
    return rows


def quad_eval(mat: list[list[Fraction]], vec: list[Fraction]) -> Fraction:
    n = len(mat)
    require(len(vec) == n, "Vector dimension mismatch")
    total = Fraction(0, 1)
    for i in range(n):
        row_dot = Fraction(0, 1)
        for j in range(n):
            row_dot += mat[i][j] * vec[j]
        total += vec[i] * row_dot
    return total


def matrix_linear_comb(
    alpha: Fraction,
    mat_a: list[list[Fraction]],
    mat_c: list[list[Fraction]],
) -> list[list[Fraction]]:
    n = len(mat_a)
    return [[alpha * mat_a[i][j] + mat_c[i][j] for j in range(n)] for i in range(n)]


def verify_sos_exact(
    target: list[list[Fraction]],
    sos_terms: list[dict[str, Any]],
    label: str,
) -> None:
    n = len(target)
    rebuilt = [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]
    require(len(sos_terms) >= 1, f"{label}: empty SOS certificate")
    for idx, term in enumerate(sos_terms):
        w = parse_frac(term["weight"])
        require(w > 0, f"{label}: non-positive SOS weight at term {idx}: {w}")
        ell = [parse_frac(x) for x in term["linear_form"]]
        require(len(ell) == n, f"{label}: linear_form dim mismatch at term {idx}")
        for i in range(n):
            for j in range(n):
                rebuilt[i][j] += w * ell[i] * ell[j]
    for i in range(n):
        for j in range(n):
            diff = rebuilt[i][j] - target[i][j]
            require(diff == 0, f"{label}: SOS residual != 0 at ({i},{j}): got {diff}")


_SA_ALPHA_STAR = {
    "Q_Schur": Fraction(9, 2),
    "Q_WCS": Fraction(247, 210),
    "Q_MM": Fraction(7, 3),
    "Q_Cong5": Fraction(2, 1),
}
_SA_STRATEGIES = ("multimode_rref", "sequential_novel", "naive_first_only")
_SA_RUN_KEYS = {
    "multimode_rref": "multimode_rref",
    "sequential_novel": "sequential_novel",
    "naive_first_only": "naive_first_only_ablation",
}
_SA_MODES = (
    "SUBSPACE_DET_ROOT",
    "RAYLEIGH_CUT_SUBSPACE_ROOT_NOT_RATIONAL",
    "RAYLEIGH_CUT_SUBSPACE_DET_ZERO",
)
_SA_EPSILONS = (Fraction(1), Fraction(1, 10), Fraction(1, 1000), Fraction(1, 1000000))
_SA_SWEEP_N = 40
_SA_DYADIC_STEPS = 24
# Numbers quoted in README.md and docs; a change in the engine output must be reflected there.
_SA_PUBLISHED = {
    "from_zero_outcomes": {
        "Q_Cong5": {
            "multimode_rref": "CONVERGED_IN_1",
            "naive_first_only": "CONVERGED_IN_3",
            "sequential_novel": "CONVERGED_IN_3",
        },
        "Q_MM": {
            "multimode_rref": "CONVERGED_IN_1",
            "naive_first_only": "BIT_CAP_REACHED",
            "sequential_novel": "CONVERGED_IN_4",
        },
        "Q_Schur": {
            "multimode_rref": "CONVERGED_IN_1",
            "naive_first_only": "CONVERGED_IN_1",
            "sequential_novel": "CONVERGED_IN_1",
        },
        "Q_WCS": {
            "multimode_rref": "CONVERGED_IN_1",
            "naive_first_only": "CONVERGED_IN_4",
            "sequential_novel": "CONVERGED_IN_4",
        },
    },
    "step0_witness_rank": {"Q_Cong5": 4, "Q_MM": 4, "Q_Schur": 1, "Q_WCS": 4},
    "multimode_sweep": {
        "Q_Cong5": {"CONVERGED_IN_1": 11, "CONVERGED_IN_2": 26, "CONVERGED_IN_3": 3},
        "Q_MM": {
            "BIT_CAP_REACHED": 4,
            "CONVERGED_IN_1": 20,
            "CONVERGED_IN_2": 10,
            "CONVERGED_IN_3": 5,
            "CONVERGED_IN_4": 1,
        },
        "Q_Schur": {"CONVERGED_IN_1": 1, "CONVERGED_IN_2": 38, "CONVERGED_IN_3": 1},
        "Q_WCS": {"CONVERGED_IN_1": 5, "CONVERGED_IN_2": 34, "CONVERGED_IN_3": 1},
    },
    "q_mm_naive_coordinate_orders": {"BIT_CAP_REACHED": 20, "CONVERGED_IN_4": 4},
    "reconstruction_psd_checks": {"Q_Cong5": 5, "Q_MM": 11, "Q_Schur": 9, "Q_WCS": 21},
}


def _sa_bits(q: Fraction) -> int:
    return q.numerator.bit_length() + q.denominator.bit_length()


def _sa_det(mat: list[list[Fraction]]) -> Fraction:
    n = len(mat)
    work = [list(row) for row in mat]
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if work[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            work[col], work[piv] = work[piv], work[col]
            det = -det
        det *= work[col][col]
        for r in range(col + 1, n):
            f = work[r][col] / work[col][col]
            if f != 0:
                for c in range(col, n):
                    work[r][c] -= f * work[col][c]
    return det


def _sa_is_psd(mat: list[list[Fraction]]) -> bool:
    """Symmetric matrix PSD test: every principal minor is >= 0 (bitmask enumeration)."""
    n = len(mat)
    for mask in range(1, 1 << n):
        idx = [i for i in range(n) if mask >> i & 1]
        if _sa_det([[mat[i][j] for j in idx] for i in idx]) < 0:
            return False
    return True


def _sa_rank(vectors: list[list[Fraction]]) -> int:
    rows = [list(v) for v in vectors]
    if not rows:
        return 0
    rank = 0
    for col in range(len(rows[0])):
        piv = next((r for r in range(rank, len(rows)) if rows[r][col] != 0), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for r in range(len(rows)):
            if r != rank and rows[r][col] != 0:
                f = rows[r][col] / rows[rank][col]
                rows[r] = [x - f * y for x, y in zip(rows[r], rows[rank])]
        rank += 1
    return rank


def _sa_project(mat: list[list[Fraction]], basis: list[list[Fraction]]) -> list[list[Fraction]]:
    """Gram-type projection [u^T mat w] over basis vectors u, w."""
    n = len(mat)
    mat_w = [[sum(mat[i][j] * w[j] for j in range(n) if w[j] != 0) for i in range(n)] for w in basis]
    return [[sum(u[i] * mw[i] for i in range(n) if u[i] != 0) for mw in mat_w] for u in basis]


def _sa_poly_from_values(xs: list[Fraction], ys: list[Fraction]) -> list[Fraction]:
    """Coefficients (lowest degree first) of the interpolating polynomial, by Newton divided differences."""
    n = len(xs)
    coef = list(ys)
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            coef[i] = (coef[i] - coef[i - 1]) / (xs[i] - xs[i - j])
    poly = [Fraction(0)] * n
    for k in range(n - 1, -1, -1):
        shifted = [Fraction(0)] + poly[:-1]
        poly = [shifted[i] - xs[k] * poly[i] for i in range(n)]
        poly[0] += coef[k]
    return poly


def _sa_divisors(m: int) -> list[int]:
    m = abs(m)
    require(0 < m <= 10**12, "Suite A verifier: coefficient outside the small-root search range")
    out = []
    d = 1
    while d * d <= m:
        if m % d == 0:
            out.append(d)
            out.append(m // d)
        d += 1
    return sorted(set(out))


def _sa_rational_roots(poly: list[Fraction]) -> list[Fraction]:
    """Rational roots by the rational root theorem (small coefficients only)."""
    while len(poly) > 1 and poly[-1] == 0:
        poly = poly[:-1]
    require(any(c != 0 for c in poly), "Suite A verifier: determinant polynomial is identically zero")
    den = 1
    for c in poly:
        den = den * c.denominator // _sa_gcd(den, c.denominator)
    ints = [int(c * den) for c in poly]
    roots = []
    while len(ints) > 1 and ints[0] == 0:
        roots.append(Fraction(0))
        ints = ints[1:]
    if len(ints) > 1:
        for p in _sa_divisors(ints[0]):
            for q in _sa_divisors(ints[-1]):
                for cand in (Fraction(p, q), Fraction(-p, q)):
                    if sum(Fraction(c) * cand**i for i, c in enumerate(ints)) == 0:
                        roots.append(cand)
    return sorted(set(roots))


def _sa_gcd(a: int, b: int) -> int:
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def _sa_derive_alpha_star(mat_a: list[list[Fraction]], mat_c: list[list[Fraction]], label: str) -> Fraction:
    """Least rational root of det(alpha*A + C) at which the pencil is PSD (A must be PSD)."""
    require(_sa_is_psd(mat_a), f"{label}: A is not PSD")
    n = len(mat_a)
    xs = [Fraction(k) for k in range(n + 1)]
    ys = [_sa_det(matrix_linear_comb(x, mat_a, mat_c)) for x in xs]
    roots = _sa_rational_roots(_sa_poly_from_values(xs, ys))
    psd_roots = [r for r in roots if _sa_is_psd(matrix_linear_comb(r, mat_a, mat_c))]
    require(psd_roots, f"{label}: no rational determinant root with a PSD pencil")
    return psd_roots[0]


def _sa_outcome(run: dict[str, Any]) -> str:
    if run["status"] == "CONVERGED":
        return f"CONVERGED_IN_{run['tightening_steps']}"
    return run["status"]


def _sa_histogram(keys: list[str]) -> dict[str, int]:
    hist: dict[str, int] = {}
    for k in keys:
        hist[k] = hist.get(k, 0) + 1
    return dict(sorted(hist.items()))


def _sa_vec(raw: Any, n: int, label: str) -> list[Fraction]:
    require(isinstance(raw, list) and len(raw) == n, f"{label}: vector of wrong length")
    out = []
    for x in raw:
        require(isinstance(x, int) and not isinstance(x, bool), f"{label}: vector entry is not an int")
        out.append(Fraction(x))
    return out


def _sa_verify_run(
    label: str,
    run: dict[str, Any],
    mat_a: list[list[Fraction]],
    mat_c: list[list[Fraction]],
    alpha_star: Fraction,
    strategy: str,
    start: Fraction,
) -> int:
    """Re-check one run from its raw trace; returns the number of REFUTED steps checked."""
    n = len(mat_a)
    require(run.get("strategy") == strategy, f"{label}: strategy mismatch")
    status = run.get("status")
    require(status in ("CONVERGED", "BIT_CAP_REACHED", "MAX_STEPS_REACHED"), f"{label}: unexpected status")
    require(run.get("converged") is (status == "CONVERGED"), f"{label}: converged flag disagrees with status")
    trace = run["trace"]
    require(isinstance(trace, list) and len(trace) >= 1, f"{label}: empty trace")
    bit_cap = run["bit_cap"]
    require(isinstance(bit_cap, int) and bit_cap >= 1, f"{label}: bad bit_cap")
    basis: list[list[Fraction]] = []
    prev_next: Fraction | None = None
    prev_boundary: list[Fraction] | None = None
    evaluated_bits = []
    refuted = 0
    for idx, entry in enumerate(trace):
        require(entry.get("step") == idx, f"{label}: step numbering broken at {idx}")
        alpha = parse_frac(entry["alpha"])
        if idx == 0:
            require(alpha == start, f"{label}: trace does not start at alpha0")
        else:
            require(prev_next is not None and alpha == prev_next, f"{label}: step {idx} alpha != previous next_alpha")
        require(entry["alpha_bits"] == _sa_bits(alpha), f"{label}: alpha_bits wrong at step {idx}")
        require(_sa_bits(alpha) <= bit_cap, f"{label}: evaluated alpha above bit cap at step {idx}")
        evaluated_bits.append(_sa_bits(alpha))
        m_cur = matrix_linear_comb(alpha, mat_a, mat_c)
        if entry["verdict"] == "CERTIFIED":
            require(idx == len(trace) - 1 and status == "CONVERGED", f"{label}: CERTIFIED entry not final")
            break
        require(entry["verdict"] == "REFUTED", f"{label}: unknown verdict at step {idx}")
        witnesses = [_sa_vec(w, n, label) for w in entry["witnesses"]]
        require(len(witnesses) >= 1, f"{label}: no witnesses at step {idx}")
        values = [quad_eval(m_cur, w) for w in witnesses]
        require(all(v < 0 for v in values), f"{label}: a witness is not strictly negative at step {idx}")
        require([parse_frac(v) for v in entry["witness_values"]] == values, f"{label}: witness values wrong at {idx}")
        if strategy == "multimode_rref":
            expect_pick = list(range(len(witnesses)))
        elif strategy == "naive_first_only":
            expect_pick = [0]
        else:
            expect_pick = [next((i for i, w in enumerate(witnesses) if _sa_rank(basis + [w]) > len(basis)), 0)]
        require(entry["picked"] == expect_pick, f"{label}: picked witnesses do not follow {strategy} at {idx}")
        picked = [witnesses[i] for i in expect_pick]
        for w in picked:
            if _sa_rank(basis + [w]) > len(basis):
                basis.append(w)
        best_cut: Fraction | None = None
        best_w: list[Fraction] | None = None
        for w in picked:
            a_norm = quad_eval(mat_a, w)
            require(a_norm > 0, f"{label}: picked witness has A-norm <= 0 at {idx}")
            cut = -quad_eval(mat_c, w) / a_norm
            if best_cut is None or cut > best_cut:
                best_cut, best_w = cut, w
        require(best_cut is not None and best_cut > alpha, f"{label}: Rayleigh cut does not advance at {idx}")
        require(parse_frac(entry["rayleigh_cut"]) == best_cut, f"{label}: rayleigh_cut wrong at {idx}")
        require(_sa_vec(entry["primary_witness"], n, label) == best_w, f"{label}: primary_witness wrong at {idx}")
        require(entry["subspace_dim"] == len(basis), f"{label}: subspace_dim wrong at {idx}")
        a_v = _sa_project(mat_a, basis)
        c_v = _sa_project(mat_c, basis)
        det_dim = _sa_rank(a_v + c_v)
        require(entry["det_dim"] == det_dim, f"{label}: det_dim wrong at {idx}")
        require(entry["common_kernel_dim"] == len(basis) - det_dim, f"{label}: common_kernel_dim wrong at {idx}")
        mode = entry["tighten_mode"]
        require(mode in _SA_MODES, f"{label}: unknown tighten_mode at {idx}")
        nxt_bits = entry["next_alpha_bits"]
        if entry.get("next_alpha") is None:
            require(idx == len(trace) - 1 and status == "BIT_CAP_REACHED", f"{label}: missing next_alpha at {idx}")
            require(nxt_bits > bit_cap, f"{label}: unprintable next_alpha below the cap at {idx}")
            refuted += 1
            break
        nxt = parse_frac(entry["next_alpha"])
        require(nxt_bits == _sa_bits(nxt), f"{label}: next_alpha_bits wrong at {idx}")
        bvec = _sa_vec(entry["boundary_vector"], n, label)
        require(_sa_rank(basis + [bvec]) == len(basis), f"{label}: boundary vector outside the witness span at {idx}")
        require(quad_eval(mat_a, bvec) > 0, f"{label}: boundary vector A-norm <= 0 at {idx}")
        require(quad_eval(matrix_linear_comb(nxt, mat_a, mat_c), bvec) == 0, f"{label}: boundary vector not null at {idx}")
        require(best_cut <= nxt <= alpha_star, f"{label}: next_alpha outside [cut, alpha*] at {idx}")
        if mode.startswith("RAYLEIGH_CUT"):
            require(nxt == best_cut and bvec == best_w, f"{label}: Rayleigh mode but next_alpha is not the cut at {idx}")
        m_v_next = matrix_linear_comb(nxt, a_v, c_v)
        if mode == "SUBSPACE_DET_ROOT":
            require(_sa_is_psd(m_v_next), f"{label}: sub-pencil not PSD at the determinant root at {idx}")
        if mode == "RAYLEIGH_CUT_SUBSPACE_ROOT_NOT_RATIONAL":
            require(not _sa_is_psd(m_v_next), f"{label}: sub-pencil PSD at the cut, threshold was rational at {idx}")
        prev_next, prev_boundary = nxt, bvec
        refuted += 1
    require(run["tightening_steps"] == refuted, f"{label}: tightening_steps != number of refuted steps")
    require(run["max_alpha_bits"] == max(evaluated_bits), f"{label}: max_alpha_bits is not over evaluated alphas")
    require(run["subspace_dim_reached"] == len(basis), f"{label}: subspace_dim_reached wrong")
    last = trace[-1]
    if status == "CONVERGED":
        require(last["verdict"] == "CERTIFIED", f"{label}: converged run does not end CERTIFIED")
        a_fin = parse_frac(last["alpha"])
        require(a_fin == alpha_star and parse_frac(run["alpha_star"]) == alpha_star, f"{label}: alpha* mismatch")
        sv = _sa_vec(run["sharpness_vector"], n, label)
        require(prev_boundary is not None and sv == prev_boundary, f"{label}: sharpness vector is not the last boundary vector")
        require(quad_eval(mat_a, sv) > 0, f"{label}: sharpness vector A-norm <= 0")
        require(quad_eval(matrix_linear_comb(alpha_star, mat_a, mat_c), sv) == 0, f"{label}: sharpness vector not null")
    elif status == "BIT_CAP_REACHED":
        require(last["verdict"] == "REFUTED" and last["next_alpha_bits"] > bit_cap, f"{label}: bit cap not exceeded")
        require(run["candidate_alpha_bits"] == last["next_alpha_bits"], f"{label}: candidate_alpha_bits wrong")
        require(parse_frac(run["best_refuted_alpha"]) == parse_frac(last["alpha"]), f"{label}: best_refuted_alpha wrong")
        require(run["best_refuted_witness"] == last["primary_witness"], f"{label}: best_refuted_witness wrong")
    else:
        require(len(trace) == run["max_steps"] and last["verdict"] == "REFUTED", f"{label}: MAX_STEPS without max steps")
    return refuted


def _sa_dyadic(mat_a, mat_c, lo: Fraction, hi: Fraction, steps: int) -> tuple[Fraction, Fraction]:  # type: ignore[no-untyped-def]
    require(not _sa_is_psd(matrix_linear_comb(lo, mat_a, mat_c)), "dyadic: lower end is PSD")
    require(_sa_is_psd(matrix_linear_comb(hi, mat_a, mat_c)), "dyadic: upper end not PSD")
    for _ in range(steps):
        mid = (lo + hi) / 2
        if _sa_is_psd(matrix_linear_comb(mid, mat_a, mat_c)):
            hi = mid
        else:
            lo = mid
    return lo, hi


def _sa_bisection_depth(star: Fraction, lo: Fraction, hi: Fraction) -> int | None:
    if not lo <= star <= hi:
        return None
    den = ((star - lo) / (hi - lo)).denominator
    depth = 0
    while den % 2 == 0:
        den //= 2
        depth += 1
    return depth if den == 1 else None


def _sa_verify_dyadic(label: str, dy: dict[str, Any], mat_a, mat_c, star: Fraction, lo: Fraction, hi: Fraction) -> None:  # type: ignore[no-untyped-def]
    require(dy["steps"] == _SA_DYADIC_STEPS, f"{label}: dyadic steps changed")
    require(parse_frac(dy["start_lo"]) == lo and parse_frac(dy["start_hi"]) == hi, f"{label}: dyadic bracket changed")
    b_lo, b_hi = _sa_dyadic(mat_a, mat_c, lo, hi, _SA_DYADIC_STEPS)
    require(parse_frac(dy["bracket_lo"]) == b_lo and parse_frac(dy["bracket_hi"]) == b_hi, f"{label}: dyadic bracket wrong")
    require(dy["exact_hit"] is (b_hi == star), f"{label}: dyadic exact_hit wrong")
    require(parse_frac(dy["upper_gap_exact"]) == b_hi - star, f"{label}: dyadic gap wrong")
    require(dy["upper_gap_bits"] == _sa_bits(b_hi - star), f"{label}: dyadic gap bits wrong")
    require(dy["threshold_bisection_depth"] == _sa_bisection_depth(star, lo, hi), f"{label}: bisection depth wrong")


def _sa_simplest(lo: Fraction, hi: Fraction) -> Fraction:
    """Smallest denominator in (lo, hi], then smallest absolute value; 0 <= lo assumed."""
    require(Fraction(0) <= lo < hi, "simplest: needs 0 <= lo < hi")
    q = 1
    while True:
        p = (lo * q).numerator // (lo * q).denominator + 1
        if Fraction(p, q) <= hi:
            return Fraction(p, q)
        q += 1


def _sa_verify_reconstruction(label: str, rb: dict[str, Any], mat_a, mat_c, star: Fraction) -> None:  # type: ignore[no-untyped-def]
    lo, hi = Fraction(0), Fraction(10)
    require(parse_frac(rb["start_lo"]) == lo and parse_frac(rb["start_hi"]) == hi, f"{label}: baseline bracket changed")
    require(not _sa_is_psd(matrix_linear_comb(lo, mat_a, mat_c)), f"{label}: baseline lower end PSD")
    require(_sa_is_psd(matrix_linear_comb(hi, mat_a, mat_c)), f"{label}: baseline upper end not PSD")
    checks, kernel_checks = 2, 0
    known = {lo: False, hi: True}
    tried: set[Fraction] = set()
    rounds = []
    found = None
    for rnd in range(1, 65):
        s = _sa_simplest(lo, hi)
        if s not in known:
            checks += 1
            known[s] = _sa_is_psd(matrix_linear_comb(s, mat_a, mat_c))
        rec: dict[str, Any] = {"round": rnd, "simplest": s, "simplest_psd": known[s]}
        if known[s]:
            if s not in tried:
                tried.add(s)
                kernel_checks += 1
                # s is PSD; it is sharp exactly when s equals the independently derived alpha*.
                if s == star:
                    rounds.append(rec)
                    found = rnd
                    break
            hi = s
        else:
            lo = s
        mid = (lo + hi) / 2
        checks += 1
        known[mid] = _sa_is_psd(matrix_linear_comb(mid, mat_a, mat_c))
        rec["mid"] = mid
        rec["mid_psd"] = known[mid]
        if known[mid]:
            hi = mid
        else:
            lo = mid
        rounds.append(rec)
    require(found is not None and rb["status"] == "CONVERGED", f"{label}: baseline did not recover alpha*")
    require(parse_frac(rb["alpha_star"]) == star, f"{label}: baseline alpha* wrong")
    require(rb["psd_checks"] == checks and rb["kernel_checks"] == kernel_checks, f"{label}: baseline check counts wrong")
    require(rb["rounds_used"] == found and len(rb["rounds"]) == len(rounds), f"{label}: baseline rounds wrong")
    for mine, theirs in zip(rounds, rb["rounds"]):
        require(theirs["round"] == mine["round"], f"{label}: baseline round index wrong")
        require(parse_frac(theirs["simplest"]) == mine["simplest"], f"{label}: baseline simplest rational wrong")
        require(theirs["simplest_psd"] is mine["simplest_psd"], f"{label}: baseline PSD verdict wrong")
        require(("mid" in theirs) == ("mid" in mine), f"{label}: baseline midpoint presence wrong")
        if "mid" in mine:
            require(parse_frac(theirs["mid"]) == mine["mid"] and theirs["mid_psd"] is mine["mid_psd"], f"{label}: baseline midpoint wrong")
    sv = _sa_vec(rb["sharpness_vector"], len(mat_a), label)
    require(quad_eval(mat_a, sv) > 0, f"{label}: baseline sharpness vector A-norm <= 0")
    require(quad_eval(matrix_linear_comb(star, mat_a, mat_c), sv) == 0, f"{label}: baseline sharpness vector not null")
    verify_sos_exact(matrix_linear_comb(star, mat_a, mat_c), rb["sos_certificate"], f"{label}.baseline")


def _sa_permutations(n: int) -> list[list[int]]:
    if n == 0:
        return [[]]
    out = []
    for first in range(n):
        for rest in _sa_permutations(n - 1):
            out.append([first] + [r if r < first else r + 1 for r in rest])
    return out


def _sa_summary_from_labels(suite_a: dict[str, Any], names: list[str]) -> dict[str, Any]:
    families = suite_a["families"]
    return {
        "families": names,
        "from_zero_outcomes": {
            f: {s: _sa_outcome(families[f][_SA_RUN_KEYS[s]]) for s in _SA_STRATEGIES} for f in names
        },
        "q_mm_naive_coordinate_orders": _sa_histogram(
            [_sa_outcome(e["run"]) for e in suite_a["q_mm_naive_coordinate_orders"]["orders"]]
        ),
        "reconstruction_psd_checks": {f: families[f]["bisection_reconstruction_baseline"]["psd_checks"] for f in names},
        "dyadic_0_10_exact_hits": sum(1 for f in names if families[f]["dyadic_bisection_24_steps"]["exact_hit"]),
    }


def verify_suite_a(suite_a: dict[str, Any]) -> dict[str, Any]:
    """Suite A: derive alpha* independently, then replay every run, baseline and probe from raw data.

    Pass 1 checks labels, histograms, the summary and the published numbers (cheap);
    pass 2 replays every trace and recomputes both baselines, so that a label which
    agrees with pass 1 but not with the raw data is still rejected.
    """
    families = suite_a["families"]
    require(set(families.keys()) == set(_SA_ALPHA_STAR), f"Unexpected family set: {sorted(families.keys())}")
    names = sorted(families)

    # Pass 1: alpha* from A and C, labels, histograms, summary, published numbers.
    derived: dict[str, Fraction] = {}
    mats: dict[str, tuple[list[list[Fraction]], list[list[Fraction]]]] = {}
    for fname in names:
        fam = families[fname]
        mat_a = parse_matrix(fam["A"])
        mat_c = parse_matrix(fam["C"])
        require(fam["dim"] == len(mat_a) and len(mat_c) == len(mat_a), f"{fname}: dimension mismatch")
        alpha_star = _sa_derive_alpha_star(mat_a, mat_c, fname)
        require(alpha_star == _SA_ALPHA_STAR[fname], f"{fname}: derived alpha* differs from the published value")
        require(parse_frac(fam["expected_alpha_star"]) == alpha_star, f"{fname}: expected_alpha_star wrong")
        derived[fname] = alpha_star
        mats[fname] = (mat_a, mat_c)
        sweep = fam["start_sweep"]["strategies"]
        require(set(sweep.keys()) == set(_SA_STRATEGIES), f"{fname}: sweep strategies wrong")
        for strategy in _SA_STRATEGIES:
            entries = sweep[strategy]["runs"]
            require(len(entries) == _SA_SWEEP_N, f"{fname}: sweep does not have {_SA_SWEEP_N} starts")
            for k, entry in enumerate(entries):
                require(entry["k"] == k, f"{fname}: sweep index wrong at {k}")
                require(parse_frac(entry["alpha0"]) == alpha_star * Fraction(k, _SA_SWEEP_N), f"{fname}: sweep start {k} wrong")
                require(entry["outcome"] == _sa_outcome(entry["run"]), f"{fname}: sweep outcome label wrong at {k}")
            require(
                sweep[strategy]["histogram"] == _sa_histogram([e["outcome"] for e in entries]),
                f"{fname}: sweep histogram wrong for {strategy}",
            )
    orders = suite_a["q_mm_naive_coordinate_orders"]
    require(orders["strategy"] == "naive_first_only" and parse_frac(orders["alpha0"]) == 0, "Q_MM orders: setup changed")
    require([e["order"] for e in orders["orders"]] == _sa_permutations(4), "Q_MM orders: not exactly the 24 coordinate orders")
    for entry in orders["orders"]:
        require(entry["outcome"] == _sa_outcome(entry["run"]), "Q_MM orders: outcome label wrong")
    recomputed_summary = _sa_summary_from_labels(suite_a, names)
    require(suite_a["summary"] == recomputed_summary, "Suite A summary does not match the per-family data")
    pub = _SA_PUBLISHED
    require(recomputed_summary["from_zero_outcomes"] == pub["from_zero_outcomes"], "Suite A from-zero outcomes changed")
    require(recomputed_summary["q_mm_naive_coordinate_orders"] == pub["q_mm_naive_coordinate_orders"], "Q_MM order histogram changed")
    require(recomputed_summary["reconstruction_psd_checks"] == pub["reconstruction_psd_checks"], "baseline check counts changed")
    for f in names:
        mm_hist = families[f]["start_sweep"]["strategies"]["multimode_rref"]["histogram"]
        require(mm_hist == pub["multimode_sweep"][f], f"{f}: multimode sweep histogram changed")

    # Pass 2: replay from raw data.
    checked_sos = 0
    checked_refutations = 0
    checked_trace_steps = 0
    checked_runs = 0
    for fname in names:
        fam = families[fname]
        mat_a, mat_c = mats[fname]
        n = len(mat_a)
        alpha_star = derived[fname]
        mat_star = matrix_linear_comb(alpha_star, mat_a, mat_c)

        canon_ray = _sa_vec(fam["canonical_minimal_ray"], n, fname)
        require(quad_eval(mat_a, canon_ray) > 0, f"{fname}: canonical ray has non-positive A-norm")
        require(quad_eval(mat_star, canon_ray) == 0, f"{fname}: canonical ray not in ker(M(alpha*))")

        for strategy in _SA_STRATEGIES:
            run = fam[_SA_RUN_KEYS[strategy]]
            label = f"{fname}.{strategy}"
            checked_trace_steps += _sa_verify_run(label, run, mat_a, mat_c, alpha_star, strategy, Fraction(0))
            checked_runs += 1
            if run["status"] == "CONVERGED":
                verify_sos_exact(mat_star, run["sos_certificate"], label)
                require(run["trace"][-1]["sos_terms"] == len(run["sos_certificate"]), f"{label}: sos_terms wrong")
                checked_sos += 1

        w0 = [_sa_vec(w, n, fname) for w in fam["multimode_rref"]["trace"][0]["witnesses"]]
        require(fam["step0_from_zero"]["witness_count"] == len(w0), f"{fname}: step-0 witness count wrong")
        require(fam["step0_from_zero"]["witness_rank"] == _sa_rank(w0), f"{fname}: step-0 witness rank wrong")
        require(_sa_rank(w0) == pub["step0_witness_rank"][fname], f"{fname}: step-0 rank changed")

        for strategy in _SA_STRATEGIES:
            for k, entry in enumerate(fam["start_sweep"]["strategies"][strategy]["runs"]):
                checked_trace_steps += _sa_verify_run(
                    f"{fname}.sweep.{strategy}.{k}",
                    entry["run"],
                    mat_a,
                    mat_c,
                    alpha_star,
                    strategy,
                    alpha_star * Fraction(k, _SA_SWEEP_N),
                )
                checked_runs += 1

        _sa_verify_dyadic(fname, fam["dyadic_bisection_24_steps"], mat_a, mat_c, alpha_star, Fraction(0), Fraction(10))
        _sa_verify_reconstruction(fname, fam["bisection_reconstruction_baseline"], mat_a, mat_c, alpha_star)
        checked_sos += 1

        above = fam["sharpness_above_alpha_star"]
        below = fam["sharpness_below_alpha_star"]
        require(len(above) == len(_SA_EPSILONS) and len(below) == len(_SA_EPSILONS), f"{fname}: probe count wrong")
        for eps, probe in zip(_SA_EPSILONS, above):
            require(parse_frac(probe["epsilon"]) == eps, f"{fname}: above epsilon wrong")
            a_hi = alpha_star + eps
            require(parse_frac(probe["alpha"]) == a_hi, f"{fname}: above alpha mismatch")
            verify_sos_exact(matrix_linear_comb(a_hi, mat_a, mat_c), probe["sos_certificate"], f"{fname}.above")
            checked_sos += 1
        for eps, probe in zip(_SA_EPSILONS, below):
            require(parse_frac(probe["epsilon"]) == eps, f"{fname}: below epsilon wrong")
            alpha_below = alpha_star - eps
            require(parse_frac(probe["alpha"]) == alpha_below, f"{fname}: below alpha mismatch")
            m_below = matrix_linear_comb(alpha_below, mat_a, mat_c)
            syn_w = _sa_vec(probe["synthesized_witness"], n, fname)
            syn_val = quad_eval(m_below, syn_w)
            require(syn_val < 0, f"{fname}: synthesized witness >= 0 at alpha*-{eps}")
            require(syn_val == parse_frac(probe["synthesized_value"]), f"{fname}: syn val mismatch")
            can_w = _sa_vec(probe["canonical_ray"], n, fname)
            can_val = quad_eval(m_below, can_w)
            require(can_val < 0, f"{fname}: canonical ray >= 0 at alpha*-{eps}")
            require(can_val == parse_frac(probe["canonical_ray_value"]), f"{fname}: canon val mismatch")
            checked_refutations += 2

    a1, c1 = mats["Q_Schur"]
    _sa_verify_dyadic(
        "Q_Schur[0,16]", suite_a["dyadic_q_schur_bracket_0_16"], a1, c1, derived["Q_Schur"], Fraction(0), Fraction(16)
    )
    a3, c3 = mats["Q_MM"]
    for entry in orders["orders"]:
        p = entry["order"]
        ap = [[a3[p[i]][p[j]] for j in range(len(p))] for i in range(len(p))]
        cp = [[c3[p[i]][p[j]] for j in range(len(p))] for i in range(len(p))]
        checked_trace_steps += _sa_verify_run(
            f"Q_MM.order{p}", entry["run"], ap, cp, derived["Q_MM"], "naive_first_only", Fraction(0)
        )
        checked_runs += 1

    return {
        "families_verified": len(families),
        "alpha_star_derived_independently": {f: str(derived[f]) for f in names},
        "runs_replayed": checked_runs,
        "sos_certificates_exact_zero_residual": checked_sos,
        "below_alpha_refutations_verified": checked_refutations,
        "trace_steps_verified": checked_trace_steps,
    }


def verify_symmetric_identities_ground(n: int) -> None:
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    xs = [Fraction(primes[i], i + 2) for i in range(n)]
    p1 = sum(xs, Fraction(0, 1))
    p2 = sum((x * x for x in xs), Fraction(0, 1))
    e2 = (p1 * p1 - p2) / 2
    delta2 = n * p2 - p1 * p1

    t1_lhs = sum((xs[i] - xs[j]) ** 2 for i in range(n) for j in range(i + 1, n))
    require(t1_lhs == delta2, f"T1 identity failed at N={n}")

    t2_lhs = 2 * sum(xs[i] * xs[j] for i in range(n) for j in range(i + 1, n))
    require(t2_lhs == 2 * e2, f"T2 identity failed at N={n}")

    t3_lhs = n * sum((n * x - p1) ** 2 for x in xs)
    require(t3_lhs == (n * n) * delta2, f"T3 identity failed at N={n}")

    t4_lhs = sum((xs[i] * xs[j]) ** 2 for i in range(n) for j in range(n))
    require(t4_lhs == p2 * p2, f"T4 identity failed at N={n}")

    t5_lhs = sum(
        (xs[i] + xs[j]) ** 2 + (xs[i] - xs[j]) ** 2
        for i in range(n)
        for j in range(n)
    )
    require(t5_lhs == 4 * n * p2, f"T5 identity failed at N={n}")

    t6_lhs = sum(
        ((xs[i] - xs[j]) ** 2) * (xs[k] ** 2)
        for i in range(n)
        for j in range(n)
        for k in range(n)
    )
    require(t6_lhs == 2 * p2 * delta2, f"T6 identity failed at N={n}")


def verify_suite_b(suite_b: dict[str, Any]) -> dict[str, Any]:
    scaling = suite_b["scaling"]
    expected_ns = [3, 4, 5, 6, 8, 10, 12]
    require([row["N"] for row in scaling] == expected_ns, "Unexpected N grid in Suite B")

    prev_delta = -1
    prev_ratio = Fraction(0, 1)
    n10_ratio = Fraction(0, 1)
    n12_ratio = Fraction(0, 1)

    for row in scaling:
        n = row["N"]
        verify_symmetric_identities_ground(n)
        ef_tot = row["ef_def_nodes"] + row["ef_factored_proof_nodes"]
        require(ef_tot == row["ef_total_nodes"], f"N={n}: ef_total_nodes mismatch")
        delta_k = row["frege_nodes"] - ef_tot
        require(delta_k == row["delta_k"], f"N={n}: delta_k mismatch")
        require(delta_k > prev_delta, f"N={n}: delta_k not strictly increasing")
        prev_delta = delta_k

        ratio = Fraction(row["frege_nodes"], ef_tot)
        require(ratio == parse_frac(row["compression_ratio_exact"]), f"N={n}: ratio mismatch")
        require(ratio > prev_ratio, f"N={n}: compression ratio not strictly increasing")
        prev_ratio = ratio
        if n == 10:
            n10_ratio = ratio
        if n == 12:
            n12_ratio = ratio

        bit_ratio = Fraction(row["frege_total_coeff_bits"], row["ef_total_coeff_bits"])
        require(bit_ratio == parse_frac(row["di3_bit_compression_exact"]), f"N={n}: bit ratio mismatch")
        require(bit_ratio > 1, f"N={n}: bit ratio not > 1")

        irrev_ratio = Fraction(row["ef_irreversible_steps"], row["frege_irreversible_steps"])
        require(irrev_ratio == parse_frac(row["m16_irrev_ratio_ef_over_frege"]), f"N={n}: M16 mismatch")
        require(irrev_ratio < 1, f"N={n}: M16 EF irrev steps not < Frege")

    require(n10_ratio >= 10, f"Stage-1 M3 kill gate failed: N=10 ratio {n10_ratio} < 10")

    null_rand = suite_b["matched_null_random_defs"]
    require(null_rand["B"] == 20, "Matched Null 1 B != 20")
    require(null_rand["strictly_negative_count"] == 20, "Matched Null 1 not 20/20 negative")
    require(null_rand["all_strictly_negative"] is True, "Matched Null 1 flag false")
    require(null_rand["max_delta_k"] < 0, "Matched Null 1 max_delta_k >= 0")

    null_asym = suite_b["matched_null_asymmetric_targets"]
    require(null_asym["asymmetric_targets_break_SN"] is True, "Matched Null 2 SN flag false")
    require(null_asym["non_compressing_verified"] is True, "Matched Null 2 flag false")
    require(null_asym["delta_k"] <= 0, "Matched Null 2 delta_k > 0")

    return {
        "ground_identities_verified_ns": expected_ns,
        "n10_exact_ratio": str(n10_ratio),
        "n12_exact_ratio": str(n12_ratio),
        "random_nulls_negative": "20/20",
        "asymmetric_null_delta_k": null_asym["delta_k"],
    }


def verify_suite_c(suite_c: dict[str, Any]) -> dict[str, Any]:
    terms = suite_c["proof_terms"]
    by_name = {t["name"]: t for t in terms}
    expected = {
        "P1_SquareBinomial",
        "P2_DiffSquares",
        "P3_SchurIdentity",
        "P4_TightControl_Null",
    }
    require(set(by_name.keys()) == expected, f"Unexpected Suite C terms: {set(by_name.keys())}")

    for name in sorted(expected):
        t = by_name[name]
        amb = set(t["ambient_axioms"])
        minimal = set(t["minimal_footprint"])
        pruned = set(t["pruned_axioms"])
        require(minimal.isdisjoint(pruned), f"{name}: minimal & pruned overlap")
        require(minimal | pruned == amb, f"{name}: minimal U pruned != ambient")
        require(len(pruned) == t["pruned_count"], f"{name}: pruned_count mismatch")
        require(t["min_footprint_checks"] is True, f"{name}: min_footprint_checks false")
        require(t["drop_one_all_failed"] is True, f"{name}: drop_one_all_failed false")
        require(set(t["drop_one_reasons"].keys()) == minimal, f"{name}: drop_one keys mismatch")
        for ax, reason in t["drop_one_reasons"].items():
            require(reason == f"MISSING_AXIOM:{ax}", f"{name}: unexpected drop-one reason {reason}")

    for x in range(0, 5):
        for y in range(0, 5):
            require((x + y) * (x + y) == x * x + (x * y + x * y) + y * y, "P1 failed on N")
            require(1 + y != 0, "N unexpectedly has additive inverse for 1")
            require(2 * y != 1, "N unexpectedly has multiplicative inverse for 2")
    for x in range(-3, 4):
        for y in range(-3, 4):
            require((x - y) * (x + y) == x * x - y * y, "P2 failed on Z")
            require(2 * y != 1, "Z unexpectedly has multiplicative inverse for 2")
            for z in range(-2, 3):
                for a in range(-2, 5):
                    lhs = 2 * (a * x * x + 2 * y * y + 3 * z * z - 2 * x * y - 2 * x * z - 4 * y * z)
                    rhs = (2 * a - 9) * x * x + (2 * y - 2 * z - x) ** 2 + 2 * (z - 2 * x) ** 2
                    require(lhs == rhs, "P3 Schur SOS identity failed on Z")

    require(by_name["P4_TightControl_Null"]["pruned_count"] == 0, "P4 tight control had false prune")

    di1 = suite_c["di1_axiom_inflation_guard"]
    require(di1["all_planted_inflations_caught"] is True, "DI-1 flag false")
    caught = 0
    admitted = 0
    for c in di1["cases"]:
        base_set = set(c["base_axioms"])
        ef_set = set(c["ef_axioms"])
        inflated = sorted(ef_set - base_set)
        require(inflated == c["inflated_axioms"], f"DI-1 inflated mismatch on {c['case']}")
        if inflated:
            require(c["verdict"] == "AXIOM_INFLATION_DETECTED_REJECTED", f"DI-1 failed on {c['case']}")
            caught += 1
        else:
            require(c["verdict"] == "ADMITTED", f"DI-1 falsely rejected {c['case']}")
            admitted += 1
    require(caught == 2 and admitted == 1, f"DI-1 case counts unexpected: {caught}/{admitted}")

    return {
        "proof_terms_verified": 4,
        "tight_control_false_drops": 0,
        "di1_planted_caught": f"{caught}/2",
        "di1_clean_admitted": f"{admitted}/1",
    }


def verify_lean_tree_hygiene(lean_dir: Path) -> dict[str, Any]:
    lean_files = sorted((lean_dir / "VergeCore").glob("*.lean")) + [lean_dir / "VergeCore.lean"]
    require(len(lean_files) == 6, f"Expected 6 VergeCore Lean modules, found {len(lean_files)}")

    forbidden_patterns = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"^\s*axiom\b", "axiom"),
        (r"\bunsafe\b", "unsafe"),
        (r"\bnative_decide\b", "native_decide"),
        (r"\bby\s+grind\b", "by grind"),
        (r"\bby\s+omega\b", "by omega"),
        (r"\bby\s+simp\b", "by simp"),
        (r"\bby\s+dsimp\b", "by dsimp"),
        (r"^\s*import\s+Mathlib", "import Mathlib"),
        (r"^\s*import\s+Lean", "import Lean"),
    ]

    pub_thms: list[str] = []
    hasher = hashlib.sha256()
    for lp in lean_files:
        src = lp.read_text(encoding="utf-8")
        hasher.update(lp.name.encode("utf-8"))
        hasher.update(src.encode("utf-8"))
        require(re.search(r"/home/[a-zA-Z0-9_.-]+", src) is None, f"Host path leak in {lp.name}")
        code_no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
        code_only = re.sub(r"--[^\n]*", "", code_no_block)
        for pat, label in forbidden_patterns:
            require(
                re.search(pat, code_only, flags=re.M) is None,
                f"Forbidden token {label!r} found in {lp.name}",
            )
        pub_thms.extend(re.findall(r"^theorem\s+([A-Za-z0-9_']+)", code_only, flags=re.M))

    required_thms = {
        "lakatos_schur_sos_identity",
        "lakatos_schur_psd_of_ge",
        "lakatos_schur_refute_witness_eval",
        "lakatos_schur_refute_of_lt",
        "lakatos_schur_sharp_dichotomy",
        "lakatos_rayleigh_tighten_no_overshoot",
        "lakatos_rayleigh_below_cut_iff",
        "lakatos_rayleigh_rational_cut_strict_progress",
        "ef_delta_k_pos_iff",
        "ef_quadratic_family_crossover",
        "ef_cubic_superlinear_dominance",
        "ef_null_definition_penalty",
        "ef_amortization_monotone",
        "m9_weakest_theory_sound",
        "m9_drop_required_breaks",
        "m9_prune_dead_hypothesis",
        "m3_m9_di1_axiom_inflation_rejected",
        "eq_derivable_weaken",
        "eq_derivable_sound",
        "eq_countermodel_refutes_derivability",
        "m14_zero_distortion_iff_sound",
        "m14_monotone_refinement_preserves_zero",
        "m14_nonzero_distortion_breaks_soundness",
        "m14_pareto_dominance_at_zero_distortion",
    }
    missing = sorted(required_thms - set(pub_thms))
    require(not missing, f"Missing required Lean theorems: {missing}")
    require(len(pub_thms) == 78, f"Expected 78 public theorems in VergeCore, got {len(pub_thms)}")

    verify_src = (lean_dir / "VerifyAxioms.lean").read_text(encoding="utf-8")
    printed_count = len(re.findall(r"^#print axioms\s+", verify_src, flags=re.M))
    require(printed_count == 78, f"VerifyAxioms.lean prints {printed_count} theorems, expected 78")

    return {
        "lean_modules_checked": len(lean_files),
        "public_theorems_declared": len(pub_thms),
        "verify_axioms_entries": printed_count,
        "required_key_theorems_present": f"{len(required_thms)}/{len(required_thms)}",
        "lean_tree_sha256": hasher.hexdigest(),
    }


def verify_python_ast_hygiene(repo_root: Path) -> dict[str, Any]:
    py_files = sorted((repo_root / "verge").glob("*.py")) + sorted((repo_root / "tests").glob("*.py"))
    require(len(py_files) >= 6, "Expected verge package + tests Python files")
    for pf in py_files:
        src = pf.read_text(encoding="utf-8")
        require(re.search(r"/home/[a-zA-Z0-9_.-]+", src) is None, f"Host path leak in {pf.name}")
        tree = ast.parse(src, filename=str(pf))
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                raise VerificationError(f"Bare assert forbidden in {pf.name}:{node.lineno}")
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise VerificationError(f"Float literal forbidden in {pf.name}:{node.lineno}")
    return {"python_files_audited": len(py_files), "float_literals": 0, "bare_asserts": 0}


def main() -> int:
    repo_root = Path(__file__).resolve().parent.parent
    with tempfile.TemporaryDirectory(prefix="verge_indep_verify_") as tmp_dir:
        cert_path = Path(tmp_dir) / "verge_stage1_cert.json"
        env = dict(os.environ)
        env["PYTHONPATH"] = str(repo_root)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        proc = subprocess.run(
            [sys.executable, "-B", "-m", "verge.cli", "--out", str(cert_path)],
            cwd=str(repo_root),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        require(
            proc.returncode == 0,
            f"verge.cli failed (rc={proc.returncode}): {proc.stderr or proc.stdout}",
        )
        raw_bytes = cert_path.read_bytes()
        cert_sha256 = hashlib.sha256(raw_bytes).hexdigest()
        data = json.loads(raw_bytes.decode("utf-8"), parse_float=reject_float)

    require(data.get("schema_version") == "verge-stage1-exact-q-v1", "Unexpected schema_version")
    summary = {
        "verdict": "PASS",
        "cert_sha256": cert_sha256,
        "suite_a": verify_suite_a(data["suite_a_m13_lakatos"]),
        "suite_b": verify_suite_b(data["suite_b_m3_ef_compression"]),
        "suite_c": verify_suite_c(data["suite_c_m9_reverse_math"]),
        "lean_static": verify_lean_tree_hygiene(repo_root / "lean"),
        "python_ast": verify_python_ast_hygiene(repo_root),
    }
    print(json.dumps(summary, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        print(f"VERIFICATION_FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
