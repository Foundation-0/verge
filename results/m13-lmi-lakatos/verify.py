#!/usr/bin/env python3
"""Independent checker for results/m13-lmi-lakatos/certificate.json.

Part A (imports nothing from the `verge` package): re-checks every certificate in the committed
JSON from the JSON alone, in exact rational arithmetic with its own linear algebra, its own
Sturm sequences and its own determinant polynomials.
Part B: negative controls. Each feeds Part A a tampered certificate and requires rejection
with the expected error code. They exercise part of the gates of Part A, not all of them;
PROOF.md section 5 gives the measured number of gates whose removal a control notices.
Part C: regenerates the certificate with `python3 -m verge.lmi_lakatos` in a subprocess and
compares it byte for byte with the committed file (skip with --skip-regeneration).

Prints one JSON object and exits 0, or prints VERIFICATION_FAILED and exits 1.
"""

from __future__ import annotations

import copy
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
CERT_PATH = HERE / "certificate.json"


class VerificationError(RuntimeError):
    """Raised on any verification failure (never stripped under python -O)."""


def require(cond: bool, code: str, detail: str = "") -> None:
    if not cond:
        raise VerificationError(f"{code}: {detail}" if detail else code)


def reject_float(raw: str) -> Any:
    raise VerificationError(f"FLOAT_TOKEN: {raw}")


def F(val: Any) -> Fraction:
    if isinstance(val, int) and not isinstance(val, bool):
        return Fraction(val, 1)
    if isinstance(val, str):
        if "." in val or "e" in val or "E" in val:
            raise VerificationError(f"NON_EXACT_RATIONAL: {val}")
        return Fraction(val)
    raise VerificationError(f"BAD_RATIONAL: {val!r}")


def bits(q: Fraction) -> int:
    return q.numerator.bit_length() + q.denominator.bit_length()


def vec(v: list) -> list[Fraction]:
    return [F(x) for x in v]


def int_vec(v: list, label: str) -> list[Fraction]:
    out = vec(v)
    require(all(x.denominator == 1 for x in out), "WITNESS_NOT_INTEGER", label)
    require(any(x != 0 for x in out), "WITNESS_ZERO", label)
    return out


def int_poly(coeffs: list, label: str) -> list[int]:
    """Integer coefficient list; a non-integer entry is rejected, never rounded."""
    out = vec(coeffs)
    require(all(x.denominator == 1 for x in out), "POLYNOMIAL_NOT_INTEGER", label)
    return [x.numerator for x in out]


def mat(m: list, label: str) -> list[list[Fraction]]:
    rows = [[F(x) for x in row] for row in m]
    n = len(rows)
    require(n > 0, "MATRIX_EMPTY", label)
    for r in rows:
        require(len(r) == n, "MATRIX_NOT_SQUARE", label)
    for i in range(n):
        for j in range(i):
            require(rows[i][j] == rows[j][i], "MATRIX_NOT_SYMMETRIC", label)
    return rows


def quad(m: list[list[Fraction]], v: list[Fraction]) -> Fraction:
    require(len(v) == len(m), "DIMENSION", "vector against matrix")
    total = Fraction(0)
    for i in range(len(m)):
        dot = Fraction(0)
        for j in range(len(m)):
            dot += m[i][j] * v[j]
        total += v[i] * dot
    return total


def mat_vec(m: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    return [sum((m[i][j] * v[j] for j in range(len(v))), Fraction(0)) for i in range(len(m))]


def combo(alpha, A, C, lam, Ns):
    n = len(A)
    require(len(lam) == len(Ns), "DIMENSION", "lam against N")
    out = [[alpha * A[i][j] + C[i][j] for j in range(n)] for i in range(n)]
    for lk, Nk in zip(lam, Ns):
        for i in range(n):
            for j in range(n):
                out[i][j] += lk * Nk[i][j]
    return out


def check_sos(target: list[list[Fraction]], terms: list, label: str) -> None:
    """sum_k weight_k * ell_k ell_k^T == target entrywise, with every weight > 0."""
    n = len(target)
    rebuilt = [[Fraction(0)] * n for _ in range(n)]
    for idx, term in enumerate(terms):
        w = F(term["weight"])
        require(w > 0, "SOS_WEIGHT_NONPOSITIVE", f"{label} term {idx}")
        ell = vec(term["linear_form"])
        require(len(ell) == n, "DIMENSION", f"{label} linear form {idx}")
        for i in range(n):
            for j in range(n):
                rebuilt[i][j] += w * ell[i] * ell[j]
    for i in range(n):
        for j in range(n):
            require(rebuilt[i][j] == target[i][j], "SOS_RESIDUAL", f"{label} at ({i},{j})")


def determinant(m: list[list[Fraction]]) -> Fraction:
    a = [row[:] for row in m]
    n = len(a)
    det = Fraction(1)
    for k in range(n):
        piv = next((r for r in range(k, n) if a[r][k] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != k:
            a[k], a[piv] = a[piv], a[k]
            det = -det
        det *= a[k][k]
        for r in range(k + 1, n):
            fac = a[r][k] / a[k][k]
            if fac != 0:
                for c in range(k, n):
                    a[r][c] -= fac * a[k][c]
    return det


def rank(rows: list[list[Fraction]]) -> int:
    a = [row[:] for row in rows]
    r = 0
    ncols = len(a[0]) if a else 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(a)) if a[i][c] != 0), None)
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        for i in range(len(a)):
            if i != r and a[i][c] != 0:
                fac = a[i][c] / a[r][c]
                a[i] = [x - fac * y for x, y in zip(a[i], a[r])]
        r += 1
    return r


# ---------------------------------------------------------------------------------------
# Own polynomial tools: integer coefficient lists in ascending degree
# ---------------------------------------------------------------------------------------


def p_trim(p: list) -> list:
    q = list(p)
    while q and q[-1] == 0:
        q.pop()
    return q


def p_primitive(p: list[Fraction]) -> list[int]:
    """Primitive integer multiple with positive leading coefficient."""
    q = p_trim([Fraction(c) for c in p])
    require(len(q) > 0, "ZERO_POLYNOMIAL")
    den = 1
    for c in q:
        den = den * c.denominator // _gcd(den, c.denominator)
    ints = [int(c * den) for c in q]
    g = 0
    for z in ints:
        g = _gcd(g, abs(z))
    ints = [z // g for z in ints]
    return ints if ints[-1] > 0 else [-z for z in ints]


def _gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return abs(a)


def p_eval_sign(ints: list[int], x: Fraction) -> int:
    num, den = x.numerator, x.denominator
    acc = 0
    for k, c in enumerate(reversed(ints)):
        acc = acc * num + c * den**k
    return (acc > 0) - (acc < 0)


def p_rem_frac(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    r = [Fraction(c) for c in a]
    b = [Fraction(c) for c in b]
    while len(r) >= len(b):
        fac = r[-1] / b[-1]
        shift = len(r) - len(b)
        for i, c in enumerate(b):
            r[i + shift] -= fac * c
        r = p_trim(r)
    return r


def p_div_exact(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    r = [Fraction(c) for c in a]
    b = [Fraction(c) for c in b]
    q = [Fraction(0)] * max(len(r) - len(b) + 1, 1)
    while len(r) >= len(b):
        fac = r[-1] / b[-1]
        shift = len(r) - len(b)
        q[shift] = fac
        for i, c in enumerate(b):
            r[i + shift] -= fac * c
        r = p_trim(r)
    require(not r, "INEXACT_DIVISION")
    return q


def p_deriv(p: list) -> list:
    return [k * c for k, c in enumerate(p)][1:]


def p_squarefree(p: list) -> list[int]:
    a = p_trim([Fraction(c) for c in p])
    require(len(a) > 0, "ZERO_POLYNOMIAL")
    b = p_trim(p_deriv(a))
    x, y = a, b
    while y:
        x, y = y, p_rem_frac(x, y)
    return p_primitive(p_div_exact(a, x))


def sturm_chain(sf: list[int]) -> list[list[int]]:
    """Sturm chain of a square-free integer polynomial; every member is rescaled by a positive
    rational, which leaves the sign variations unchanged."""
    chain = [list(sf)]
    d = p_trim(p_deriv(sf))
    if not d:
        return chain
    chain.append(_positive_primitive(d))
    while True:
        rem = p_rem_frac(chain[-2], chain[-1])
        if not rem:
            return chain
        chain.append(_positive_primitive([-c for c in rem]))


def _positive_primitive(p: list) -> list[int]:
    q = [Fraction(c) for c in p]
    den = 1
    for c in q:
        den = den * c.denominator // _gcd(den, c.denominator)
    ints = [int(c * den) for c in q]
    g = 0
    for z in ints:
        g = _gcd(g, abs(z))
    return [z // g for z in ints]


def variations(chain: list[list[int]], x: Fraction) -> int:
    signs = [s for s in (p_eval_sign(q, x) for q in chain) if s != 0]
    return sum(1 for i in range(1, len(signs)) if signs[i] != signs[i - 1])


def roots_in(chain: list[list[int]], lo: Fraction, hi: Fraction) -> int:
    """Distinct real roots in the half-open interval (lo, hi] (Sturm's theorem)."""
    return variations(chain, lo) - variations(chain, hi)


def rational_roots_in(sf: list[int], lo: Fraction, hi: Fraction) -> list[Fraction]:
    """All rational roots of the square-free integer polynomial sf in the closed [lo, hi].

    A rational root is k/L with L the leading coefficient (rational root theorem), so every
    root is isolated by Sturm bisection until its interval (a, b] holds at most one k/L.
    """
    lead = abs(sf[-1])
    chain = sturm_chain(sf)
    found = []
    if p_eval_sign(sf, lo) == 0:
        found.append(lo)
    stack = [(lo, hi)]
    while stack:
        a, b = stack.pop()
        k = roots_in(chain, a, b)
        if k == 0:
            continue
        ka = (a * lead).numerator // (a * lead).denominator
        kb = (b * lead).numerator // (b * lead).denominator
        if k == 1 and kb - ka <= 1:
            if kb - ka == 1:
                cand = Fraction(kb, lead)
                if p_eval_sign(sf, cand) == 0:
                    found.append(cand)
            continue
        mid = (a + b) / 2
        stack.append((a, mid))
        stack.append((mid, b))
    return sorted(set(found))


def root_bound(ints: list[int]) -> Fraction:
    worst = max((abs(Fraction(c, ints[-1])) for c in ints[:-1]), default=Fraction(0))
    return Fraction(2 + worst.numerator // worst.denominator)


def interpolate(xs: list[Fraction], ys: list[Fraction]) -> list[Fraction]:
    """Coefficients of the polynomial of degree < len(xs) through the points (Vandermonde solve)."""
    n = len(xs)
    aug = [[x**k for k in range(n)] + [y] for x, y in zip(xs, ys)]
    for c in range(n):
        piv = next(r for r in range(c, n) if aug[r][c] != 0)
        aug[c], aug[piv] = aug[piv], aug[c]
        inv = 1 / aug[c][c]
        aug[c] = [v * inv for v in aug[c]]
        for r in range(n):
            if r != c and aug[r][c] != 0:
                fac = aug[r][c]
                aug[r] = [v - fac * w for v, w in zip(aug[r], aug[c])]
    return [aug[r][n] for r in range(n)]


def pencil_det_poly(A: list[list[Fraction]], C: list[list[Fraction]]) -> list[Fraction]:
    n = len(A)
    xs = [Fraction(k) for k in range(-(n // 2), n - n // 2 + 1)]
    ys = [determinant([[x * A[i][j] + C[i][j] for j in range(n)] for i in range(n)]) for x in xs]
    return p_trim(interpolate(xs, ys))


def is_simplest_between(x: Fraction, lo: Fraction, hi: Fraction) -> bool:
    """x is the minimum-denominator rational of the open interval (lo, hi) (smallest absolute
    value among integers), decided through the two Stern-Brocot parents of x."""
    if not lo < x < hi:
        return False
    p, q = x.numerator, x.denominator
    if q == 1:
        if p == 0:
            return True
        return p - 1 <= lo if p > 0 else p + 1 >= hi
    # left parent l/m: p*m - q*l = 1 with 0 < m < q; right parent (p - l)/(q - m)
    m = pow(p, -1, q)
    left = Fraction((p * m - 1) // q, m)
    right = Fraction(p - left.numerator, q - m)
    return left <= lo and right >= hi


# ---------------------------------------------------------------------------------------
# Certificate checks
# ---------------------------------------------------------------------------------------


def check_univariate(section: dict) -> dict:
    cases = section["rational_root_cases"]
    roots_checked = 0
    for name, case in sorted(cases.items()):
        ints = int_poly(case["polynomial"], name)
        require(ints[-1] != 0, "LEADING_ZERO", name)
        require(
            case["max_coefficient_bits"] == max(abs(z).bit_length() for z in ints),
            "BITS_MISMATCH",
            name,
        )
        claimed = [F(r) for r in case["rational_roots"]]
        for r in claimed:
            require(p_eval_sign(ints, r) == 0, "ROOT_NOT_ROOT", f"{name}: {r}")
            roots_checked += 1
        sf = p_squarefree(ints)
        bound = root_bound(sf)
        own = rational_roots_in(sf, -bound, bound)
        require(own == sorted(claimed), "ROOT_SET", name)
        chain = sturm_chain(sf)
        total = roots_in(chain, -bound, bound)
        require(total == case["distinct_real_roots"], "REAL_ROOT_COUNT", name)
        intervals = [(F(a), F(b)) for a, b in case["isolating_intervals"]]
        require(len(intervals) == total, "ISOLATION_COUNT", name)
        prev = None
        for a, b in intervals:
            require(prev is None or prev <= a, "ISOLATION_ORDER", name)
            if a == b:
                require(p_eval_sign(sf, a) == 0, "ISOLATION_POINT", name)
            else:
                require(b - a <= Fraction(1, 1000), "ISOLATION_WIDTH", name)
                require(roots_in(chain, a, b) == 1, "ISOLATION_COUNT", name)
                require(p_eval_sign(sf, a) * p_eval_sign(sf, b) < 0, "ISOLATION_SIGN", name)
            prev = b
    for case in section["simplest_rational_cases"]:
        require(
            is_simplest_between(F(case["simplest"]), F(case["lo"]), F(case["hi"])),
            "NOT_SIMPLEST",
            f"{case['simplest']} in ({case['lo']}, {case['hi']})",
        )
    return {
        "rational_root_cases": len(cases),
        "rational_roots_verified": roots_checked,
        "largest_coefficient_bits": max(c["max_coefficient_bits"] for c in cases.values()),
        "simplest_rational_cases": len(section["simplest_rational_cases"]),
    }


def check_pencil(res: dict, label: str) -> str:
    A = mat(res["problem"]["A"], f"{label}.A")
    C = mat(res["problem"]["C"], f"{label}.C")
    n = len(A)
    require(len(C) == n, "DIMENSION", label)
    status = res["status"]

    def pencil(alpha: Fraction) -> list[list[Fraction]]:
        return [[alpha * A[i][j] + C[i][j] for j in range(n)] for i in range(n)]

    if status == "EXACT":
        alpha = F(res["alpha_star"])
        M = pencil(alpha)
        check_sos(M, res["sos_at_alpha_star"], f"{label}.sos_at_alpha_star")
        v = int_vec(res["kernel_vector"], label)
        require(quad(M, v) == 0, "KERNEL_VALUE", label)
        require(quad(A, v) > 0, "KERNEL_A_VALUE", label)
        require(quad(A, v) == F(res["kernel_vector_A_value"]), "VALUE_MISMATCH", label)
        require(res["alpha_star_bits"] == bits(alpha), "BITS_MISMATCH", label)
        if "expected_alpha_star" in res:
            require(alpha == F(res["expected_alpha_star"]), "EXPECTED_MISMATCH", label)
    elif status == "ENCLOSURE":
        lo, hi, width = F(res["lo"]), F(res["hi"]), F(res["width_requested"])
        require(lo < hi, "ENCLOSURE_ORDER", label)
        require(hi - lo <= width, "ENCLOSURE_WIDTH", label)
        v = int_vec(res["refuting_witness_at_lo"], label)
        value = quad(pencil(lo), v)
        require(value < 0, "WITNESS_NOT_NEGATIVE", label)
        require(value == F(res["witness_value_at_lo"]), "VALUE_MISMATCH", label)
        require(quad(A, v) >= 0, "WITNESS_A_NEGATIVE", label)
        require(quad(A, v) == F(res["witness_A_value"]), "VALUE_MISMATCH", label)
        check_sos(pencil(hi), res["sos_at_hi"], f"{label}.sos_at_hi")
        require(res["lo_bits"] == bits(lo) and res["hi_bits"] == bits(hi), "BITS_MISMATCH", label)
        alg = res["algebraic"]
        keep = alg["restricted_indices"]
        common = [int_vec(k, label) for k in alg["common_kernel_basis"]]
        for k in common:
            require(all(x == 0 for x in mat_vec(A, k)), "COMMON_KERNEL", f"{label}: A k != 0")
            require(all(x == 0 for x in mat_vec(C, k)), "COMMON_KERNEL", f"{label}: C k != 0")
        basis = [[Fraction(1 if i == j else 0) for i in range(n)] for j in keep] + common
        require(len(basis) == n and determinant(basis) != 0, "RESTRICTION_BASIS", label)
        AJ = [[A[i][j] for j in keep] for i in keep]
        CJ = [[C[i][j] for j in keep] for i in keep]
        det_poly = pencil_det_poly(AJ, CJ)
        require(len(det_poly) >= 2, "ALGEBRAIC_POLYNOMIAL", f"{label}: constant determinant")
        sf = p_squarefree(det_poly)
        require(sf == int_poly(alg["polynomial"], label), "ALGEBRAIC_POLYNOMIAL", label)
        require(alg["degree"] == len(sf) - 1, "ALGEBRAIC_POLYNOMIAL", f"{label}: degree")
        chain = sturm_chain(sf)
        require(roots_in(chain, lo, hi) == 1, "ALGEBRAIC_ISOLATION", label)
        require(alg["roots_in_enclosure"] == 1, "ALGEBRAIC_ISOLATION", label)
        iso_lo, iso_hi = (F(x) for x in alg["isolating_interval"])
        require(lo < iso_lo < iso_hi < hi, "ALGEBRAIC_ISOLATION", f"{label}: nesting")
        require(roots_in(chain, iso_lo, iso_hi) == 1, "ALGEBRAIC_ISOLATION", f"{label}: inner")
        require(not rational_roots_in(sf, lo, hi), "ALGEBRAIC_RATIONAL_ROOT", label)
        win_lo, win_lo_end = (F(x) for x in res["lo_window"])
        win_hi_start, win_hi = (F(x) for x in res["hi_window"])
        require(win_lo_end == iso_lo and win_hi_start == iso_hi, "WINDOW_MISMATCH", label)
        require(is_simplest_between(lo, win_lo, iso_lo), "NOT_SIMPLEST", f"{label}: lo")
        require(is_simplest_between(hi, iso_hi, win_hi), "NOT_SIMPLEST", f"{label}: hi")
        base = res["bisection_baseline"]
        b_lo, b_hi = F(base["lo"]), F(base["hi"])
        require(b_hi - b_lo <= width and roots_in(chain, b_lo, b_hi) == 1, "BASELINE", label)
        require(
            base["lo_bits"] == bits(b_lo) and base["hi_bits"] == bits(b_hi), "BITS_MISMATCH", label
        )
    elif status == "NEVER_PSD":
        v = int_vec(res["vector"], label)
        require(all(x == 0 for x in mat_vec(A, v)), "KER_A", label)
        if res["kind"] == "NEGATIVE_ON_KER_A":
            require(quad(C, v) < 0, "WITNESS_NOT_NEGATIVE", label)
            require(quad(C, v) == F(res["vector_C_value"]), "VALUE_MISMATCH", label)
        else:
            require(res["kind"] == "ISOTROPIC_KER_A_VECTOR", "UNKNOWN_KIND", label)
            Cv = mat_vec(C, v)
            require(quad(C, v) == 0, "ISOTROPIC_VALUE", label)
            require(any(x != 0 for x in Cv), "ISOTROPIC_IMAGE", label)
            require(Cv == vec(res["C_times_vector"]), "VALUE_MISMATCH", label)
    elif status == "PSD_FOR_ALL_ALPHA":
        require(all(x == 0 for row in A for x in row), "A_NOT_ZERO", label)
        check_sos(C, res["sos_of_C"], f"{label}.sos_of_C")
    elif status == "OUT_OF_SCOPE_A_NOT_PSD":
        v = int_vec(res["vector"], label)
        require(quad(A, v) < 0, "WITNESS_NOT_NEGATIVE", label)
        require(quad(A, v) == F(res["vector_A_value"]), "VALUE_MISMATCH", label)
    else:
        raise VerificationError(f"UNKNOWN_STATUS: {label}: {status}")
    return status


def check_dual(cert: dict, A, C, Ns, label: str) -> Fraction:
    """Unconditional lower bound: y_i > 0, integer v_i, sum y_i v_i^T A v_i = 1,
    sum y_i v_i^T N_k v_i = 0 for every k; returns -sum y_i v_i^T C v_i."""
    weights = [F(y) for y in cert["weights"]]
    witnesses = [int_vec(v, label) for v in cert["witnesses"]]
    require(len(weights) == len(witnesses) and len(weights) >= 1, "DUAL_SHAPE", label)
    for y in weights:
        require(y > 0, "DUAL_WEIGHT_NONPOSITIVE", label)
    total_a = sum((y * quad(A, v) for y, v in zip(weights, witnesses)), Fraction(0))
    require(total_a == 1, "DUAL_IDENTITY_A", label)
    for k, Nk in enumerate(Ns):
        total_n = sum((y * quad(Nk, v) for y, v in zip(weights, witnesses)), Fraction(0))
        require(total_n == 0, "DUAL_IDENTITY_N", f"{label}: k={k}")
    return -sum((y * quad(C, v) for y, v in zip(weights, witnesses)), Fraction(0))


def check_box_multipliers(cert: dict, A, C, Ns, params: dict, target_alpha: int, label: str):
    """Box-conditional certificate: sum_i y_i*(cut row i) + lower_mult - upper_mult equals
    target_alpha * e_alpha; returns sum_i y_i*rhs_i + lower_mult.lower - upper_mult.upper."""
    K = len(Ns)
    weights = [F(y) for y in cert["weights"]]
    witnesses = [int_vec(v, label) for v in cert["witnesses"]]
    require(len(weights) == len(witnesses), "DUAL_SHAPE", label)
    for y in weights:
        require(y > 0, "DUAL_WEIGHT_NONPOSITIVE", label)
    lower_mult = vec(cert["lower_mult"])
    upper_mult = vec(cert["upper_mult"])
    require(len(lower_mult) == K + 1 and len(upper_mult) == K + 1, "DUAL_SHAPE", label)
    require(all(x >= 0 for x in lower_mult + upper_mult), "BOX_MULTIPLIER_NEGATIVE", label)
    require(upper_mult[0] == 0, "BOX_MULTIPLIER_ON_FREE_SIDE", label)
    lower = [-F(params["alpha_box"])] + [-F(params["lam_box"])] * K
    upper = [None] + [F(params["lam_box"])] * K
    for j in range(K + 1):
        form = A if j == 0 else Ns[j - 1]
        acc = lower_mult[j] - upper_mult[j]
        acc += sum((y * quad(form, v) for y, v in zip(weights, witnesses)), Fraction(0))
        require(acc == (target_alpha if j == 0 else 0), "CONDITIONAL_IDENTITY", f"{label}: j={j}")
    value = -sum((y * quad(C, v) for y, v in zip(weights, witnesses)), Fraction(0))
    for j in range(K + 1):
        value += lower_mult[j] * lower[j]
        if upper_mult[j] != 0:
            value -= upper_mult[j] * upper[j]
    names = []
    if lower_mult[0] != 0:
        names.append("alpha_box")
    if any(x != 0 for x in lower_mult[1:] + upper_mult[1:]):
        names.append("lam_box")
    require(names and names == cert["box"], "BOX_NAMES", label)
    return value


def check_point(point: dict, A, C, Ns, label: str) -> tuple[Fraction, list[Fraction]]:
    alpha = F(point["alpha"])
    lam = vec(point["lam"])
    check_sos(combo(alpha, A, C, lam, Ns), point["sos"], f"{label}.sos")
    return alpha, lam


KNOWN_CAPS = ("max_rounds", "max_bits", "alpha_box", "lam_box", "face_rounds")


def check_caps(res: dict, label: str) -> list[str]:
    """Cap names and the record of sub-searches. The sub-searches carry no certificates, so
    only their shape and the naming rule are checked: an UNDECIDED sub-search names a cap, and
    for NOT_CONVERGED and the *_WITHIN_BOX statuses every cap of a sub-search is named in
    caps_fired."""
    caps = res["stats"]["caps_fired"]
    require(all(name in KNOWN_CAPS for name in caps), "CAP_UNKNOWN", f"{label}: {caps}")
    require(len(set(caps)) == len(caps), "CAP_REPEATED", label)
    for entry in res["stats"]["sub_searches"]:
        sub_caps = entry["caps_fired"]
        require(entry["search"] in ("recession", "face"), "SUB_SEARCH_KIND", label)
        require(entry["outcome"] in ("FOUND", "EXCLUDED", "UNDECIDED"), "SUB_SEARCH_OUTCOME", label)
        require(
            all(name in KNOWN_CAPS and name != "max_rounds" for name in sub_caps),
            "CAP_UNKNOWN",
            f"{label}: sub-search {sub_caps}",
        )
        require(entry["outcome"] != "UNDECIDED" or sub_caps, "CAP_NOT_NAMED", f"{label}: sub-search")
        if res["status"] in ("NOT_CONVERGED", "OPTIMAL_WITHIN_BOX", "ENCLOSURE_WITHIN_BOX"):
            for name in sub_caps:
                require(name in caps, "CAP_NOT_NAMED", f"{label}: sub-search cap {name}")
    return caps


def check_lmi(res: dict, params: dict, label: str) -> str:
    A = mat(res["problem"]["A"], f"{label}.A")
    C = mat(res["problem"]["C"], f"{label}.C")
    Ns = [mat(Nk, f"{label}.N[{k}]") for k, Nk in enumerate(res["problem"]["N"])]
    for Nk in Ns:
        require(len(Nk) == len(A), "DIMENSION", label)
    require(len(C) == len(A), "DIMENSION", label)
    status = res["status"]
    caps = check_caps(res, label)
    width = F(params["target_width"])
    lam_box = F(params["lam_box"])
    lower_value = None
    upper_alpha = None
    if "lower" in res:
        lower_value = check_dual(res["lower"], A, C, Ns, f"{label}.lower")
        require(lower_value == F(res["lower"]["value"]), "DUAL_VALUE", label)
    if "upper" in res:
        upper_alpha, upper_lam = check_point(res["upper"], A, C, Ns, f"{label}.upper")
    if lower_value is not None and upper_alpha is not None:
        require(lower_value <= upper_alpha, "BOUNDS_CROSSED", label)

    if status == "EXACT_PRIMAL_DUAL":
        alpha = F(res["alpha_star"])
        require(lower_value is not None and upper_alpha is not None, "MISSING_CERTIFICATE", label)
        require(upper_alpha == alpha, "PRIMAL_VALUE", label)
        require(lower_value == alpha, "DUAL_VALUE", label)
        G = combo(alpha, A, C, upper_lam, Ns)
        for v in res["lower"]["witnesses"]:
            require(quad(G, vec(v)) == 0, "COMPLEMENTARITY", label)
        require(caps == [], "CAP_ON_EXACT", label)
    elif status == "ENCLOSURE":
        require(lower_value is not None and upper_alpha is not None, "MISSING_CERTIFICATE", label)
        lo, hi = F(res["lo"]), F(res["hi"])
        require(lo < hi, "ENCLOSURE_ORDER", label)
        require(lo <= lower_value, "ENCLOSURE_LOWER_ABOVE_CERTIFICATE", label)
        require(hi == upper_alpha, "PRIMAL_VALUE", label)
        require(hi - lo <= width, "ENCLOSURE_WIDTH", label)
        require(caps == [], "CAP_ON_ENCLOSURE", label)
    elif status == "NOT_CONVERGED":
        require(len(caps) >= 1, "CAP_NOT_NAMED", label)
    elif status == "INFEASIBLE":
        cert = res["farkas"]
        weights = [F(y) for y in cert["weights"]]
        witnesses = [int_vec(v, label) for v in cert["witnesses"]]
        require(len(weights) == len(witnesses) and len(weights) >= 1, "DUAL_SHAPE", label)
        for y in weights:
            require(y > 0, "DUAL_WEIGHT_NONPOSITIVE", label)
        for form in [A] + Ns:
            total = sum((y * quad(form, v) for y, v in zip(weights, witnesses)), Fraction(0))
            require(total == 0, "FARKAS_IDENTITY", label)
        gain = sum((y * quad(C, v) for y, v in zip(weights, witnesses)), Fraction(0))
        require(gain < 0, "FARKAS_GAIN", label)
        require(gain == F(cert["weighted_C_value"]), "VALUE_MISMATCH", label)
        require("lower" not in res and "upper" not in res, "BOUND_ON_INFEASIBLE", label)
    elif status == "INFEASIBLE_WITHIN_BOX":
        require(len(caps) >= 1, "CAP_NOT_NAMED", label)
        cert = res["conditional_farkas"]
        gain = check_box_multipliers(cert, A, C, Ns, params, 0, f"{label}.conditional_farkas")
        require(gain > 0, "FARKAS_GAIN", label)
        require(gain == F(cert["gain"]), "VALUE_MISMATCH", label)
        require(sorted(caps) == sorted(cert["box"]), "CAP_NOT_NAMED", label)
    elif status == "UNBOUNDED_BELOW":
        require(upper_alpha is not None, "MISSING_CERTIFICATE", label)
        rec = res["recession"]
        require(F(rec["alpha_direction"]) == -1, "RECESSION_DIRECTION", label)
        zero = [[Fraction(0)] * len(A) for _ in A]
        check_sos(combo(Fraction(-1), A, zero, vec(rec["mu"]), Ns), rec["sos"], f"{label}.recession")
        require("lower" not in res, "BOUND_ON_UNBOUNDED", label)
    elif status in ("OPTIMAL_WITHIN_BOX", "ENCLOSURE_WITHIN_BOX"):
        require(upper_alpha is not None, "MISSING_CERTIFICATE", label)
        require(len(caps) >= 1, "CAP_NOT_NAMED", label)
        require(all(abs(x) <= lam_box for x in upper_lam), "POINT_OUTSIDE_BOX", label)
    elif status == "OUT_OF_SCOPE_A_NOT_PSD":
        v = int_vec(res["vector"], label)
        require(quad(A, v) < 0, "WITNESS_NOT_NEGATIVE", label)
        require(quad(A, v) == F(res["vector_A_value"]), "VALUE_MISMATCH", label)
    else:
        raise VerificationError(f"UNKNOWN_STATUS: {label}: {status}")

    if "conditional_lower" in res:
        require(
            status in ("OPTIMAL_WITHIN_BOX", "ENCLOSURE_WITHIN_BOX", "NOT_CONVERGED"),
            "CONDITIONAL_ON_UNCONDITIONAL_STATUS",
            label,
        )
        cert = res["conditional_lower"]
        value = check_box_multipliers(cert, A, C, Ns, params, 1, f"{label}.conditional_lower")
        require(value == F(cert["value"]), "CONDITIONAL_VALUE", label)
        for name in cert["box"]:
            require(name in caps, "CAP_NOT_NAMED", f"{label}: {name}")
        if upper_alpha is not None and all(abs(x) <= lam_box for x in upper_lam):
            require(value <= upper_alpha, "BOUNDS_CROSSED", f"{label}: conditional")
        if status == "OPTIMAL_WITHIN_BOX":
            require(value == upper_alpha, "CONDITIONAL_VALUE", label)
        if status == "ENCLOSURE_WITHIN_BOX":
            require(upper_alpha - value <= width, "ENCLOSURE_WIDTH", label)
    elif status in ("OPTIMAL_WITHIN_BOX", "ENCLOSURE_WITHIN_BOX"):
        raise VerificationError(f"MISSING_CERTIFICATE: {label}: conditional_lower")

    if "bits" in res and res.get("certificates_present", True):
        expect: dict[str, int] = {}
        if "alpha_star" in res:
            expect["alpha_star"] = bits(F(res["alpha_star"]))
        if "lo" in res:
            expect["lo"] = bits(F(res["lo"]))
        if "lower" in res:
            ws = [F(y) for y in res["lower"]["weights"]]
            vs = [vec(v) for v in res["lower"]["witnesses"]]
            expect["lower_certificate_value"] = bits(F(res["lower"]["value"]))
            expect["dual_weight_max"] = max((bits(y) for y in ws), default=0)
            expect["dual_witness_entry_max"] = max(
                (max(abs(int(x)).bit_length() for x in v) for v in vs), default=0
            )
        if "upper" in res:
            expect["hi"] = bits(F(res["upper"]["alpha"]))
            expect["lam_max"] = max((bits(F(x)) for x in res["upper"]["lam"]), default=0)
        require(res["bits"] == expect, "BITS_MISMATCH", label)

    if "planted" in res:
        pl = res["planted"]
        alpha0 = F(pl["alpha0"])
        check_sos(combo(alpha0, A, C, vec(pl["lam0"]), Ns), pl["sos"], f"{label}.planted")
        dual = {"weights": pl["dual_weights"], "witnesses": pl["kernel_vectors"]}
        require(check_dual(dual, A, C, Ns, f"{label}.planted") == alpha0, "PLANTED_DUAL", label)
        if status == "EXACT_PRIMAL_DUAL":
            require(F(res["alpha_star"]) == alpha0, "PLANTED_MISMATCH", label)
        if lower_value is not None:
            require(lower_value <= alpha0, "PLANTED_MISMATCH", f"{label}: lower")
        if upper_alpha is not None:
            require(upper_alpha >= alpha0, "PLANTED_MISMATCH", f"{label}: upper")
        if "lo" in res:
            require(F(res["lo"]) <= alpha0 <= F(res["hi"]), "PLANTED_MISMATCH", f"{label}: lo/hi")
    return status


def form_of_gram(Q: list[list[Fraction]]) -> list[Fraction]:
    d = len(Q) - 1
    out = [Fraction(0)] * (2 * d + 1)
    for i in range(d + 1):
        for j in range(d + 1):
            out[i + j] += Q[i][j]
    return out


def form_eval(coeffs: list[Fraction], x0: Fraction, y0: Fraction) -> Fraction:
    deg = len(coeffs) - 1
    return sum((c * x0 ** (deg - m) * y0**m for m, c in enumerate(coeffs)), Fraction(0))


def discriminant_poly(a: list[Fraction], c: list[Fraction]) -> list[Fraction]:
    """Sylvester determinant in t of alpha*a(1,t) + c(1,t) and its t-derivative (formal degrees
    2d and 2d-1), interpolated as a polynomial in alpha."""
    deg = len(a) - 1
    size = 2 * deg - 1
    xs = [Fraction(k) for k in range(-deg + 1, deg + 1)]
    ys = []
    for x in xs:
        f = [x * a[m] + c[m] for m in range(deg + 1)]
        fd = list(reversed(f))
        gd = [m * f[m] for m in range(deg, 0, -1)]
        M = [[Fraction(0)] * size for _ in range(size)]
        for r in range(deg - 1):
            for k, coef in enumerate(fd):
                M[r][r + k] = coef
        for r in range(deg):
            for k, coef in enumerate(gd):
                M[deg - 1 + r][r + k] = coef
        ys.append(determinant(M))
    return p_trim(interpolate(xs, ys))


def check_form(res: dict, label: str) -> dict:
    a = vec(res["forms"]["a"])
    c = vec(res["forms"]["c"])
    deg = res["forms"]["degree"]
    require(len(a) == deg + 1 and len(c) == deg + 1 and deg % 2 == 0, "FORM_SHAPE", label)
    d = deg // 2
    A = mat(res["gram"]["A"], f"{label}.gram.A")
    C = mat(res["gram"]["C"], f"{label}.gram.C")
    Ns = [mat(Nk, f"{label}.gram.N") for Nk in res["gram"]["N"]]
    require(len(A) == d + 1, "FORM_SHAPE", label)
    require(form_of_gram(A) == a, "LIFTING_IDENTITY", f"{label}: a")
    require(form_of_gram(C) == c, "LIFTING_IDENTITY", f"{label}: c")
    for k, Nk in enumerate(Ns):
        require(all(x == 0 for x in form_of_gram(Nk)), "LIFTING_IDENTITY", f"{label}: N[{k}]")
    require(len(Ns) == d * (d - 1) // 2, "NULL_BASIS", f"{label}: count")
    if Ns:
        flat = [[Nk[i][j] for i in range(d + 1) for j in range(d + 1)] for Nk in Ns]
        require(rank(flat) == len(Ns), "NULL_BASIS", f"{label}: rank")
    lmi = dict(res["lmi"])
    lmi["problem"] = res["gram"]
    lmi["bits"] = res["bits"]
    status = check_lmi(lmi, res["params"], f"{label}.lmi")
    out = {"status": status, "sharp_for_nonnegativity": False, "zeros": 0}
    if status == "EXACT_PRIMAL_DUAL":
        alpha = F(lmi["alpha_star"])
        if "expected_alpha_star" in res:
            require(alpha == F(res["expected_alpha_star"]), "EXPECTED_MISMATCH", label)
        p_star = [alpha * ai + ci for ai, ci in zip(a, c)]
        require(p_star == vec(res["p_star"]), "P_STAR", label)
        check_sos(A, res["a_gram_sos"], f"{label}.a_gram_sos")
        claimed = []
        for zr in res["rational_real_zeros"]:
            x0, y0 = (F(t) for t in zr["point"])
            require((x0, y0) != (0, 0), "ZERO_POINT_ORIGIN", label)
            require(form_eval(p_star, x0, y0) == 0, "ZERO_NOT_ZERO", f"{label}: ({x0},{y0})")
            require(form_eval(a, x0, y0) == F(zr["a_value"]), "VALUE_MISMATCH", label)
            claimed.append((x0, y0))
        sharp = any(F(zr["a_value"]) > 0 for zr in res["rational_real_zeros"])
        require(res["sharp_for_nonnegativity"] == sharp, "SHARP_FLAG", label)
        zero_form = all(x == 0 for x in p_star)
        require(res.get("p_star_identically_zero", False) == zero_form, "P_STAR", f"{label}: flag")
        if zero_form:
            # c = -alpha* a: every point is a zero of p*; one point with a > 0 is listed, which
            # is all that L11 needs; there is no finite zero set to compare with
            require(len(claimed) == 1 and sharp, "ZERO_SET", f"{label}: p* = 0")
            require("distinct_real_zeros" not in res, "REAL_ROOT_COUNT", f"{label}: p* = 0")
        else:
            sf = p_squarefree(p_star)
            bound = root_bound(sf)
            own = [
                (Fraction(t.denominator), Fraction(t.numerator))
                for t in rational_roots_in(sf, -bound, bound)
            ]
            at_infinity = p_star[-1] == 0
            if at_infinity:
                own.append((Fraction(0), Fraction(1)))
            require(sorted(own) == sorted(claimed), "ZERO_SET", label)
            total = roots_in(sturm_chain(sf), -bound, bound) + (1 if at_infinity else 0)
            require(total == res["distinct_real_zeros"], "REAL_ROOT_COUNT", label)
        for pt in res["dual_witness_point_evaluations"]:
            x0, y0 = (F(t) for t in pt)
            z = [x0 ** (d - i) * y0**i for i in range(d + 1)]
            hit = any(rank([z, vec(v)]) == 1 for v in lmi["lower"]["witnesses"])
            require(hit, "POINT_EVALUATION", f"{label}: ({x0},{y0})")
        out["sharp_for_nonnegativity"] = sharp
        out["zeros"] = len(claimed)
    elif status == "ENCLOSURE":
        lo, hi = F(lmi["lo"]), F(lmi["hi"])
        ident = res["threshold_identification"]
        out["threshold_identification"] = ident
        # the argument "the threshold is a root of the discriminant" (L12) is used only for
        # a = (x^2 + y^2)^d, which is positive away from the origin
        binom = [Fraction(1)]
        for _ in range(d):
            binom = [x + y for x, y in zip([Fraction(0)] + binom, binom + [Fraction(0)])]
        circle = [binom[m // 2] if m % 2 == 0 else Fraction(0) for m in range(deg + 1)]
        disc = discriminant_poly(a, c) if a == circle else None
        if ident != "DISCRIMINANT_ROOT":
            # enclosed, not identified: nothing beyond the bracket may be claimed
            if disc is None:
                expected = "NOT_ATTEMPTED_A_NOT_CIRCLE_POWER"
            elif not disc:
                expected = "DISCRIMINANT_IDENTICALLY_ZERO"
            else:
                expected = "DISCRIMINANT_ROOT"
            require(ident == expected, "THRESHOLD_IDENTIFICATION", f"{label}: {ident}")
            require("threshold_polynomial" not in res, "THRESHOLD_IDENTIFICATION", label)
            return out
        require(disc is not None, "THRESHOLD_ARGUMENT_SCOPE", f"{label}: a is not (x^2+y^2)^d")
        tp = res["threshold_polynomial"]
        require(len(disc) >= 2, "THRESHOLD_POLYNOMIAL", f"{label}: constant")
        sf = p_squarefree(disc)
        require(sf == int_poly(tp["polynomial"], label), "THRESHOLD_POLYNOMIAL", label)
        require(tp["degree"] == len(sf) - 1, "THRESHOLD_POLYNOMIAL", f"{label}: degree")
        count = roots_in(sturm_chain(sf), lo, hi) + (1 if p_eval_sign(sf, lo) == 0 else 0)
        require(count == tp["real_roots_in_enclosure"] and count >= 1, "THRESHOLD_ROOTS", label)
        rationals = rational_roots_in(sf, lo, hi)
        require(rationals == [F(r) for r in tp["rational_roots_in_enclosure"]], "ROOT_SET", label)
        require(tp["threshold_irrational"] == (not rationals), "IRRATIONAL_FLAG", label)
        out["threshold_irrational"] = not rationals
    else:
        require("expected_alpha_star" not in res, "EXPECTED_MISMATCH", label)
    return out


def tally(counts: dict, key: str) -> None:
    counts[key] = counts.get(key, 0) + 1


def smallest_power_of_ten_bound(gap: Fraction) -> int:
    """Largest k >= 0 with gap <= 10^-k (0 if gap > 1/10)."""
    k = 0
    while k < 60 and gap * 10 ** (k + 1) <= 1:
        k += 1
    return k


def check_certificate(cert: dict) -> dict:
    require(cert.get("schema_version") == "verge-m13-lmi-lakatos-v1", "SCHEMA")
    summary: dict[str, Any] = {"univariate": check_univariate(cert["univariate"])}

    one = cert["one_parameter"]
    suite_a = {}
    for name, res in sorted(one["suite_a"].items()):
        require(check_pencil(res, f"suite_a.{name}") == "EXACT", "STATUS", name)
        suite_a[name] = res["alpha_star"]
    irrational = {}
    endpoints_longer = 0
    runs_shorter_in_total = 0
    for name, entry in sorted(one["irrational"].items()):
        rows = []
        for idx, res in enumerate(entry["runs"]):
            require(res["problem"] == entry["problem"], "PROBLEM_MISMATCH", name)
            require(check_pencil(res, f"irrational.{name}[{idx}]") == "ENCLOSURE", "STATUS", name)
            base = res["bisection_baseline"]
            endpoints_longer += int(res["lo_bits"] > base["lo_bits"])
            endpoints_longer += int(res["hi_bits"] > base["hi_bits"])
            ours, theirs = res["lo_bits"] + res["hi_bits"], base["lo_bits"] + base["hi_bits"]
            runs_shorter_in_total += int(ours < theirs)
            rows.append(
                {
                    "width": res["width_requested"],
                    "lo": res["lo"],
                    "hi": res["hi"],
                    "lo_bits": res["lo_bits"],
                    "hi_bits": res["hi_bits"],
                    "bisection_lo_bits": base["lo_bits"],
                    "bisection_hi_bits": base["hi_bits"],
                    "witness_entry_bits": res["witness_entry_bits"],
                }
            )
        irrational[name] = {
            "matrix_size": len(entry["problem"]["A"]),
            "polynomial": entry["runs"][0]["algebraic"]["polynomial"],
            "degree": entry["runs"][0]["algebraic"]["degree"],
            "runs": rows,
        }
    degenerate = {}
    for name, res in sorted(one["degenerate"].items()):
        status = check_pencil(res, f"degenerate.{name}")
        degenerate[name] = status + (":" + res["kind"] if "kind" in res else "")
    large = {}
    for name, res in sorted(one["large_coefficients"].items()):
        require(check_pencil(res, f"large_coefficients.{name}") == "EXACT", "STATUS", name)
        A = mat(res["problem"]["A"], name)
        C = mat(res["problem"]["C"], name)
        ints = p_primitive(pencil_det_poly(A, C))
        large[name] = {
            "alpha_star": res["alpha_star"],
            "alpha_star_bits": res["alpha_star_bits"],
            "determinant_polynomial_max_coefficient_bits": max(abs(z).bit_length() for z in ints),
        }
    summary["one_parameter"] = {
        "large_coefficients": large,
        "suite_a_exact_thresholds": suite_a,
        "irrational": irrational,
        "enclosure_runs_checked": sum(len(e["runs"]) for e in one["irrational"].values()),
        "runs_where_lo_bits_plus_hi_bits_is_below_bisection": runs_shorter_in_total,
        "single_endpoints_using_more_bits_than_the_bisection_endpoint": endpoints_longer,
        "degenerate": degenerate,
    }

    multi = cert["multi_parameter"]
    families = {}
    for fam in sorted(k for k in multi if k.startswith(("planted", "holdout", "ablation"))):
        entry = multi[fam]
        params = entry["params"]
        per_k = {}
        for kname in ("K1", "K2", "K3"):
            runs = entry[kname]["instances"]
            counts: dict[str, int] = {}
            routes: dict[str, int] = {}
            gaps = []
            for run in runs:
                label = f"{fam}.{kname}.seed{run['seed']}"
                require(len(run["problem"]["N"]) == int(kname[1]), "FAMILY_K", label)
                if entry["certificates_included"]:
                    status = check_lmi(run, params, label)
                else:
                    stripped = dict(run)
                    stripped["certificates_present"] = False
                    status = check_lmi(stripped, params, label)
                tally(counts, status)
                if "route" in run:
                    tally(routes, run["route"])
                if "lower" in run and "upper" in run:
                    gaps.append(F(run["upper"]["alpha"]) - F(run["lower"]["value"]))
            s = entry[kname]["summary"]
            require(s["status_counts"] == {k: counts[k] for k in sorted(counts)}, "SUMMARY", fam)
            require(s["instances"] == len(runs), "SUMMARY", fam)
            for key in ("rounds", "cuts_total", "max_point_bits", "max_cut_entry_bits", "caps_fired"):
                require(s[key] == [r["stats"][key] for r in runs], "SUMMARY", f"{fam}.{key}")
            capped = [sum(1 for e in r["stats"]["sub_searches"] if e["caps_fired"]) for r in runs]
            require(s["capped_sub_searches"] == capped, "SUMMARY", f"{fam}.capped_sub_searches")
            if entry["certificates_included"]:
                own_gaps = [
                    F(r["upper"]["alpha"]) - F(r["lower"]["value"])
                    if "upper" in r and "lower" in r
                    else None
                    for r in runs
                ]
                listed = [None if g is None else F(g) for g in s["certified_gap"]]
                require(listed == own_gaps, "SUMMARY", f"{fam}.certified_gap")
            nonzero = [g for g in gaps if g > 0]
            per_k[kname] = {
                "instances": len(runs),
                "seeds": [r["seed"] for r in runs],
                "matrix_sizes": sorted({len(r["problem"]["A"]) for r in runs}),
                "planted_kernel_entry_max_abs": max(
                    abs(int(F(x))) for r in runs for v in r["planted"]["kernel_vectors"] for x in v
                ),
                "status_counts": {k: counts[k] for k in sorted(counts)},
                "exact_routes": {k: routes[k] for k in sorted(routes)},
                "rounds_min_max": [min(s["rounds"]), max(s["rounds"])],
                "max_point_bits": max(s["max_point_bits"]),
                "max_cut_entry_bits": max(s["max_cut_entry_bits"]),
                "caps_fired": sorted({c for caps in s["caps_fired"] for c in caps}),
                "capped_sub_searches": sum(capped),
            }
            if nonzero:
                per_k[kname]["largest_gap_at_most_10_to_minus"] = smallest_power_of_ten_bound(
                    max(nonzero)
                )
        families[fam] = {
            "per_K": per_k,
            "certificates_independently_checked": entry["certificates_included"],
            "params": {k: params[k] for k in sorted(params)},
        }
    caps = {}
    for name, run in sorted(multi["caps"].items()):
        status = check_lmi(run, run["params"], f"caps.{name}")
        caps[name] = {
            "status": status,
            "caps_fired": run["stats"]["caps_fired"],
            "sub_searches": [
                [e["search"], e["outcome"], e["caps_fired"]] for e in run["stats"]["sub_searches"]
            ],
        }
    singles = {}
    for name in (
        "infeasible",
        "infeasible_within_box",
        "unbounded",
        "A_not_psd",
        "optimum_not_attained",
        "optimum_below_alpha_box",
    ):
        run = multi[name]
        singles[name] = {
            "status": check_lmi(run, run["params"], name),
            "caps_fired": run["stats"]["caps_fired"],
            "sub_searches": [
                [e["search"], e["outcome"], e["caps_fired"]] for e in run["stats"]["sub_searches"]
            ],
        }
        if "upper" in run:
            singles[name]["upper_alpha"] = run["upper"]["alpha"]
        if "conditional_lower" in run:
            singles[name]["conditional_lower"] = run["conditional_lower"]["value"]
    listed = {}
    for name in ("small_generator_enclosures", "small_generator_enclosures_tight"):
        entry = multi[name]
        rows = []
        for run in entry["instances"]:
            label = f"{name}.seed{run['seed']}.K{run['K']}"
            require(len(run["problem"]["N"]) == run["K"], "FAMILY_K", label)
            row = {
                "seed": run["seed"],
                "K": run["K"],
                "status": check_lmi(run, entry["params"], label),
                "planted_alpha0": run["planted"]["alpha0"],
                "rounds": run["stats"]["rounds"],
                "caps_fired": run["stats"]["caps_fired"],
            }
            if "lo" in run:
                row["lo"], row["hi"] = run["lo"], run["hi"]
            if "alpha_star" in run:
                row["alpha_star"] = run["alpha_star"]
            rows.append(row)
        listed[name] = {"target_width": entry["params"]["target_width"], "runs": rows}
    summary["multi_parameter"] = {
        "families": families,
        "caps": caps,
        "single_instances": singles,
        "small_generator_enclosure_instances": listed,
    }

    forms = {}
    for name, res in sorted(cert["binary_forms"].items()):
        info = check_form(res, f"binary_forms.{name}")
        row = {
            "status": info["status"],
            "degree": res["forms"]["degree"],
            "gram_size": len(res["gram"]["A"]),
            "null_basis_size": len(res["gram"]["N"]),
        }
        lmi = res["lmi"]
        row["rounds"] = lmi["stats"]["rounds"]
        if info["status"] == "EXACT_PRIMAL_DUAL":
            row["alpha_star"] = lmi["alpha_star"]
            row["route"] = lmi["route"]
            row["rational_real_zeros"] = [zr["point"] for zr in res["rational_real_zeros"]]
            row["sharp_for_nonnegativity"] = info["sharp_for_nonnegativity"]
            row["dual_witness_point_evaluations"] = len(res["dual_witness_point_evaluations"])
        if info["status"] == "ENCLOSURE":
            row["lo"] = lmi["lo"]
            row["hi"] = lmi["hi"]
            row["lo_bits"] = res["bits"]["lo"]
            row["hi_bits"] = res["bits"]["hi"]
            row["threshold_identification"] = info["threshold_identification"]
            if "threshold_irrational" in info:
                row["threshold_irrational"] = info["threshold_irrational"]
                row["threshold_polynomial_degree"] = res["threshold_polynomial"]["degree"]
        forms[name] = row
    summary["binary_forms"] = forms
    return summary


# ---------------------------------------------------------------------------------------
# Negative controls: each tampered certificate must be rejected with the expected code
# (they cover part of the gates of Part A; see PROOF.md section 5)
# ---------------------------------------------------------------------------------------


def _find_with_status(cert: dict, family: str, status: str) -> tuple[str, int]:
    for kname in ("K1", "K2", "K3"):
        for idx, run in enumerate(cert["multi_parameter"][family][kname]["instances"]):
            if run["status"] == status:
                return kname, idx
    raise VerificationError(f"CONTROL_SETUP: no {status} run in {family}")


def _bump(val: str, delta: Fraction) -> str:
    out = F(val) + delta
    return str(out.numerator) if out.denominator == 1 else f"{out.numerator}/{out.denominator}"


def negative_controls(cert: dict) -> list[tuple[str, str, Any]]:
    """(name, expected error code, mutation) triples; each mutation edits a deep copy."""
    controls: list[tuple[str, str, Any]] = []

    def add(name: str, code: str, fn: Any) -> None:
        controls.append((name, code, fn))

    def sos_entry(c: dict) -> None:
        term = c["one_parameter"]["suite_a"]["Q_Schur"]["sos_at_alpha_star"][0]
        term["linear_form"][1] = _bump(term["linear_form"][1], Fraction(1))

    add("sos_entry_perturbed", "SOS_RESIDUAL", sos_entry)

    kn, ix = _find_with_status(cert, "planted_small", "EXACT_PRIMAL_DUAL")

    def dual_negative(c: dict) -> None:
        low = c["multi_parameter"]["planted_small"][kn]["instances"][ix]["lower"]
        low["weights"][0] = _bump("0", -F(low["weights"][0]))

    add("dual_weight_negative", "DUAL_WEIGHT_NONPOSITIVE", dual_negative)

    def witness_nonnegative(c: dict) -> None:
        run = c["one_parameter"]["irrational"]["golden_ratio"]["runs"][1]
        run["refuting_witness_at_lo"] = ["1", "0"]

    add("witness_with_nonnegative_value", "WITNESS_NOT_NEGATIVE", witness_nonnegative)

    def enclosure_swapped(c: dict) -> None:
        run = c["one_parameter"]["irrational"]["golden_ratio"]["runs"][1]
        run["lo"], run["hi"] = run["hi"], run["lo"]

    add("enclosure_lo_not_below_hi", "ENCLOSURE_ORDER", enclosure_swapped)

    def upper_below_threshold(c: dict) -> None:
        run = c["one_parameter"]["suite_a"]["Q_WCS"]
        run["alpha_star"] = _bump(run["alpha_star"], Fraction(-1, 10))

    add("upper_bound_below_true_threshold", "SOS_RESIDUAL", upper_below_threshold)

    def upper_below_with_fake_sos(c: dict) -> None:
        # golden ratio pencil with a forged bracket (0, 1) below (1 + sqrt 5)/2:
        # M(1) = [[1,-1],[-1,0]] = l1 l1^T - l2 l2^T, an exact decomposition with a negative weight
        run = c["one_parameter"]["irrational"]["golden_ratio"]["runs"][0]
        run["lo"], run["hi"], run["width_requested"] = "0", "1", "1"
        run["refuting_witness_at_lo"] = ["0", "1"]
        run["witness_value_at_lo"], run["witness_A_value"] = "-1", "1"
        run["sos_at_hi"] = [
            {"weight": "1", "linear_form": ["1", "-1"]},
            {"weight": "-1", "linear_form": ["0", "1"]},
        ]

    add(
        "upper_bound_below_threshold_with_negative_square",
        "SOS_WEIGHT_NONPOSITIVE",
        upper_below_with_fake_sos,
    )

    kn2, ix2 = _find_with_status(cert, "planted_wide", "ENCLOSURE")

    def lmi_upper_below(c: dict) -> None:
        run = c["multi_parameter"]["planted_wide"][kn2]["instances"][ix2]
        low = _bump(run["planted"]["alpha0"], Fraction(-1, 100))
        run["upper"]["alpha"] = low
        run["hi"] = low

    add("lmi_upper_bound_below_planted_optimum", "SOS_RESIDUAL", lmi_upper_below)

    def lmi_enclosure_swapped(c: dict) -> None:
        run = c["multi_parameter"]["planted_wide"][kn2]["instances"][ix2]
        run["lo"] = _bump(run["hi"], Fraction(0))

    add("lmi_enclosure_lo_equals_hi", "ENCLOSURE_ORDER", lmi_enclosure_swapped)

    def lmi_lo_above_certificate(c: dict) -> None:
        run = c["multi_parameter"]["planted_wide"][kn2]["instances"][ix2]
        mid = (F(run["lower"]["value"]) + F(run["hi"])) / 2
        run["lo"] = _bump("0", mid)

    add(
        "lmi_lo_above_its_dual_certificate",
        "ENCLOSURE_LOWER_ABOVE_CERTIFICATE",
        lmi_lo_above_certificate,
    )

    def dual_witness_changed(c: dict) -> None:
        low = c["multi_parameter"]["planted_small"][kn]["instances"][ix]["lower"]
        low["witnesses"][0][0] = _bump(low["witnesses"][0][0], Fraction(1))

    add("dual_witness_entry_changed", "DUAL_IDENTITY", dual_witness_changed)

    def dual_value_changed(c: dict) -> None:
        run = c["multi_parameter"]["planted_small"][kn]["instances"][ix]
        run["lower"]["value"] = _bump(run["lower"]["value"], Fraction(1, 7))

    add("dual_value_changed", "DUAL_VALUE", dual_value_changed)

    def box_bound_relabelled(c: dict) -> None:
        run = c["multi_parameter"]["caps"]["lam_box_1"]
        cond = run.pop("conditional_lower")
        run["status"] = "ENCLOSURE"
        run["lower"] = {k: cond[k] for k in ("value", "weights", "witnesses")}
        run["lo"] = cond["value"]
        run["hi"] = run["upper"]["alpha"]
        run["stats"]["caps_fired"] = []

    add("box_conditional_bound_passed_off_as_unconditional", "DUAL_IDENTITY", box_bound_relabelled)

    def cap_hidden(c: dict) -> None:
        c["multi_parameter"]["caps"]["max_rounds_3"]["stats"]["caps_fired"] = []

    add("cap_fired_but_not_named", "CAP_NOT_NAMED", cap_hidden)

    def cap_unknown(c: dict) -> None:
        c["multi_parameter"]["caps"]["max_rounds_3"]["stats"]["caps_fired"] = ["anything"]

    add("cap_with_unknown_name", "CAP_UNKNOWN", cap_unknown)

    def sub_search_cap_hidden(c: dict) -> None:
        stats = c["multi_parameter"]["caps"]["lam_box_1"]["stats"]
        stats["caps_fired"] = [x for x in stats["caps_fired"] if x != "face_rounds"]

    add("capped_sub_search_not_named", "CAP_NOT_NAMED", sub_search_cap_hidden)

    def farkas_changed(c: dict) -> None:
        cert_f = c["multi_parameter"]["infeasible"]["farkas"]
        cert_f["weights"][0] = _bump(cert_f["weights"][0], Fraction(1))

    add("farkas_weight_changed", "FARKAS_IDENTITY", farkas_changed)

    def recession_changed(c: dict) -> None:
        c["multi_parameter"]["unbounded"]["recession"]["mu"] = ["0"]

    add("recession_direction_changed", "SOS_RESIDUAL", recession_changed)

    def form_upper_below(c: dict) -> None:
        # x^4 + y^4 + alpha*x^2*y^2 is negative at (1, 1) for alpha = -3 < -2
        form = c["binary_forms"]["quartic_x4_y4_x2y2"]
        form["lmi"]["alpha_star"] = "-3"
        form["lmi"]["upper"]["alpha"] = "-3"
        form["expected_alpha_star"] = "-3"

    add("form_threshold_claimed_below_true_threshold", "SOS_RESIDUAL", form_upper_below)

    def lifting_broken(c: dict) -> None:
        gram = c["binary_forms"]["quartic_x4_y4_x2y2"]["gram"]["C"]
        gram[0][0] = _bump(gram[0][0], Fraction(1))

    add("lifting_identity_broken", "LIFTING_IDENTITY", lifting_broken)

    def null_basis_dropped(c: dict) -> None:
        form = c["binary_forms"]["sextic_circle_x2y2"]
        form["gram"]["N"] = form["gram"]["N"][:2]

    add("null_gram_basis_incomplete", "NULL_BASIS", null_basis_dropped)

    def false_zero(c: dict) -> None:
        c["binary_forms"]["quartic_x4_y4_x2y2"]["rational_real_zeros"][0]["point"] = ["1", "2"]

    add("claimed_zero_is_not_a_zero", "ZERO_NOT_ZERO", false_zero)

    def zero_dropped(c: dict) -> None:
        form = c["binary_forms"]["quartic_x4_y4_x2y2"]
        form["rational_real_zeros"] = form["rational_real_zeros"][:1]

    add("rational_zero_omitted", "ZERO_SET", zero_dropped)

    def irrational_flag(c: dict) -> None:
        tp = c["binary_forms"]["quartic_sqrt2"]["threshold_polynomial"]
        tp["polynomial"] = ["0", "-1", "-4", "5"]

    add("threshold_polynomial_changed", "THRESHOLD_POLYNOMIAL", irrational_flag)

    def identified_outside_scope(c: dict) -> None:
        # a = x^4 + y^4 is not (x^2 + y^2)^2: L12 is not used there, so no polynomial may be claimed
        form = c["binary_forms"]["quartic_x4_y4_enclosure"]
        form["threshold_identification"] = "DISCRIMINANT_ROOT"
        form["threshold_polynomial"] = c["binary_forms"]["quartic_sqrt2"]["threshold_polynomial"]

    add("threshold_identified_outside_scope", "THRESHOLD_ARGUMENT_SCOPE", identified_outside_scope)

    def identification_dropped(c: dict) -> None:
        form = c["binary_forms"]["quartic_sqrt2"]
        form["threshold_identification"] = "NOT_ATTEMPTED_A_NOT_CIRCLE_POWER"
        del form["threshold_polynomial"]

    add("threshold_identification_mislabelled", "THRESHOLD_IDENTIFICATION", identification_dropped)

    def root_dropped(c: dict) -> None:
        case = c["univariate"]["rational_root_cases"]["large_coefficients"]
        case["rational_roots"] = case["rational_roots"][:1]

    add("rational_root_omitted", "ROOT_SET", root_dropped)

    def root_false(c: dict) -> None:
        case = c["univariate"]["rational_root_cases"]["no_rational_root"]
        case["rational_roots"] = ["1"]

    add("false_rational_root", "ROOT_NOT_ROOT", root_false)

    def not_simplest(c: dict) -> None:
        c["univariate"]["simplest_rational_cases"][0]["simplest"] = "311/99"

    add("non_simplest_rational", "NOT_SIMPLEST", not_simplest)

    def algebraic_changed(c: dict) -> None:
        run = c["one_parameter"]["irrational"]["heptagon_cubic"]["runs"][0]
        run["algebraic"]["polynomial"] = ["1", "-2", "-1", "2"]

    add("algebraic_polynomial_changed", "ALGEBRAIC_POLYNOMIAL", algebraic_changed)

    # a non-integer coefficient that truncates toward zero to the true one, at each of the three
    # places where a listed polynomial is compared with a recomputed one
    def fractional(coeffs: list) -> None:
        k = next(i for i, x in enumerate(coeffs) if F(x) != 0)
        coeffs[k] = _bump(coeffs[k], Fraction(1 if F(coeffs[k]) > 0 else -1, 2))

    add(
        "univariate_polynomial_fractional",
        "POLYNOMIAL_NOT_INTEGER",
        lambda c: fractional(c["univariate"]["rational_root_cases"]["small_control"]["polynomial"]),
    )
    add(
        "algebraic_polynomial_fractional",
        "POLYNOMIAL_NOT_INTEGER",
        lambda c: fractional(
            c["one_parameter"]["irrational"]["golden_ratio"]["runs"][0]["algebraic"]["polynomial"]
        ),
    )
    add(
        "threshold_polynomial_fractional",
        "POLYNOMIAL_NOT_INTEGER",
        lambda c: fractional(c["binary_forms"]["quartic_sqrt2"]["threshold_polynomial"]["polynomial"]),
    )

    def kernel_changed(c: dict) -> None:
        c["one_parameter"]["suite_a"]["Q_Schur"]["kernel_vector"] = ["2", "5", "5"]

    add("kernel_vector_changed", "KERNEL_VALUE", kernel_changed)

    def isotropic_changed(c: dict) -> None:
        run = c["one_parameter"]["degenerate"]["never_psd_isotropic"]
        run["vector"] = ["1", "0"]

    add("never_psd_vector_outside_ker_A", "KER_A", isotropic_changed)

    def planted_changed(c: dict) -> None:
        run = c["multi_parameter"]["planted_small"][kn]["instances"][ix]
        run["planted"]["alpha0"] = _bump(run["planted"]["alpha0"], Fraction(1))

    add("planted_optimum_changed", "SOS_RESIDUAL", planted_changed)

    # -- controls for the gates that carry the soundness of sections 2 and 4 ----------------

    def dual_rescaled(c: dict) -> None:
        low = c["multi_parameter"]["planted_small"][kn]["instances"][ix]["lower"]
        low["weights"] = [_bump(y, F(y)) for y in low["weights"]]

    add("dual_weights_rescaled", "DUAL_IDENTITY_A", dual_rescaled)

    def kernel_in_common_kernel(c: dict) -> None:
        # A k = C k = 0: v^T M(alpha) v = 0 for every alpha, so k proves nothing (L7 needs v^T A v > 0)
        run = c["one_parameter"]["degenerate"]["rational_with_common_kernel"]
        run["kernel_vector"] = run["algebraic"]["common_kernel_basis"][0]

    add("kernel_vector_in_common_kernel", "KERNEL_A_VALUE", kernel_in_common_kernel)

    def witness_negative_on_A(c: dict) -> None:
        # with an indefinite A, a negative value at lo says nothing about alpha < lo (L8)
        entry = c["one_parameter"]["irrational"]["golden_ratio"]
        entry["problem"]["A"] = [["1", "0"], ["0", "-1"]]
        run = entry["runs"][0]
        run["problem"] = copy.deepcopy(entry["problem"])
        run["refuting_witness_at_lo"] = ["0", "1"]
        run["witness_value_at_lo"] = _bump("-1", -F(run["lo"]))

    add("enclosure_witness_negative_on_A", "WITNESS_A_NEGATIVE", witness_negative_on_A)

    def forged_pencil(c: dict, C_diag: list, lo: str, hi: str, alg: dict) -> None:
        """Replace the first golden ratio run by an ENCLOSURE of alpha*I + diag(C_diag) whose
        witness and SOS parts are valid and whose algebraic part is `alg`."""
        entry = c["one_parameter"]["irrational"]["golden_ratio"]
        entry["problem"] = {
            "A": [["1", "0"], ["0", "1"]],
            "C": [[C_diag[0], "0"], ["0", C_diag[1]]],
        }
        run = entry["runs"][0]
        run["problem"] = copy.deepcopy(entry["problem"])
        low = min(range(2), key=lambda i: F(C_diag[i]))
        run["lo"], run["hi"] = lo, hi
        run["width_requested"] = _bump(hi, -F(lo))
        run["refuting_witness_at_lo"] = ["1", "0"] if low == 0 else ["0", "1"]
        run["witness_value_at_lo"] = _bump(lo, F(C_diag[low]))
        run["witness_A_value"] = "1"
        run["sos_at_hi"] = [
            {"weight": _bump(hi, F(C_diag[0])), "linear_form": ["1", "0"]},
            {"weight": _bump(hi, F(C_diag[1])), "linear_form": ["0", "1"]},
        ]
        run["lo_bits"], run["hi_bits"] = bits(F(lo)), bits(F(hi))
        run["algebraic"] = alg

    # det(alpha*I + diag(-2, -3)) has the two roots 2 and 3 in (19/10, 31/10]
    add(
        "enclosure_with_two_roots_of_its_polynomial",
        "ALGEBRAIC_ISOLATION",
        lambda c: forged_pencil(
            c,
            ["-2", "-3"],
            "19/10",
            "31/10",
            {
                "restricted_indices": [0, 1],
                "common_kernel_basis": [],
                "polynomial": ["6", "-5", "1"],
                "degree": 2,
                "roots_in_enclosure": 1,
                "isolating_interval": ["29/10", "31/10"],
            },
        ),
    )
    # the rational threshold 2 presented as an irrational enclosure
    add(
        "rational_threshold_presented_as_enclosure",
        "ALGEBRAIC_RATIONAL_ROOT",
        lambda c: forged_pencil(
            c,
            ["-2", "-2"],
            "19/10",
            "21/10",
            {
                "restricted_indices": [0, 1],
                "common_kernel_basis": [],
                "polynomial": ["-2", "1"],
                "degree": 1,
                "roots_in_enclosure": 1,
                "isolating_interval": ["39/20", "41/20"],
            },
        ),
    )

    def isolating_not_nested(c: dict) -> None:
        run = c["one_parameter"]["irrational"]["golden_ratio"]["runs"][1]
        run["algebraic"]["isolating_interval"] = [run["lo"], run["hi"]]

    add("isolating_interval_not_nested", "ALGEBRAIC_ISOLATION", isolating_not_nested)

    def isolating_without_root(c: dict) -> None:
        # inside (55/34, 89/55] but above (1 + sqrt 5)/2 = 1.61803...
        run = c["one_parameter"]["irrational"]["golden_ratio"]["runs"][1]
        run["algebraic"]["isolating_interval"] = ["16181/10000", "32363/20000"]

    add("isolating_interval_without_root", "ALGEBRAIC_ISOLATION", isolating_without_root)

    def common_kernel_wrong(c: dict) -> None:
        run = c["one_parameter"]["irrational"]["common_kernel_golden"]["runs"][0]
        run["algebraic"]["common_kernel_basis"] = [["1", "1", "0"]]

    add("common_kernel_vector_not_in_kernel", "COMMON_KERNEL", common_kernel_wrong)

    def restriction_incomplete(c: dict) -> None:
        run = c["one_parameter"]["irrational"]["common_kernel_golden"]["runs"][0]
        run["algebraic"]["restricted_indices"] = run["algebraic"]["restricted_indices"][:1]

    add("restriction_basis_incomplete", "RESTRICTION_BASIS", restriction_incomplete)

    def enclosure_as_exact(c: dict) -> None:
        run = c["multi_parameter"]["planted_wide"][kn2]["instances"][ix2]
        run["status"] = "EXACT_PRIMAL_DUAL"
        run["alpha_star"] = run["upper"]["alpha"]

    add("enclosure_relabelled_exact", "DUAL_VALUE", enclosure_as_exact)

    def exact_value_moved(c: dict) -> None:
        run = c["multi_parameter"]["planted_small"][kn]["instances"][ix]
        run["alpha_star"] = _bump(run["alpha_star"], Fraction(1, 3))

    add("exact_value_differs_from_its_certificates", "PRIMAL_VALUE", exact_value_moved)

    def hi_not_certified(c: dict) -> None:
        run = c["multi_parameter"]["planted_wide"][kn2]["instances"][ix2]
        run["hi"] = _bump(run["hi"], Fraction(1, 10**9))

    add("enclosure_hi_is_not_the_certified_point", "PRIMAL_VALUE", hi_not_certified)

    def lmi_too_wide(c: dict) -> None:
        c["multi_parameter"]["planted_wide"]["params"]["target_width"] = "1/1000000000"

    add("lmi_enclosure_wider_than_requested", "ENCLOSURE_WIDTH", lmi_too_wide)

    def pencil_too_wide(c: dict) -> None:
        c["one_parameter"]["irrational"]["golden_ratio"]["runs"][1]["width_requested"] = "1/1000000"

    add("pencil_enclosure_wider_than_requested", "ENCLOSURE_WIDTH", pencil_too_wide)

    def box_too_wide(c: dict) -> None:
        c["multi_parameter"]["caps"]["lam_box_1"]["params"]["target_width"] = "1/1000000000"

    add("box_enclosure_wider_than_requested", "ENCLOSURE_WIDTH", box_too_wide)

    def farkas_zero_gain(c: dict) -> None:
        # alpha*[[1, 0], [0, 0]] is PSD for alpha >= 0; the "certificate" has gain 0
        run = c["multi_parameter"]["infeasible"]
        run["problem"] = {
            "A": [["1", "0"], ["0", "0"]],
            "C": [["0", "0"], ["0", "0"]],
            "N": [],
        }
        run["farkas"] = {"weights": ["1"], "witnesses": [["0", "1"]], "weighted_C_value": "0"}

    add("feasible_problem_with_zero_gain_farkas", "FARKAS_GAIN", farkas_zero_gain)

    def box_enlarged(c: dict) -> None:
        # lam_box 128 contains lam = 100, where G(0, 100) = 0 is PSD
        c["multi_parameter"]["infeasible_within_box"]["params"]["lam_box"] = "128"

    add("box_enlarged_until_feasible", "FARKAS_GAIN", box_enlarged)

    def box_multiplier_negative(c: dict) -> None:
        c["multi_parameter"]["caps"]["lam_box_1"]["conditional_lower"]["lower_mult"][2] = "-1"

    add("box_multiplier_negative", "BOX_MULTIPLIER_NEGATIVE", box_multiplier_negative)

    def box_multiplier_changed(c: dict) -> None:
        cond = c["multi_parameter"]["caps"]["lam_box_1"]["conditional_lower"]
        cond["lower_mult"][2] = _bump(cond["lower_mult"][2], Fraction(1))

    add("box_multiplier_changed", "CONDITIONAL_IDENTITY", box_multiplier_changed)

    def conditional_value_changed(c: dict) -> None:
        cond = c["multi_parameter"]["caps"]["lam_box_1"]["conditional_lower"]
        cond["value"] = _bump(cond["value"], Fraction(1, 7))

    add("conditional_value_changed", "CONDITIONAL_VALUE", conditional_value_changed)

    def box_enclosure_as_optimal(c: dict) -> None:
        c["multi_parameter"]["caps"]["lam_box_1"]["status"] = "OPTIMAL_WITHIN_BOX"

    add("box_enclosure_relabelled_optimal", "CONDITIONAL_VALUE", box_enclosure_as_optimal)

    kn3, ix3 = None, None
    for kname in ("K1", "K2", "K3"):
        for idx, run in enumerate(cert["multi_parameter"]["planted_wide"][kname]["instances"]):
            if kn3 is None and "lower" in run:
                if F(run["lower"]["value"]) != F(run["planted"]["alpha0"]):
                    kn3, ix3 = kname, idx
    require(kn3 is not None, "CONTROL_SETUP", "no lower bound below a planted optimum")

    def planted_dual_replaced(c: dict) -> None:
        # a valid dual certificate whose value is not the planted optimum
        run = c["multi_parameter"]["planted_wide"][kn3]["instances"][ix3]
        run["planted"]["dual_weights"] = run["lower"]["weights"]
        run["planted"]["kernel_vectors"] = run["lower"]["witnesses"]

    add("planted_dual_replaced", "PLANTED_DUAL", planted_dual_replaced)

    def sharp_flipped(c: dict) -> None:
        c["binary_forms"]["quartic_x4_y4_x2y2"]["sharp_for_nonnegativity"] = False

    add("sharp_flag_flipped", "SHARP_FLAG", sharp_flipped)

    def irrational_flipped(c: dict) -> None:
        c["binary_forms"]["quartic_sqrt2"]["threshold_polynomial"]["threshold_irrational"] = False

    add("irrational_flag_flipped", "IRRATIONAL_FLAG", irrational_flipped)

    def threshold_roots_changed(c: dict) -> None:
        tp = c["binary_forms"]["quartic_sqrt2"]["threshold_polynomial"]
        tp["real_roots_in_enclosure"] += 1

    add("threshold_root_count_changed", "THRESHOLD_ROOTS", threshold_roots_changed)

    def threshold_rational_root_added(c: dict) -> None:
        c["binary_forms"]["quartic_sqrt2"]["threshold_polynomial"]["rational_roots_in_enclosure"] = [
            "6/5"
        ]

    add("threshold_rational_root_claimed", "ROOT_SET", threshold_rational_root_added)

    def lifting_a_broken(c: dict) -> None:
        gram = c["binary_forms"]["quartic_x4_y4_x2y2"]["gram"]["A"]
        gram[0][0] = _bump(gram[0][0], Fraction(1))

    add("lifting_identity_broken_for_a", "LIFTING_IDENTITY", lifting_a_broken)

    def lifting_n_broken(c: dict) -> None:
        gram = c["binary_forms"]["sextic_circle_x2y2"]["gram"]["N"][0]
        gram[0][0] = _bump(gram[0][0], Fraction(1))

    add("null_gram_matrix_not_null", "LIFTING_IDENTITY", lifting_n_broken)

    def null_basis_dependent(c: dict) -> None:
        Ns = c["binary_forms"]["sextic_circle_x2y2"]["gram"]["N"]
        Ns[2] = copy.deepcopy(Ns[0])

    add("null_gram_basis_dependent", "NULL_BASIS", null_basis_dependent)

    def recession_zero(c: dict) -> None:
        c["multi_parameter"]["unbounded"]["recession"]["alpha_direction"] = "0"

    add("recession_direction_without_alpha_decrease", "RECESSION_DIRECTION", recession_zero)

    def witness_fractional(c: dict) -> None:
        run = c["one_parameter"]["irrational"]["golden_ratio"]["runs"][1]
        run["refuting_witness_at_lo"] = [_bump(x, Fraction(1, 2)) for x in run["refuting_witness_at_lo"]]

    add("witness_not_integer", "WITNESS_NOT_INTEGER", witness_fractional)

    def never_psd_nonnegative(c: dict) -> None:
        c["one_parameter"]["degenerate"]["A_zero_C_indefinite"]["vector"] = ["1", "0"]

    add("never_psd_vector_with_nonnegative_value", "WITNESS_NOT_NEGATIVE", never_psd_nonnegative)

    def out_of_scope_nonnegative(c: dict) -> None:
        c["one_parameter"]["degenerate"]["A_not_psd"]["vector"] = ["1", "0"]

    add("pencil_out_of_scope_vector_nonnegative", "WITNESS_NOT_NEGATIVE", out_of_scope_nonnegative)

    def lmi_out_of_scope_nonnegative(c: dict) -> None:
        c["multi_parameter"]["A_not_psd"]["vector"] = ["1", "0"]

    add("lmi_out_of_scope_vector_nonnegative", "WITNESS_NOT_NEGATIVE", lmi_out_of_scope_nonnegative)

    def isotropic_nonzero_value(c: dict) -> None:
        # [[alpha, 1], [1, 1]] is PSD for alpha >= 1, so "never PSD" is false
        c["one_parameter"]["degenerate"]["never_psd_isotropic"]["problem"]["C"] = [
            ["0", "1"],
            ["1", "1"],
        ]

    add("isotropic_vector_with_nonzero_value", "ISOTROPIC_VALUE", isotropic_nonzero_value)

    def isotropic_zero_image(c: dict) -> None:
        # [[alpha + 1, 0], [0, 0]] is PSD for alpha >= -1, so "never PSD" is false
        c["one_parameter"]["degenerate"]["never_psd_isotropic"]["problem"]["C"] = [
            ["1", "0"],
            ["0", "0"],
        ]

    add("isotropic_vector_with_zero_image", "ISOTROPIC_IMAGE", isotropic_zero_image)

    def a_not_zero(c: dict) -> None:
        c["one_parameter"]["degenerate"]["psd_for_all_alpha"]["problem"]["A"] = [["1", "0"], ["0", "0"]]

    add("psd_for_all_alpha_with_nonzero_A", "A_NOT_ZERO", a_not_zero)

    # -- controls for further consistency gates -------------------------------------------

    def set_in(path: list, value: Any):
        def mutate_fn(c: dict) -> None:
            node = c
            for key in path[:-1]:
                node = node[key]
            node[path[-1]] = value(node[path[-1]]) if callable(value) else value

        return mutate_fn

    golden1 = ["one_parameter", "irrational", "golden_ratio", "runs", 1]
    add(
        "algebraic_degree_changed",
        "ALGEBRAIC_POLYNOMIAL",
        set_in(golden1 + ["algebraic", "degree"], lambda x: x + 1),
    )
    add(
        "roots_in_enclosure_claimed_two",
        "ALGEBRAIC_ISOLATION",
        set_in(golden1 + ["algebraic", "roots_in_enclosure"], 2),
    )
    add(
        "pencil_expected_threshold_changed",
        "EXPECTED_MISMATCH",
        set_in(["one_parameter", "suite_a", "Q_MM", "expected_alpha_star"], "7/4"),
    )
    lam_box_1 = ["multi_parameter", "caps", "lam_box_1", "conditional_lower"]
    add(
        "box_dual_weight_negative",
        "DUAL_WEIGHT_NONPOSITIVE",
        set_in(lam_box_1 + ["weights", 0], lambda y: _bump("0", -F(y))),
    )
    add(
        "box_multiplier_on_alpha_upper_side",
        "BOX_MULTIPLIER_ON_FREE_SIDE",
        set_in(lam_box_1 + ["upper_mult", 0], "1"),
    )
    add("box_names_changed", "BOX_NAMES", set_in(lam_box_1 + ["box"], ["alpha_box"]))
    add(
        "farkas_weight_negative",
        "DUAL_WEIGHT_NONPOSITIVE",
        set_in(["multi_parameter", "infeasible", "farkas", "weights", 0], "-1"),
    )

    def exact_without_lower(c: dict) -> None:
        del c["multi_parameter"]["planted_small"][kn]["instances"][ix]["lower"]

    add("exact_without_dual_certificate", "MISSING_CERTIFICATE", exact_without_lower)
    add(
        "cap_named_on_exact",
        "CAP_ON_EXACT",
        set_in(["multi_parameter", "caps", "default_caps", "stats", "caps_fired"], ["max_rounds"]),
    )
    wide_enc = ["multi_parameter", "planted_wide", kn2, "instances", ix2]
    add(
        "cap_named_on_enclosure",
        "CAP_ON_ENCLOSURE",
        set_in(wide_enc + ["stats", "caps_fired"], ["max_rounds"]),
    )
    form_q = ["binary_forms", "quartic_x4_y4_x2y2"]
    add(
        "form_expected_threshold_changed",
        "EXPECTED_MISMATCH",
        set_in(form_q + ["expected_alpha_star"], "-1"),
    )
    add(
        "p_star_changed",
        "P_STAR",
        set_in(form_q + ["p_star", 0], lambda x: _bump(x, Fraction(1))),
    )
    add(
        "p_star_zero_flag_on_nonzero_form",
        "P_STAR",
        set_in(form_q + ["p_star_identically_zero"], True),
    )

    def zero_at_origin(c: dict) -> None:
        c["binary_forms"]["quartic_x4_y4_x2y2"]["rational_real_zeros"][0]["point"] = ["0", "0"]

    add("zero_at_the_origin", "ZERO_POINT_ORIGIN", zero_at_origin)
    add(
        "real_zero_count_changed",
        "REAL_ROOT_COUNT",
        set_in(form_q + ["distinct_real_zeros"], lambda x: x + 1),
    )

    def second_zero_on_zero_form(c: dict) -> None:
        form = c["binary_forms"]["quartic_p_star_zero"]
        form["rational_real_zeros"].append({"point": ["0", "1"], "a_value": "1"})

    add("zero_form_with_two_listed_points", "ZERO_SET", second_zero_on_zero_form)
    add(
        "zero_form_with_a_zero_count",
        "REAL_ROOT_COUNT",
        set_in(["binary_forms", "quartic_p_star_zero", "distinct_real_zeros"], 1),
    )
    add(
        "point_evaluation_not_a_dual_witness",
        "POINT_EVALUATION",
        set_in(["binary_forms", "quartic_x4_y4_cross", "dual_witness_point_evaluations"], [["1", "2"]]),
    )
    add(
        "polynomial_attached_to_unidentified_threshold",
        "THRESHOLD_IDENTIFICATION",
        lambda c: c["binary_forms"]["quartic_x4_y4_enclosure"].update(
            {"threshold_polynomial": c["binary_forms"]["quartic_sqrt2"]["threshold_polynomial"]}
        ),
    )
    add(
        "threshold_degree_changed",
        "THRESHOLD_POLYNOMIAL",
        set_in(["binary_forms", "quartic_sqrt2", "threshold_polynomial", "degree"], lambda x: x + 1),
    )
    return controls


def run_negative_controls(cert: dict, controls: list | None = None) -> dict:
    """Apply every mutation to a deep copy and require rejection with the expected error code.
    A mutation that is accepted raises CONTROL_NOT_REJECTED."""
    results = {}
    for name, code, mutate in negative_controls(cert) if controls is None else controls:
        tampered = copy.deepcopy(cert)
        mutate(tampered)
        try:
            check_certificate(tampered)
        except VerificationError as exc:
            got = str(exc).split(":")[0]
            require(
                got.startswith(code), "CONTROL_WRONG_REASON", f"{name}: expected {code}, got {exc}"
            )
            results[name] = got
            continue
        raise VerificationError(f"CONTROL_NOT_REJECTED: {name}")
    return results


def regenerate() -> str:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(REPO_ROOT)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    proc = subprocess.run(
        [sys.executable, "-B", "-m", "verge.lmi_lakatos"],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc.returncode == 0, "REGENERATION_FAILED", proc.stderr[-2000:])
    return proc.stdout


def load_certificate(path: Path) -> tuple[dict, str]:
    text = path.read_text(encoding="utf-8")
    return json.loads(text, parse_float=reject_float), text


def main(argv: list[str]) -> int:
    cert, text = load_certificate(CERT_PATH)
    summary = check_certificate(cert)
    controls = run_negative_controls(cert)
    out = {
        "verdict": "PASS",
        "summary": summary,
        "negative_controls_rejected": controls,
        "negative_controls_count": len(controls),
    }
    if "--skip-regeneration" in argv:
        out["regeneration"] = "SKIPPED"
    else:
        require(regenerate() == text, "REGENERATION_MISMATCH", "certificate.json is stale")
        out["regeneration"] = "BYTE_IDENTICAL"
    print(json.dumps(out, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except VerificationError as exc:
        print(f"VERIFICATION_FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
