"""
Suite M13 x M4: polynomial and conic Lakatos lifting in exact Q.

Extends the one-parameter rational pencil loop of `verge.lakatos` in four directions, all in
exact `int` / `fractions.Fraction` arithmetic:

  Part 1  Univariate tools over Q[x]: division, gcd, square-free part, Sturm sequences, exact
          real-root counting and isolation, rational-root detection without integer factoring
          and without a coefficient-size cutoff, simplest rational in an interval.
  Part 2  One-parameter pencils alpha*A + C (A PSD) with any real algebraic threshold: status
          EXACT (rational threshold, SOS certificate plus kernel vector) or ENCLOSURE (irrational
          threshold: simplest-rational bracket, refuting witness below, SOS certificate above,
          square-free integer polynomial and isolating interval of the threshold).
  Part 3  Several parameters G(alpha, lam) = alpha*A + C + sum_k lam_k*N_k: exact cutting-plane
          loop (exact LDL^T prover/refuter, integer-witness cuts, exact rational LP with Bland's
          rule), primal-dual certificates, explicit caps.
  Part 4  Sum-of-squares lifting of binary forms alpha*a(x,y) + c(x,y) through Gram matrices.

Nothing in this module fails silently: every cap that fires is named in the output.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from functools import reduce
import json
from math import gcd
from pathlib import Path
import sys

from verge.exact import frac_bits, frac_str, require
from verge.lakatos import (
    exact_det,
    exact_psd_or_refute_all,
    lagrange_poly,
    pencil_mat,
    primitive_int_vec,
    quad_eval,
    rref_basis,
    subspace_project,
    verify_sos_exact,
)

Matrix = list[list[Fraction]]
Vector = list[Fraction]

# --------------------------------------------------------------------------------------
# Part 1: exact univariate tools over Q[x]
# Polynomials are coefficient lists in ascending degree; the zero polynomial is [].
# --------------------------------------------------------------------------------------


def poly_trim(p: list) -> list[Fraction]:
    q = [Fraction(c) for c in p]
    while q and q[-1] == 0:
        q.pop()
    return q


def poly_degree(p: list) -> int:
    return len(poly_trim(p)) - 1


def poly_eval(p: list, x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_derivative(p: list) -> list[Fraction]:
    return poly_trim([Fraction(i) * Fraction(c) for i, c in enumerate(p)][1:])


def poly_divmod(a: list, b: list) -> tuple[list[Fraction], list[Fraction]]:
    """Quotient and remainder of a by b over Q (b nonzero)."""
    num = poly_trim(a)
    den = poly_trim(b)
    require(len(den) > 0, "poly_divmod: division by the zero polynomial")
    quo = [Fraction(0)] * max(len(num) - len(den) + 1, 0)
    rem = num[:]
    while len(rem) >= len(den):
        shift = len(rem) - len(den)
        fac = rem[-1] / den[-1]
        quo[shift] = fac
        for i, c in enumerate(den):
            rem[i + shift] -= fac * c
        rem.pop()
        while rem and rem[-1] == 0:
            rem.pop()
    return poly_trim(quo), rem


def poly_gcd(a: list, b: list) -> list[Fraction]:
    """Monic gcd over Q ([] when both arguments are zero)."""
    x = poly_trim(a)
    y = poly_trim(b)
    while y:
        _, r = poly_divmod(x, y)
        x, y = y, r
    if not x:
        return []
    lead = x[-1]
    return [c / lead for c in x]


def poly_primitive_int(p: list) -> list[int]:
    """Positive rational multiple of p with coprime integer coefficients (sign preserved)."""
    q = poly_trim(p)
    if not q:
        return []
    den = 1
    for c in q:
        den = den * c.denominator // gcd(den, c.denominator)
    ints = [int(c * den) for c in q]
    g = reduce(gcd, (abs(z) for z in ints), 0)
    return [z // g for z in ints]


def poly_squarefree_part(p: list) -> list[int]:
    """Primitive integer polynomial with positive leading coefficient and the same roots as p,
    each with multiplicity one: p / gcd(p, p')."""
    q = poly_trim(p)
    require(len(q) > 0, "poly_squarefree_part: zero polynomial")
    g = poly_gcd(q, poly_derivative(q))
    quo, rem = poly_divmod(q, g)
    require(not rem, "poly_squarefree_part: gcd does not divide")
    ints = poly_primitive_int(quo)
    if ints[-1] < 0:
        ints = [-z for z in ints]
    return ints


def int_poly_sign_at(ints: list[int], x: Fraction) -> int:
    """Sign of an integer-coefficient polynomial at a rational point (integer Horner scheme)."""
    if not ints:
        return 0
    x = Fraction(x)
    num, den = x.numerator, x.denominator
    acc = ints[-1]
    dpow = 1
    for c in reversed(ints[:-1]):
        dpow *= den
        acc = acc * num + c * dpow
    return (acc > 0) - (acc < 0)


def sturm_sequence(p: list) -> list[list[int]]:
    """Sturm sequence of the square-free part of p, every member scaled by a positive rational
    to a primitive integer polynomial (positive scaling does not change sign variations)."""
    s0 = poly_squarefree_part(p)
    seq = [s0]
    s1 = poly_primitive_int(poly_derivative(s0))
    if not s1:
        return seq
    seq.append(s1)
    while True:
        _, rem = poly_divmod(seq[-2], seq[-1])
        if not rem:
            break
        seq.append(poly_primitive_int([-c for c in rem]))
    return seq


def sign_variations_at(seq: list[list[int]], x: Fraction) -> int:
    signs = [s for s in (int_poly_sign_at(q, x) for q in seq) if s != 0]
    return sum(1 for i in range(1, len(signs)) if signs[i] != signs[i - 1])


def count_real_roots_between(p: list, lo: Fraction, hi: Fraction) -> int:
    """Number of distinct real roots of p in the half-open interval (lo, hi] (Sturm's theorem)."""
    require(Fraction(lo) <= Fraction(hi), "count_real_roots_between: lo > hi")
    seq = sturm_sequence(p)
    return sign_variations_at(seq, Fraction(lo)) - sign_variations_at(seq, Fraction(hi))


def cauchy_root_bound(p: list) -> Fraction:
    """Integer B >= 1 with |x| < B for every complex root x of p (Cauchy's bound)."""
    q = poly_trim(p)
    require(len(q) > 0, "cauchy_root_bound: zero polynomial")
    worst = Fraction(0)
    for c in q[:-1]:
        worst = max(worst, abs(c / q[-1]))
    return Fraction(1 + (worst.numerator + worst.denominator - 1) // worst.denominator)


def count_real_roots(p: list) -> int:
    """Number of distinct real roots of p."""
    if poly_degree(p) <= 0:
        return 0
    bound = cauchy_root_bound(p)
    return count_real_roots_between(p, -bound, bound)


def _isolate_squarefree(sf: list[int]) -> list[tuple[Fraction, Fraction]]:
    if len(sf) <= 1:
        return []
    seq = sturm_sequence(sf)
    cache: dict[Fraction, int] = {}

    def var(x: Fraction) -> int:
        if x not in cache:
            cache[x] = sign_variations_at(seq, x)
        return cache[x]

    bound = cauchy_root_bound(sf)
    raw: list[tuple[Fraction, Fraction]] = []
    stack = [(-bound, bound)]
    while stack:
        a, b = stack.pop()
        k = var(a) - var(b)
        if k == 0:
            continue
        if k == 1:
            raw.append((a, b))
            continue
        mid = (a + b) / 2
        stack.append((a, mid))
        stack.append((mid, b))
    raw.sort()

    out: list[tuple[Fraction, Fraction]] = []
    for a, b in raw:
        # exactly one root in (a, b]; normalise to an exact point or an open sign-change interval
        if int_poly_sign_at(sf, b) == 0:
            out.append((b, b))
            continue
        exact = None
        while int_poly_sign_at(sf, a) == 0:
            mid = (a + b) / 2
            if var(mid) - var(b) == 1:
                a = mid
            else:
                b = mid
                if int_poly_sign_at(sf, mid) == 0:
                    exact = mid
                    break
        if exact is not None:
            out.append((exact, exact))
            continue
        require(
            int_poly_sign_at(sf, a) * int_poly_sign_at(sf, b) < 0,
            "isolate_real_roots: isolating interval without a sign change",
        )
        out.append((a, b))
    return out


def isolate_real_roots(p: list) -> list[tuple[Fraction, Fraction]]:
    """Disjoint isolating intervals, in increasing order, one per distinct real root of p.

    Each entry is either (r, r) with r an exact rational root, or (lo, hi) with lo < hi, exactly
    one root in the open interval, and opposite nonzero signs of the square-free part at lo, hi.
    """
    return _isolate_squarefree(poly_squarefree_part(p))


def _refine_squarefree(
    sf: list[int], lo: Fraction, hi: Fraction, width: Fraction
) -> tuple[Fraction, Fraction]:
    lo, hi = Fraction(lo), Fraction(hi)
    if lo == hi:
        return (lo, hi)
    s_lo = int_poly_sign_at(sf, lo)
    require(s_lo != 0 and s_lo * int_poly_sign_at(sf, hi) < 0, "refine: no sign change")
    while hi - lo > width:
        mid = (lo + hi) / 2
        s_mid = int_poly_sign_at(sf, mid)
        if s_mid == 0:
            return (mid, mid)
        if s_mid == s_lo:
            lo = mid
        else:
            hi = mid
    return (lo, hi)


def refine_root_interval(
    p: list, lo: Fraction, hi: Fraction, width: Fraction
) -> tuple[Fraction, Fraction]:
    """Shrink an isolating interval from `isolate_real_roots` to width <= `width` by bisection
    (returns (r, r) if a bisection point is an exact root)."""
    require(Fraction(width) > 0, "refine_root_interval: width must be positive")
    return _refine_squarefree(poly_squarefree_part(p), lo, hi, Fraction(width))


def rational_roots_exact(p: list) -> list[Fraction]:
    """All rational roots of p, with no integer factoring and no coefficient-size cutoff.

    For the primitive integer polynomial c_0 + ... + c_n x^n with L = c_n the substitution
    y = L*x gives the monic integer polynomial q(y) = L^(n-1) * p(y/L), whose rational roots
    are integers (rational root theorem). The real roots of q are isolated, every isolating
    interval is bisected until it holds at most one integer, and that integer is tested exactly.
    """
    ints = poly_primitive_int(p)
    require(len(ints) > 0, "rational_roots_exact: zero polynomial")
    roots: set[Fraction] = set()
    while len(ints) > 1 and ints[0] == 0:
        roots.add(Fraction(0))
        ints = ints[1:]
    n = len(ints) - 1
    if n <= 0:
        return sorted(roots)
    if ints[-1] < 0:
        ints = [-z for z in ints]
    lead = ints[-1]
    monic = [ints[i] * lead ** (n - 1 - i) for i in range(n)] + [1]
    sfq = poly_squarefree_part(monic)
    require(sfq[-1] == 1, "rational_roots_exact: square-free part of a monic integer polynomial")
    for a, b in _isolate_squarefree(sfq):
        if a == b:
            require(a.denominator == 1, "rational_roots_exact: non-integer rational root of monic")
            roots.add(Fraction(a.numerator, lead))
            continue
        while True:
            k_min = a.numerator // a.denominator + 1
            k_max = -((-b.numerator) // b.denominator) - 1
            if k_max <= k_min:
                break
            a, b = _refine_squarefree(sfq, a, b, (b - a) / 2)
            if a == b:
                break
        if a == b:
            require(a.denominator == 1, "rational_roots_exact: non-integer rational root of monic")
            roots.add(Fraction(a.numerator, lead))
        elif k_max == k_min and int_poly_sign_at(sfq, Fraction(k_min)) == 0:
            roots.add(Fraction(k_min, lead))
    return sorted(roots)


def rational_root_in_interval(sf: list[int], lo: Fraction, hi: Fraction):
    """The rational root of a square-free integer polynomial inside one isolating interval
    (as returned by `isolate_real_roots`), or None if the isolated root is irrational.

    Same idea as `rational_roots_exact`, applied to one interval: a rational root is k/L with
    L the leading coefficient, so the interval is bisected until (L*lo, L*hi) holds at most
    one integer k, and k/L is tested exactly.
    """
    lo, hi = Fraction(lo), Fraction(hi)
    if lo == hi:
        return lo
    lead = abs(sf[-1])
    s_lo = int_poly_sign_at(sf, lo)
    require(s_lo != 0 and s_lo * int_poly_sign_at(sf, hi) < 0, "rational_root: no sign change")
    while True:
        a, b = lo * lead, hi * lead
        k_min = a.numerator // a.denominator + 1
        k_max = -((-b.numerator) // b.denominator) - 1
        if k_max < k_min:
            return None
        if k_max == k_min:
            cand = Fraction(k_min, lead)
            return cand if int_poly_sign_at(sf, cand) == 0 else None
        mid = (lo + hi) / 2
        s_mid = int_poly_sign_at(sf, mid)
        if s_mid == 0:
            return mid
        if s_mid == s_lo:
            lo = mid
        else:
            hi = mid


def simplest_rational_between(lo: Fraction, hi: Fraction) -> Fraction:
    """The rational with the smallest denominator in the open interval (lo, hi); among those the
    one of smallest absolute value (Stern-Brocot / continued-fraction descent).

    Iterative: one loop step per continued-fraction term, so the length of the expansion is not
    limited by the interpreter's recursion depth."""
    lo, hi = Fraction(lo), Fraction(hi)
    require(lo < hi, "simplest_rational_between: empty interval")
    if lo < 0 < hi:
        return Fraction(0)
    negate = hi <= 0
    if negate:
        lo, hi = -hi, -lo
    # now 0 <= lo < hi; peel off the common continued-fraction terms of lo and hi
    terms: list[int] = []
    while True:
        floor_lo = lo.numerator // lo.denominator
        if floor_lo + 1 < hi:
            value = Fraction(floor_lo + 1)
            break
        # no integer strictly inside: lo, hi lie in [floor_lo, floor_lo + 1]
        frac_lo = lo - floor_lo
        frac_hi = hi - floor_lo
        if frac_lo == 0:
            inv = 1 / frac_hi
            value = floor_lo + Fraction(1, inv.numerator // inv.denominator + 1)
            break
        terms.append(floor_lo)
        lo, hi = 1 / frac_hi, 1 / frac_lo
    for term in reversed(terms):
        value = term + 1 / value
    return -value if negate else value


# --------------------------------------------------------------------------------------
# Shared exact linear algebra
# --------------------------------------------------------------------------------------


def _check_symmetric(M: Matrix, label: str) -> None:
    n = len(M)
    require(n >= 1, f"{label}: empty matrix")
    for row in M:
        require(len(row) == n, f"{label}: matrix is not square")
    for i in range(n):
        for j in range(i):
            require(M[i][j] == M[j][i], f"{label}: matrix is not symmetric at ({i},{j})")


def _mat_vec(M: Matrix, v: Vector) -> Vector:
    return [sum((row[j] * v[j] for j in range(len(v)) if v[j] != 0), Fraction(0)) for row in M]


def lmi_matrix(alpha: Fraction, A: Matrix, C: Matrix, lam: Vector, Ns: list[Matrix]) -> Matrix:
    """G(alpha, lam) = alpha*A + C + sum_k lam_k*N_k."""
    n = len(A)
    G = [[alpha * A[i][j] + C[i][j] for j in range(n)] for i in range(n)]
    for lk, Nk in zip(lam, Ns):
        if lk != 0:
            for i in range(n):
                for j in range(n):
                    if Nk[i][j] != 0:
                        G[i][j] += lk * Nk[i][j]
    return G


def _solve_linear(aug: list[list[Fraction]], nunk: int):
    """Exact solution set of a linear system given as augmented rows [coefficients | rhs].
    Returns None if inconsistent, else (particular solution, basis of the homogeneous space)."""
    M = [[Fraction(x) for x in row] for row in aug]
    piv_cols: list[int] = []
    r = 0
    for c in range(nunk):
        piv = None
        for i in range(r, len(M)):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [x - fac * y for x, y in zip(M[i], M[r])]
        piv_cols.append(c)
        r += 1
    for i in range(r, len(M)):
        if M[i][nunk] != 0:
            return None
    x0 = [Fraction(0)] * nunk
    for i, c in enumerate(piv_cols):
        x0[c] = M[i][nunk]
    basis = []
    for f in range(nunk):
        if f in piv_cols:
            continue
        d = [Fraction(0)] * nunk
        d[f] = Fraction(1)
        for i, c in enumerate(piv_cols):
            d[c] = -M[i][f]
        basis.append(d)
    return x0, basis


def nullspace_basis(M: Matrix) -> list[Vector]:
    """Basis of {v : M v = 0} as primitive integer vectors."""
    ncols = len(M[0])
    sol = _solve_linear([list(row) + [Fraction(0)] for row in M], ncols)
    require(sol is not None, "nullspace_basis: homogeneous system reported inconsistent")
    return [primitive_int_vec(d) for d in sol[1]]


def _sos_rows(payload) -> list[dict]:
    return [{"weight": d, "linear_form": list(ell)} for d, ell in payload]


def _vec_key(v: Vector) -> tuple[int, ...]:
    return tuple(int(x) for x in v)


def _vec_bits(v: Vector) -> int:
    return max(abs(int(x)).bit_length() for x in v)


def _int_scaled_matrix(G: Matrix) -> list[list[int]]:
    """Positive integer multiple of G (common denominator cleared); signs of quadratic forms
    are unchanged."""
    den = 1
    for row in G:
        for x in row:
            den = den * x.denominator // gcd(den, x.denominator)
    return [[int(x * den) for x in row] for row in G]


def _int_quad(Gi: list[list[int]], v: list[int]) -> int:
    total = 0
    for i, vi in enumerate(v):
        if vi != 0:
            row = Gi[i]
            total += vi * sum(row[j] * vj for j, vj in enumerate(v) if vj != 0)
    return total


def _primitive_ints(v: list[int]) -> list[int]:
    g = reduce(gcd, (abs(x) for x in v), 0)
    out = [x // g for x in v] if g > 1 else list(v)
    for x in out:
        if x != 0:
            if x < 0:
                out = [-u for u in out]
            break
    return out


def shrink_witness(G: Matrix, w: Vector, scale_cap: int, keep: int = 3) -> list[Vector]:
    """DI-3 control for refuting witnesses.

    `w` is an integer vector with w^T G w < 0. Returns at most `keep` distinct primitive
    integer vectors, each still satisfying v^T G v < 0 exactly, obtained by rounding
    D * w / max|w_i| to integers: the coarsest refuting scale D <= scale_cap, the refuting scale
    with the smallest rounding error, and the finest refuting scale D <= scale_cap. If no scale
    up to the cap refutes, D is doubled until one does; the last resort is `w` itself.
    `scale_cap = 0` switches the rounding off (used as an ablation).
    """
    wi = _primitive_ints([int(x) for x in w])
    top = max(abs(x) for x in wi)
    Gi = _int_scaled_matrix(G)
    require(_int_quad(Gi, wi) < 0, "shrink_witness: input vector does not refute")
    if scale_cap < 1:
        # ablation: rounding disabled, the raw witness is used as it comes
        return [[Fraction(x) for x in wi]]
    found: list[tuple[int, int, list[int]]] = []
    seen: set[tuple[int, ...]] = set()

    def attempt(scale: int) -> bool:
        rounded = []
        err = 0
        for x in wi:
            mag = (2 * abs(x) * scale + top) // (2 * top)
            r = mag if x >= 0 else -mag
            rounded.append(r)
            err = max(err, abs(x * scale - r * top))
        if not any(rounded):
            return False
        cand = _primitive_ints(rounded)
        key = tuple(cand)
        if key in seen:
            return False
        seen.add(key)
        if _int_quad(Gi, cand) < 0:
            found.append((scale, err, cand))
            return True
        return False

    for scale in range(1, scale_cap + 1):
        if scale >= top:
            break
        attempt(scale)
    if not found:
        scale = 2 * scale_cap
        while scale < top:
            if attempt(scale):
                break
            scale *= 2
    if not found:
        return [[Fraction(x) for x in wi]]
    picks = [found[0], min(found, key=lambda t: (t[1], t[0])), found[-1]]
    out: list[Vector] = []
    keys: set[tuple[int, ...]] = set()
    for _, _, cand in picks:
        key = tuple(cand)
        if key not in keys and len(out) < keep:
            keys.add(key)
            out.append([Fraction(x) for x in cand])
    return out


# --------------------------------------------------------------------------------------
# Part 2: one-parameter pencils alpha*A + C with any real algebraic threshold
# --------------------------------------------------------------------------------------


def pencil_structure(A: Matrix) -> dict:
    """Facts about A that do not depend on C: PSD status (with certificate) and kernel basis."""
    _check_symmetric(A, "A")
    status, payload = exact_psd_or_refute_all(A)
    if status == "REFUTED":
        w = payload[0]
        require(quad_eval(A, w) < 0, "pencil_structure: invalid witness for A")
        return {"psd": False, "witness": w}
    require(verify_sos_exact(A, payload), "pencil_structure: SOS verification of A failed")
    return {
        "psd": True,
        "sos": _sos_rows(payload),
        "kernel": nullspace_basis(A),
        "zero": all(x == 0 for row in A for x in row),
    }


def pencil_det_poly(A: Matrix, C: Matrix) -> list[Fraction]:
    """det(alpha*A + C) as a polynomial in alpha (exact interpolation at 0..n)."""
    n = len(A)
    pts = [(Fraction(k), exact_det(pencil_mat(A, C, Fraction(k)))) for k in range(n + 1)]
    return poly_trim(lagrange_poly(pts))


def solve_pencil_raw(
    A: Matrix,
    C: Matrix,
    width: Fraction,
    scale_cap: int = 64,
    structure: dict | None = None,
    lean: bool = False,
) -> dict:
    """Threshold alpha* = inf{alpha : alpha*A + C PSD} for PSD A; values are Fractions.

    `lean=True` (used inside the multi-parameter loop) skips the two report-only items: the
    list of all rational roots of the determinant polynomial and the bisection baseline.
    """
    _check_symmetric(C, "C")
    require(len(A) == len(C), "solve_pencil: A and C differ in size")
    require(Fraction(width) > 0, "solve_pencil: width must be positive")
    width = Fraction(width)
    info = structure if structure is not None else pencil_structure(A)
    n = len(A)
    if not info["psd"]:
        w = info["witness"]
        return {
            "status": "OUT_OF_SCOPE_A_NOT_PSD",
            "vector": w,
            "vector_A_value": quad_eval(A, w),
        }
    if info["zero"]:
        status, payload = exact_psd_or_refute_all(C)
        if status == "CERTIFIED":
            require(verify_sos_exact(C, payload), "solve_pencil: SOS of C failed")
            return {"status": "PSD_FOR_ALL_ALPHA", "sos_of_C": _sos_rows(payload)}
        v = shrink_witness(C, payload[0], scale_cap)[0]
        return {
            "status": "NEVER_PSD",
            "kind": "NEGATIVE_ON_KER_A",
            "vector": v,
            "vector_C_value": quad_eval(C, v),
        }

    kernel = info["kernel"]
    common: list[Vector] = []
    if kernel:
        CK = subspace_project(C, kernel)
        status, payload = exact_psd_or_refute_all(CK)
        if status == "REFUTED":
            w = payload[0]
            v = primitive_int_vec(
                [sum(w[a] * kernel[a][i] for a in range(len(kernel))) for i in range(n)]
            )
            val = quad_eval(C, v)
            require(val < 0 and quad_eval(A, v) == 0, "solve_pencil: bad ker(A) witness")
            return {
                "status": "NEVER_PSD",
                "kind": "NEGATIVE_ON_KER_A",
                "vector": v,
                "vector_C_value": val,
            }
        for w in nullspace_basis(CK):
            v = primitive_int_vec(
                [sum(w[a] * kernel[a][i] for a in range(len(kernel))) for i in range(n)]
            )
            Cv = _mat_vec(C, v)
            if any(x != 0 for x in Cv):
                return {
                    "status": "NEVER_PSD",
                    "kind": "ISOTROPIC_KER_A_VECTOR",
                    "vector": v,
                    "C_times_vector": Cv,
                }
            common.append(v)

    if common:
        reduced = rref_basis(common)
        pivots = [next(i for i, x in enumerate(row) if x != 0) for row in reduced]
        keep = [j for j in range(n) if j not in pivots]
    else:
        keep = list(range(n))
    AJ = [[A[i][j] for j in keep] for i in keep]
    CJ = [[C[i][j] for j in keep] for i in keep]
    det_poly = pencil_det_poly(AJ, CJ)
    require(len(det_poly) >= 2, "solve_pencil: restricted determinant is constant")
    sf = poly_squarefree_part(det_poly)
    intervals = _isolate_squarefree(sf)
    require(len(intervals) >= 1, "solve_pencil: restricted determinant has no real root")
    top_lo, top_hi = intervals[-1]
    rational_top = rational_root_in_interval(sf, top_lo, top_hi)

    algebraic = {
        "polynomial": [Fraction(z) for z in sf],
        "degree": len(sf) - 1,
        "restricted_indices": keep,
        "common_kernel_basis": common,
    }
    if not lean:
        algebraic["rational_roots_of_polynomial"] = rational_roots_exact(sf)

    if rational_top is not None:
        alpha = rational_top
        M = pencil_mat(A, C, alpha)
        status, sos = exact_psd_or_refute_all(M)
        require(status == "CERTIFIED", "solve_pencil: largest determinant root is not PSD")
        require(verify_sos_exact(M, sos), "solve_pencil: SOS verification failed at alpha*")
        ker = nullspace_basis(pencil_mat(AJ, CJ, alpha))
        require(len(ker) >= 1, "solve_pencil: M(alpha*) is nonsingular")
        v = [Fraction(0)] * n
        for pos, j in enumerate(keep):
            v[j] = ker[0][pos]
        v_A = quad_eval(A, v)
        require(quad_eval(M, v) == 0 and v_A > 0, "solve_pencil: kernel vector check failed")
        return {
            "status": "EXACT",
            "alpha_star": alpha,
            "alpha_star_bits": frac_bits(alpha),
            "sos_at_alpha_star": _sos_rows(sos),
            "kernel_vector": v,
            "kernel_vector_A_value": v_A,
            "algebraic": algebraic,
        }

    prev_hi = intervals[-2][1] if len(intervals) >= 2 else None
    target = width / 8
    iso_lo, iso_hi = top_lo, top_hi
    while True:
        iso_lo, iso_hi = _refine_squarefree(sf, iso_lo, iso_hi, target)
        require(iso_lo < iso_hi, "solve_pencil: irrational root collapsed to a rational point")
        if prev_hi is None or iso_lo > prev_hi:
            break
        target = target / 2
    slack = (width - (iso_hi - iso_lo)) / 2
    win_lo = iso_lo - slack
    if prev_hi is not None and prev_hi > win_lo:
        win_lo = prev_hi
    lo = simplest_rational_between(win_lo, iso_lo)
    hi = simplest_rational_between(iso_hi, iso_hi + slack)
    require(hi - lo <= width, "solve_pencil: enclosure wider than requested")
    seq = sturm_sequence(sf)
    require(
        sign_variations_at(seq, lo) - sign_variations_at(seq, hi) == 1,
        "solve_pencil: enclosure does not isolate the threshold",
    )
    M_lo = pencil_mat(A, C, lo)
    st_lo, wit = exact_psd_or_refute_all(M_lo)
    require(st_lo == "REFUTED", "solve_pencil: lower end of the enclosure is PSD")
    v = shrink_witness(M_lo, wit[0], scale_cap)[0]
    v_val = quad_eval(M_lo, v)
    v_A = quad_eval(A, v)
    require(v_val < 0 and v_A >= 0, "solve_pencil: refuting witness check failed")
    M_hi = pencil_mat(A, C, hi)
    st_hi, sos = exact_psd_or_refute_all(M_hi)
    require(st_hi == "CERTIFIED", "solve_pencil: upper end of the enclosure is not PSD")
    require(verify_sos_exact(M_hi, sos), "solve_pencil: SOS verification failed at hi")

    algebraic["roots_in_enclosure"] = 1
    algebraic["isolating_interval"] = [iso_lo, iso_hi]
    out = {
        "status": "ENCLOSURE",
        "lo": lo,
        "hi": hi,
        "width_requested": width,
        "lo_bits": frac_bits(lo),
        "hi_bits": frac_bits(hi),
        "lo_window": [win_lo, iso_lo],
        "hi_window": [iso_hi, iso_hi + slack],
        "refuting_witness_at_lo": v,
        "witness_value_at_lo": v_val,
        "witness_A_value": v_A,
        "witness_entry_bits": _vec_bits(v),
        "sos_at_hi": _sos_rows(sos),
        "algebraic": algebraic,
    }
    if not lean:
        # what plain interval bisection from the Cauchy bound gives: halve the interval that
        # holds the largest root until it is no wider than requested and holds no other root
        # (the second condition matters only for wide requests; (bis_hi, bound] never holds
        # a root, so the number of roots in (bis_lo, bis_hi] is v_lo - v_top)
        bound = cauchy_root_bound(sf)
        bis_lo, bis_hi = -bound, bound
        v_top = sign_variations_at(seq, bound)
        v_lo = sign_variations_at(seq, bis_lo)
        while bis_hi - bis_lo > width or v_lo - v_top != 1:
            mid = (bis_lo + bis_hi) / 2
            v_mid = sign_variations_at(seq, mid)
            if v_mid - v_top >= 1:
                bis_lo, v_lo = mid, v_mid
            else:
                bis_hi = mid
        out["bisection_baseline"] = {
            "lo": bis_lo,
            "hi": bis_hi,
            "lo_bits": frac_bits(bis_lo),
            "hi_bits": frac_bits(bis_hi),
        }
    return out


# --------------------------------------------------------------------------------------
# Part 3: several parameters, exact cutting-plane loop
# --------------------------------------------------------------------------------------


class ExactCutLP:
    """Exact rational LP with rows that can be appended between solves:

        minimise cost.x  subject to  rows[i].x >= rhs[i],  lower[j] <= x[j] <= upper[j]

    (None = no bound on that side).

    Method: shift/split the variables to x' >= 0 and pass to the dual
    (maximise r.y subject to R^T y + s = c', y, s >= 0). The dual has one equation per x'
    variable and one column per row of the primal, so appending a primal row appends a dual
    column and the current basis stays feasible (warm start). The tableau simplex uses Bland's
    anti-cycling rule (lowest-index entering column, lowest-index leaving basic variable among
    the ratio ties). The initial slack basis s = c' must be feasible, i.e. the transformed cost
    must be nonnegative (true for "minimise alpha" with alpha bounded below, and for the zero
    cost with free variables); anything else is refused.

    `solve()` returns status OPTIMAL (primal point, value, multipliers y on the rows and on the
    bounds; the identity  sum_i y_i*rows[i] + lower_mult - upper_mult = cost,  primal
    feasibility and equality of primal and dual values are checked exactly before returning) or
    INFEASIBLE (a Farkas ray in the same layout with
    sum_i y_i*rows[i] + lower_mult - upper_mult = 0  and positive gain).
    """

    def __init__(self, cost: list, lower: list, upper: list) -> None:
        self.cost = [Fraction(c) for c in cost]
        self.lower = [None if v is None else Fraction(v) for v in lower]
        self.upper = [None if v is None else Fraction(v) for v in upper]
        self.nvar = len(self.cost)
        self.rows: list[list[Fraction]] = []
        self.rhs: list[Fraction] = []
        self.cols: list[tuple[int, int]] = []
        self.offset = [Fraction(0)] * self.nvar
        ub: list[tuple[int, int, Fraction]] = []
        for j in range(self.nvar):
            lo, up = self.lower[j], self.upper[j]
            if lo is not None:
                self.offset[j] = lo
                self.cols.append((j, 1))
                if up is not None:
                    require(up >= lo, "ExactCutLP: empty box")
                    ub.append((len(self.cols) - 1, j, up - lo))
            elif up is not None:
                self.offset[j] = up
                self.cols.append((j, -1))
            else:
                self.cols.append((j, 1))
                self.cols.append((j, -1))
        self.nrow = len(self.cols)
        # column layout: [slacks (nrow)] [upper-bound columns] [one column per primal row]
        self.T = [[Fraction(1 if r == q else 0) for q in range(self.nrow)] for r in range(self.nrow)]
        self.b: list[Fraction] = []
        for j, sg in self.cols:
            cr = sg * self.cost[j]
            require(cr >= 0, "ExactCutLP: slack basis is not dual feasible for this cost")
            self.b.append(cr)
        self.obj = [Fraction(0)] * self.nrow
        self.z = [Fraction(0)] * self.nrow
        self.basis = list(range(self.nrow))
        self.ub_cols: list[tuple[int, int]] = []
        self.pivots = 0
        for r, j, span in ub:
            col = [Fraction(0)] * self.nrow
            col[r] = Fraction(-1)
            self.ub_cols.append((self._append_column(col, -span), j))
        self.row_col_start = self.nrow + len(self.ub_cols)

    def _append_column(self, col: list[Fraction], coef: Fraction) -> int:
        # tableau column = B^-1 * col, and B^-1 is the slack block of the current tableau
        new = [
            sum((self.T[r][q] * col[q] for q in range(self.nrow) if col[q] != 0), Fraction(0))
            for r in range(self.nrow)
        ]
        # reduced cost = coef - prices . col with prices_q = -z[slack q]
        red = coef + sum((self.z[q] * col[q] for q in range(self.nrow) if col[q] != 0), Fraction(0))
        for r in range(self.nrow):
            self.T[r].append(new[r])
        self.obj.append(coef)
        self.z.append(red)
        return len(self.obj) - 1

    def add_row(self, row: list, rhs: Fraction) -> None:
        row = [Fraction(c) for c in row]
        require(len(row) == self.nvar, "ExactCutLP: row length")
        self.rows.append(row)
        self.rhs.append(Fraction(rhs))
        col = [sg * row[j] for j, sg in self.cols]
        coef = Fraction(rhs) - sum((row[j] * self.offset[j] for j in range(self.nvar)), Fraction(0))
        self._append_column(col, coef)

    def _run(self):
        T, b, z, basis = self.T, self.b, self.z, self.basis
        ncol = len(self.obj)
        while True:
            enter = None
            for q in range(ncol):
                if z[q] > 0:
                    enter = q
                    break
            if enter is None:
                return None
            leave = None
            best = None
            for r in range(self.nrow):
                if T[r][enter] > 0:
                    ratio = b[r] / T[r][enter]
                    if best is None or ratio < best or (ratio == best and basis[r] < basis[leave]):
                        best = ratio
                        leave = r
            if leave is None:
                ray = [Fraction(0)] * ncol
                ray[enter] = Fraction(1)
                for r in range(self.nrow):
                    ray[basis[r]] = -T[r][enter]
                return ray
            piv = T[leave][enter]
            T[leave] = [x / piv for x in T[leave]]
            b[leave] = b[leave] / piv
            pivot_row = T[leave]
            for r in range(self.nrow):
                if r != leave and T[r][enter] != 0:
                    fac = T[r][enter]
                    T[r] = [x - fac * y if y != 0 else x for x, y in zip(T[r], pivot_row)]
                    b[r] -= fac * b[leave]
            fac = z[enter]
            self.z = z = [x - fac * y if y != 0 else x for x, y in zip(z, pivot_row)]
            basis[leave] = enter
            self.pivots += 1

    def solve(self) -> dict:
        ray = self._run()
        ncol = len(self.obj)
        m = len(self.rows)
        nvar = self.nvar
        if ray is None:
            full = [Fraction(0)] * ncol
            for r in range(self.nrow):
                full[self.basis[r]] = self.b[r]
        else:
            full = ray
        require(all(v >= 0 for v in full), "ExactCutLP: negative multiplier")
        y = full[self.row_col_start :]
        lower_mult = [Fraction(0)] * nvar
        upper_mult = [Fraction(0)] * nvar
        for q, j in self.ub_cols:
            upper_mult[j] = full[q]
        for r, (j, _) in enumerate(self.cols):
            if self.lower[j] is not None:
                lower_mult[j] = full[r]
            elif self.upper[j] is not None:
                upper_mult[j] = full[r]
            else:
                require(full[r] == 0, "ExactCutLP: free variable carries a multiplier")
        target = [Fraction(0)] * nvar if ray is not None else self.cost
        for j in range(nvar):
            acc = lower_mult[j] - upper_mult[j]
            for i in range(m):
                if y[i] != 0:
                    acc += y[i] * self.rows[i][j]
            require(acc == target[j], "ExactCutLP: dual identity failed")
        dual_value = sum((y[i] * self.rhs[i] for i in range(m) if y[i] != 0), Fraction(0))
        for j in range(nvar):
            if lower_mult[j] != 0:
                dual_value += lower_mult[j] * self.lower[j]
            if upper_mult[j] != 0:
                dual_value -= upper_mult[j] * self.upper[j]
        if ray is not None:
            require(dual_value > 0, "ExactCutLP: Farkas ray without positive gain")
            return {
                "status": "INFEASIBLE",
                "y": y,
                "lower_mult": lower_mult,
                "upper_mult": upper_mult,
                "gain": dual_value,
                "pivots": self.pivots,
            }
        xprime = [-self.z[r] for r in range(self.nrow)]
        require(all(v >= 0 for v in xprime), "ExactCutLP: primal point violates x' >= 0")
        x = self.offset[:]
        for r, (j, sg) in enumerate(self.cols):
            x[j] += sg * xprime[r]
        for i in range(m):
            lhs = sum((self.rows[i][j] * x[j] for j in range(nvar)), Fraction(0))
            require(lhs >= self.rhs[i], "ExactCutLP: primal point violates a row")
        for j in range(nvar):
            require(self.lower[j] is None or x[j] >= self.lower[j], "ExactCutLP: lower bound")
            require(self.upper[j] is None or x[j] <= self.upper[j], "ExactCutLP: upper bound")
        value = sum((self.cost[j] * x[j] for j in range(nvar)), Fraction(0))
        require(value == dual_value, "ExactCutLP: primal and dual values differ")
        return {
            "status": "OPTIMAL",
            "x": x,
            "value": value,
            "y": y,
            "lower_mult": lower_mult,
            "upper_mult": upper_mult,
            "pivots": self.pivots,
        }


def exact_lp(cost: list, rows: list, rhs: list, lower: list, upper: list) -> dict:
    """One-shot exact LP (see `ExactCutLP`)."""
    lp = ExactCutLP(cost, lower, upper)
    for row, r in zip(rows, rhs):
        lp.add_row(row, r)
    return lp.solve()


DEFAULT_LMI_PARAMS = {
    "alpha_box": Fraction(1024),
    "lam_box": Fraction(64),
    "max_rounds": 60,
    "max_bits": 4000,
    "target_width": Fraction(1, 1000),
    "scale_cap": 32,
    "face_rounds": 25,
}


def _kernel_lift(A: Matrix, C: Matrix, Ns: list[Matrix], vectors: list[Vector]):
    """Solve G(alpha, lam) v = 0 for every given v as a linear system in (alpha, lam)."""
    n = len(A)
    aug = []
    for v in vectors:
        Av = _mat_vec(A, v)
        Cv = _mat_vec(C, v)
        Nv = [_mat_vec(Nk, v) for Nk in Ns]
        for r in range(n):
            aug.append([Av[r]] + [Nv[k][r] for k in range(len(Ns))] + [-Cv[r]])
    return _solve_linear(aug, 1 + len(Ns))


def _identity(n: int) -> Matrix:
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def solve_lmi_raw(
    A: Matrix,
    C: Matrix,
    Ns: list[Matrix],
    params: dict | None = None,
    stop_at: Fraction | None = None,
    depth: int = 0,
) -> dict:
    """alpha* = inf{alpha : exists lam with alpha*A + C + sum_k lam_k*N_k PSD}; Fractions inside.

    Statuses: EXACT_PRIMAL_DUAL, ENCLOSURE, NOT_CONVERGED, INFEASIBLE, UNBOUNDED_BELOW,
    OPTIMAL_WITHIN_BOX, ENCLOSURE_WITHIN_BOX, INFEASIBLE_WITHIN_BOX, OUT_OF_SCOPE_A_NOT_PSD.
    The three *_WITHIN_BOX statuses and every entry of stats["caps_fired"] mean that a cap
    limited the result; a lower bound that rests on a box bound is reported separately as
    "conditional_lower" and never as "lower".

    Cap names: "max_rounds", "max_bits", "alpha_box", "lam_box" for the main loop, and
    "face_rounds" for the round cap of a sub-search (the recession search and the face search
    run this function recursively with max_rounds = face_rounds). Every sub-search is recorded
    in stats["sub_searches"] with its status, its outcome (FOUND, EXCLUDED or UNDECIDED) and
    the caps it fired. For the statuses NOT_CONVERGED, OPTIMAL_WITHIN_BOX and
    ENCLOSURE_WITHIN_BOX every cap fired by a sub-search is also named in stats["caps_fired"],
    whether or not the sub-search was decided in spite of it (the outcome says which). The
    certificates of the other statuses do not depend on a sub-search, so there a capped
    sub-search appears in stats["sub_searches"] only.

    `stop_at` (internal use): return status TARGET_REACHED as soon as a certified PSD point with
    alpha <= stop_at is found. `depth` > 0 disables the recursive sub-solves.
    """
    prm = dict(DEFAULT_LMI_PARAMS)
    if params:
        unknown = sorted(set(params) - set(prm))
        require(not unknown, f"solve_lmi: unknown parameters {unknown}")
        prm.update(params)
    alpha_box = Fraction(prm["alpha_box"])
    lam_box = Fraction(prm["lam_box"])
    target_width = Fraction(prm["target_width"])
    scale_cap = int(prm["scale_cap"])
    require(alpha_box > 0 and lam_box > 0 and target_width > 0, "solve_lmi: bad parameters")
    _check_symmetric(A, "A")
    _check_symmetric(C, "C")
    n = len(A)
    K = len(Ns)
    require(len(C) == n, "solve_lmi: A and C differ in size")
    for k, Nk in enumerate(Ns):
        _check_symmetric(Nk, f"N[{k}]")
        require(len(Nk) == n, f"solve_lmi: N[{k}] differs in size")

    stats = {
        "rounds": 0,
        "cuts_total": 0,
        "lp_pivots_total": 0,
        "max_point_bits": 0,
        "max_cut_entry_bits": 0,
        "unrounded_witnesses_used": 0,
        "box_active_rounds": 0,
        "caps_fired": [],
        "sub_searches": [],
    }
    structure = pencil_structure(A)
    if not structure["psd"]:
        w = structure["witness"]
        return {
            "status": "OUT_OF_SCOPE_A_NOT_PSD",
            "vector": w,
            "vector_A_value": quad_eval(A, w),
            "stats": stats,
        }

    cuts: list[Vector] = []
    keys: set[tuple[int, ...]] = set()
    rows: list[list[Fraction]] = []
    rhs: list[Fraction] = []
    cut_lp = ExactCutLP(
        [Fraction(1)] + [Fraction(0)] * K,
        [-alpha_box] + [-lam_box] * K,
        [None] + [lam_box] * K,
    )
    state: dict = {"lower": None, "upper": None, "conditional": None}
    zero = [[Fraction(0)] * n for _ in range(n)]

    def add_cut(v: Vector) -> bool:
        key = _vec_key(v)
        if key in keys:
            return False
        keys.add(key)
        cuts.append(v)
        rows.append([quad_eval(A, v)] + [quad_eval(Nk, v) for Nk in Ns])
        rhs.append(-quad_eval(C, v))
        cut_lp.add_row(rows[-1], rhs[-1])
        stats["cuts_total"] = len(cuts)
        stats["max_cut_entry_bits"] = max(stats["max_cut_entry_bits"], _vec_bits(v))
        return True

    def box_names(lp: dict) -> list[str]:
        fired = []
        if lp["lower_mult"][0] != 0:
            fired.append("alpha_box")
        if any(v != 0 for v in lp["lower_mult"][1:] + lp["upper_mult"][1:]):
            fired.append("lam_box")
        return fired

    def finish(status: str, extra: dict) -> dict:
        if status in ("NOT_CONVERGED", "OPTIMAL_WITHIN_BOX", "ENCLOSURE_WITHIN_BOX"):
            for entry in stats["sub_searches"]:
                for name in entry["caps_fired"]:
                    if name not in stats["caps_fired"]:
                        stats["caps_fired"].append(name)
        out = {"status": status, "stats": stats}
        if status not in ("INFEASIBLE", "INFEASIBLE_WITHIN_BOX"):
            if state["lower"] is not None:
                out["lower"] = state["lower"]
            if state["upper"] is not None:
                out["upper"] = state["upper"]
        if status in ("OPTIMAL_WITHIN_BOX", "ENCLOSURE_WITHIN_BOX", "NOT_CONVERGED"):
            if state["conditional"] is not None:
                out["conditional_lower"] = state["conditional"]
        out.update(extra)
        return out

    def certified_point(alpha: Fraction, lam: Vector):
        G = lmi_matrix(alpha, A, C, lam, Ns)
        status, payload = exact_psd_or_refute_all(G)
        if status != "CERTIFIED":
            return None
        require(verify_sos_exact(G, payload), "solve_lmi: SOS verification failed")
        return {"alpha": alpha, "lam": list(lam), "sos": _sos_rows(payload)}

    def sub_params() -> dict:
        sub = dict(prm)
        sub["max_rounds"] = int(prm["face_rounds"])
        return sub

    def sub_search(search: str, sub_C: Matrix, sub_Ns: list[Matrix]) -> dict:
        """Minimise t subject to t*I + sub_C + sum_j s_j*sub_Ns[j] PSD, stopping at the first
        certified point with t <= 0, and record the search (it is never overwritten).

        FOUND: a certified point with t <= 0. EXCLUDED: a certified unconditional lower bound
        t > 0, so no such point exists. UNDECIDED: neither; then the sub-search stopped at a
        cap, and the caps are listed (its max_rounds is the parameter face_rounds)."""
        sub = solve_lmi_raw(_identity(len(sub_C)), sub_C, sub_Ns, sub_params(), Fraction(0), 1)
        if "upper" in sub and sub["upper"]["alpha"] <= 0:
            outcome = "FOUND"
        elif "lower" in sub and sub["lower"]["value"] > 0:
            outcome = "EXCLUDED"
        else:
            outcome = "UNDECIDED"
        fired = [
            "face_rounds" if name == "max_rounds" else name for name in sub["stats"]["caps_fired"]
        ]
        require(outcome != "UNDECIDED" or fired, "solve_lmi: undecided sub-search without a cap")
        stats["sub_searches"].append(
            {
                "search": search,
                "round": stats["rounds"],
                "status": sub["status"],
                "outcome": outcome,
                "caps_fired": fired,
            }
        )
        return sub if outcome == "FOUND" else {}

    def recession():
        """Search a direction (-1, mu) with -A + sum_k mu_k*N_k PSD (certified)."""
        neg_A = [[-v for v in row] for row in A]
        sub = sub_search("recession", neg_A, Ns)
        if not sub:
            return None
        mu = sub["upper"]["lam"]
        D = lmi_matrix(Fraction(-1), A, zero, mu, Ns)
        st_d, sos_d = exact_psd_or_refute_all(D)
        # t*I - A + sum mu_k N_k is PSD with t <= 0, so -A + sum mu_k N_k is PSD as well
        require(
            st_d == "CERTIFIED" and verify_sos_exact(D, sos_d),
            "solve_lmi: recession direction is not PSD",
        )
        return {"alpha_direction": Fraction(-1), "mu": mu, "sos": _sos_rows(sos_d)}

    def within_box(status: str, lp: dict) -> dict:
        stats["caps_fired"] = box_names(lp)
        if depth == 0:
            rec = recession()
            if rec is not None:
                return finish("UNBOUNDED_BELOW", {"recession": rec})
        return finish(status, {})

    for rnd in range(int(prm["max_rounds"])):
        stats["rounds"] = rnd + 1
        lp = cut_lp.solve()
        stats["lp_pivots_total"] = lp["pivots"]
        if lp["status"] == "INFEASIBLE":
            pure = all(v == 0 for v in lp["lower_mult"] + lp["upper_mult"])
            if not pure:
                unboxed = [None] * (K + 1)
                free = exact_lp([Fraction(0)] * (K + 1), rows, rhs, unboxed, unboxed)
                if free["status"] == "INFEASIBLE":
                    lp = free
                    pure = True
            if pure:
                support = [(cuts[i], lp["y"][i]) for i in range(len(cuts)) if lp["y"][i] > 0]
                return finish(
                    "INFEASIBLE",
                    {
                        "farkas": {
                            "witnesses": [v for v, _ in support],
                            "weights": [y for _, y in support],
                            "weighted_C_value": sum(
                                (y * quad_eval(C, v) for v, y in support), Fraction(0)
                            ),
                        }
                    },
                )
            stats["caps_fired"] = box_names(lp)
            support = [(cuts[i], lp["y"][i]) for i in range(len(cuts)) if lp["y"][i] > 0]
            return finish(
                "INFEASIBLE_WITHIN_BOX",
                {
                    "conditional_farkas": {
                        "witnesses": [v for v, _ in support],
                        "weights": [y for _, y in support],
                        "lower_mult": lp["lower_mult"],
                        "upper_mult": lp["upper_mult"],
                        "gain": lp["gain"],
                        "box": box_names(lp),
                    }
                },
            )

        x = lp["x"]
        alpha_lp, lam_lp = x[0], x[1:]
        pure = all(v == 0 for v in lp["lower_mult"] + lp["upper_mult"])
        support = [(cuts[i], lp["y"][i]) for i in range(len(cuts)) if lp["y"][i] > 0]
        bound = {
            "value": lp["value"],
            "witnesses": [v for v, _ in support],
            "weights": [y for _, y in support],
        }
        if pure:
            state["conditional"] = None
            if state["lower"] is None or lp["value"] >= state["lower"]["value"]:
                state["lower"] = bound
        else:
            stats["box_active_rounds"] += 1
            bound["lower_mult"] = lp["lower_mult"]
            bound["upper_mult"] = lp["upper_mult"]
            bound["box"] = box_names(lp)
            state["conditional"] = bound
        point_bits = max(frac_bits(c) for c in x)
        stats["max_point_bits"] = max(stats["max_point_bits"], point_bits)
        if point_bits > int(prm["max_bits"]):
            stats["caps_fired"] = ["max_bits"] + (box_names(lp) if not pure else [])
            return finish("NOT_CONVERGED", {})

        G = lmi_matrix(alpha_lp, A, C, lam_lp, Ns)
        status, payload = exact_psd_or_refute_all(G)
        if status == "CERTIFIED":
            require(verify_sos_exact(G, payload), "solve_lmi: SOS verification failed")
            state["upper"] = {"alpha": alpha_lp, "lam": list(lam_lp), "sos": _sos_rows(payload)}
            if pure:
                return finish("EXACT_PRIMAL_DUAL", {"alpha_star": alpha_lp, "route": "LP_VERTEX"})
            if stop_at is not None and alpha_lp <= stop_at:
                return finish("TARGET_REACHED", {})
            return within_box("OPTIMAL_WITHIN_BOX", lp)

        witnesses = payload
        for w in witnesses:
            require(quad_eval(G, w) < 0, "solve_lmi: invalid refuting witness")

        if pure and support:
            lifted = _kernel_lift(A, C, Ns, [v for v, _ in support])
            if lifted is not None:
                x0, family = lifted
                require(x0[0] == lp["value"], "solve_lmi: kernel lift changed alpha")
                point = certified_point(x0[0], x0[1:])
                route = "KERNEL_LIFT_UNIQUE" if not family else "KERNEL_LIFT_FACE"
                if point is None and family and depth == 0:
                    require(all(d[0] == 0 for d in family), "solve_lmi: face moves alpha")
                    reduced = rref_basis([v for v, _ in support])
                    pivots = [next(i for i, c in enumerate(row) if c != 0) for row in reduced]
                    keep = [j for j in range(n) if j not in pivots]
                    if keep:
                        G0 = lmi_matrix(x0[0], A, C, x0[1:], Ns)
                        sub_C = [[G0[i][j] for j in keep] for i in keep]
                        sub_Ns = []
                        for d in family:
                            Dm = lmi_matrix(Fraction(0), zero, zero, d[1:], Ns)
                            sub_Ns.append([[Dm[i][j] for j in keep] for i in keep])
                        sub = sub_search("face", sub_C, sub_Ns)
                        if sub:
                            xt = x0[:]
                            for tj, d in zip(sub["upper"]["lam"], family):
                                xt = [a + tj * c for a, c in zip(xt, d)]
                            point = certified_point(xt[0], xt[1:])
                if point is not None:
                    state["upper"] = point
                    return finish(
                        "EXACT_PRIMAL_DUAL", {"alpha_star": point["alpha"], "route": route}
                    )

        if stop_at is not None:
            point = certified_point(Fraction(stop_at), lam_lp)
            if point is not None:
                state["upper"] = point
                return finish("TARGET_REACHED", {})

        C_lam = lmi_matrix(Fraction(0), A, C, lam_lp, Ns)
        one = solve_pencil_raw(A, C_lam, target_width / 8, scale_cap, structure, True)
        extra: list[Vector] = []
        tangent = None
        cand = None
        if one["status"] == "EXACT":
            cand = {"alpha": one["alpha_star"], "lam": list(lam_lp), "sos": one["sos_at_alpha_star"]}
            extra.append(one["kernel_vector"])
            if _vec_bits(one["kernel_vector"]) <= 2 * scale_cap.bit_length():
                # exact tangent cut at a boundary point; kept unrounded while its entries are small
                tangent = primitive_int_vec(one["kernel_vector"])
        elif one["status"] == "ENCLOSURE":
            cand = {"alpha": one["hi"], "lam": list(lam_lp), "sos": one["sos_at_hi"]}
            extra.append(one["refuting_witness_at_lo"])
        elif one["status"] == "NEVER_PSD":
            extra.append(one["vector"])
        if cand is not None and (state["upper"] is None or cand["alpha"] < state["upper"]["alpha"]):
            state["upper"] = cand
        upper, lower = state["upper"], state["lower"]
        if upper is not None and lower is not None:
            require(lower["value"] <= upper["alpha"], "solve_lmi: certified bounds crossed")
            if lower["value"] == upper["alpha"]:
                return finish(
                    "EXACT_PRIMAL_DUAL",
                    {"alpha_star": upper["alpha"], "route": "UPPER_BOUND_MEETS_LOWER"},
                )
        if stop_at is not None:
            if upper is not None and upper["alpha"] <= stop_at:
                return finish("TARGET_REACHED", {})
        elif upper is not None:
            if lower is not None and upper["alpha"] - lower["value"] <= target_width * 7 / 8:
                # DI-3: report the simplest rationals in the remaining slack on either side
                slack = target_width / 16
                lo_s = simplest_rational_between(lower["value"] - slack, lower["value"])
                if frac_bits(lower["value"]) <= frac_bits(lo_s):
                    lo_s = lower["value"]
                hi_s = simplest_rational_between(upper["alpha"], upper["alpha"] + slack)
                if frac_bits(upper["alpha"]) <= frac_bits(hi_s):
                    hi_s = upper["alpha"]
                point = certified_point(hi_s, upper["lam"])
                require(point is not None, "solve_lmi: simplified upper bound is not PSD")
                state["upper"] = point
                return finish("ENCLOSURE", {"lo": lo_s, "hi": hi_s})
            if not pure and upper["alpha"] - lp["value"] <= target_width:
                return within_box("ENCLOSURE_WITHIN_BOX", lp)

        added = 0
        if tangent is not None and quad_eval(G, tangent) < 0 and add_cut(tangent):
            added += 1
        for w in list(witnesses) + extra:
            if quad_eval(G, w) >= 0:
                continue
            shrunk = shrink_witness(G, w, scale_cap)
            if _vec_bits(shrunk[0]) > scale_cap.bit_length() and _vec_key(shrunk[0]) == _vec_key(
                primitive_int_vec(list(w))
            ):
                stats["unrounded_witnesses_used"] += 1
            for v in shrunk:
                if add_cut(v):
                    added += 1
        require(added > 0, "solve_lmi: a refuted point produced no new cut")

    fired = ["max_rounds"]
    if state["conditional"] is not None:
        fired += state["conditional"]["box"]
    stats["caps_fired"] = fired
    return finish("NOT_CONVERGED", {})


# --------------------------------------------------------------------------------------
# Part 4: sum-of-squares lifting of binary forms
# A form of degree 2d is the list [f_0, ..., f_2d] with f_m the coefficient of x^(2d-m) y^m;
# the monomial vector is z = (x^d, x^(d-1) y, ..., y^d), so z_i z_j = x^(2d-i-j) y^(i+j).
# --------------------------------------------------------------------------------------


def binary_form_half_degree(coeffs: list) -> int:
    require(len(coeffs) >= 3 and len(coeffs) % 2 == 1, "binary form must have even degree >= 2")
    return (len(coeffs) - 1) // 2


def gram_of_form(coeffs: list) -> Matrix:
    """Near-diagonal Gram matrix Q with z^T Q z equal to the form."""
    d = binary_form_half_degree(coeffs)
    Q = [[Fraction(0)] * (d + 1) for _ in range(d + 1)]
    for m, f in enumerate(coeffs):
        f = Fraction(f)
        if m % 2 == 0:
            Q[m // 2][m // 2] = f
        else:
            i = (m - 1) // 2
            Q[i][i + 1] = f / 2
            Q[i + 1][i] = f / 2
    return Q


def form_of_gram(Q: Matrix) -> list[Fraction]:
    """Coefficients of z^T Q z (sums over the anti-diagonals of Q)."""
    d = len(Q) - 1
    out = [Fraction(0)] * (2 * d + 1)
    for i in range(d + 1):
        for j in range(d + 1):
            out[i + j] += Q[i][j]
    return out


def gram_null_basis(d: int) -> list[Matrix]:
    """Basis (d*(d-1)/2 matrices) of the symmetric N with z^T N z identically zero."""
    out = []
    for m in range(2 * d + 1):
        for i in range(0, d + 1):
            j = m - i
            if j > d or j - i < 2:
                continue
            N = [[Fraction(0)] * (d + 1) for _ in range(d + 1)]
            N[i][j] = Fraction(1)
            N[j][i] = Fraction(1)
            if m % 2 == 0:
                N[m // 2][m // 2] = Fraction(-2)
            else:
                h = (m - 1) // 2
                N[h][h + 1] = Fraction(-1)
                N[h + 1][h] = Fraction(-1)
            out.append(N)
    return out


def form_eval(coeffs: list, x0: Fraction, y0: Fraction) -> Fraction:
    deg = len(coeffs) - 1
    return sum(
        (Fraction(f) * Fraction(x0) ** (deg - m) * Fraction(y0) ** m for m, f in enumerate(coeffs)),
        Fraction(0),
    )


def _canonical_point(x0: Fraction, y0: Fraction) -> tuple[Fraction, Fraction]:
    pt = primitive_int_vec([Fraction(x0), Fraction(y0)])
    return (pt[0], pt[1])


def point_of_moment_vector(v: Vector):
    """If v is a nonzero multiple of z(x0, y0) for a rational point, return that point as a
    primitive integer pair (leading nonzero coordinate positive); otherwise None."""
    d = len(v) - 1
    if all(c == 0 for c in v):
        return None
    if v[0] == 0:
        if all(c == 0 for c in v[:-1]):
            return (Fraction(0), Fraction(1))
        return None
    t = Fraction(v[1]) / Fraction(v[0])
    for i in range(d + 1):
        if Fraction(v[i]) != Fraction(v[0]) * t**i:
            return None
    return _canonical_point(Fraction(1), t)


def binary_form_discriminant_poly(a: list, c: list) -> list[Fraction]:
    """Sylvester determinant (formal degrees 2d and 2d-1 in t) of p_alpha(1, t) =
    alpha*a(1, t) + c(1, t) and its t-derivative, as a polynomial in alpha.

    It vanishes at every alpha for which the form alpha*a + c has a repeated projective root,
    in particular at the nonnegativity threshold when that is finite.
    """
    a = [Fraction(x) for x in a]
    c = [Fraction(x) for x in c]
    deg = len(a) - 1
    size = 2 * deg - 1

    def sylvester(alpha: Fraction) -> Fraction:
        f = [alpha * a[m] + c[m] for m in range(deg + 1)]
        fd = [f[m] for m in range(deg, -1, -1)]
        gd = [m * f[m] for m in range(deg, 0, -1)]
        M = [[Fraction(0)] * size for _ in range(size)]
        for r in range(deg - 1):
            for k, coef in enumerate(fd):
                M[r][r + k] = coef
        for r in range(deg):
            for k, coef in enumerate(gd):
                M[deg - 1 + r][r + k] = coef
        return exact_det(M)

    pts = [(Fraction(k), sylvester(Fraction(k))) for k in range(size + 1)]
    return poly_trim(lagrange_poly(pts))


def circle_power_form(d: int) -> list[Fraction]:
    """Coefficients of (x^2 + y^2)^d."""
    row = [Fraction(1)]
    for _ in range(d):
        row = [u + v for u, v in zip([Fraction(0)] + row, row + [Fraction(0)])]
    return [row[m // 2] if m % 2 == 0 else Fraction(0) for m in range(2 * d + 1)]


def solve_binary_form_raw(
    a: list, c: list, params: dict | None = None, a_gram: Matrix | None = None
) -> dict:
    """SOS threshold of alpha*a + c for binary forms a, c of the same even degree.

    For status ENCLOSURE the key "threshold_identification" says what is known about the
    threshold as an algebraic number: DISCRIMINANT_ROOT (a = (x^2 + y^2)^d and the discriminant
    polynomial is not identically zero: "threshold_polynomial" is attached),
    DISCRIMINANT_IDENTICALLY_ZERO (a = (x^2 + y^2)^d but alpha*a + c has a repeated factor for
    every alpha, so the discriminant carries no information) or
    NOT_ATTEMPTED_A_NOT_CIRCLE_POWER (the argument that puts the threshold among the roots of
    the discriminant is only used for a = (x^2 + y^2)^d). In the last two cases the threshold
    is enclosed but not identified.
    """
    a = [Fraction(x) for x in a]
    c = [Fraction(x) for x in c]
    require(len(a) == len(c), "solve_binary_form: a and c differ in degree")
    d = binary_form_half_degree(a)
    A = a_gram if a_gram is not None else gram_of_form(a)
    C = gram_of_form(c)
    Ns = gram_null_basis(d)
    require(form_of_gram(A) == a, "lifting identity failed for a")
    require(form_of_gram(C) == c, "lifting identity failed for c")
    require(len(Ns) == d * (d - 1) // 2, "wrong number of null Gram matrices")
    for Nk in Ns:
        require(all(x == 0 for x in form_of_gram(Nk)), "null Gram matrix is not null")
    res = solve_lmi_raw(A, C, Ns, params)
    out = {
        "forms": {"degree": 2 * d, "a": a, "c": c},
        "gram": {"A": A, "C": C, "N": Ns},
        "lifting_identity_checked": True,
        "lmi": res,
    }
    if res["status"] == "ENCLOSURE":
        disc = binary_form_discriminant_poly(a, c) if a == circle_power_form(d) else None
        if disc is None:
            out["threshold_identification"] = "NOT_ATTEMPTED_A_NOT_CIRCLE_POWER"
        elif not disc:
            out["threshold_identification"] = "DISCRIMINANT_IDENTICALLY_ZERO"
        else:
            out["threshold_identification"] = "DISCRIMINANT_ROOT"
            sf = poly_squarefree_part(disc)
            lo, hi = res["lo"], res["hi"]
            at_lo = 1 if int_poly_sign_at(sf, lo) == 0 else 0
            rationals = [r for r in rational_roots_exact(sf) if lo <= r <= hi]
            out["threshold_polynomial"] = {
                "polynomial": [Fraction(z) for z in sf],
                "degree": len(sf) - 1,
                "real_roots_in_enclosure": count_real_roots_between(sf, lo, hi) + at_lo,
                "rational_roots_in_enclosure": rationals,
                "threshold_irrational": not rationals,
            }
    if res["status"] != "EXACT_PRIMAL_DUAL":
        return out
    alpha = res["alpha_star"]
    p_star = [alpha * ai + ci for ai, ci in zip(a, c)]
    out["p_star"] = p_star
    points: list[tuple[Fraction, Fraction]] = []
    if any(x != 0 for x in p_star):
        if p_star[-1] == 0:
            points.append((Fraction(0), Fraction(1)))
        for t in rational_roots_exact(p_star):
            points.append(_canonical_point(Fraction(1), t))
        out["distinct_real_zeros"] = count_real_roots(p_star) + (1 if p_star[-1] == 0 else 0)
    else:
        # c = -alpha* a: every point is a zero of p*; exhibit one where a is positive. The dual
        # certificate has sum y_i v_i^T A v_i = 1, so A != 0; A is PSD, so a = z^T A z is
        # nonnegative and not the zero form (z^T A z = 0 on the moment curve would force
        # A z = 0 for vectors z spanning Q^(d+1)), and one of the 2d + 1 points (1, t),
        # t = 0..2d, has a > 0 (a(1, t) is a nonzero polynomial of degree at most 2d in t).
        out["p_star_identically_zero"] = True
        for t in range(2 * d + 1):
            if form_eval(a, Fraction(1), Fraction(t)) > 0:
                points.append(_canonical_point(Fraction(1), Fraction(t)))
                break
        require(len(points) == 1, "solve_binary_form: p_star = 0 but no point with a > 0")
    zeros = []
    for x0, y0 in sorted(set(points)):
        a_val = form_eval(a, x0, y0)
        require(form_eval(p_star, x0, y0) == 0, "reported zero is not a zero of p_star")
        zeros.append({"point": [x0, y0], "a_value": a_val})
    dual_points = []
    for v in res["lower"]["witnesses"]:
        pt = point_of_moment_vector(v)
        if pt is not None:
            dual_points.append([pt[0], pt[1]])
    out["rational_real_zeros"] = zeros
    out["dual_witness_point_evaluations"] = dual_points
    out["sharp_for_nonnegativity"] = any(zr["a_value"] > 0 for zr in zeros)
    out["a_gram_sos"] = pencil_structure(A)["sos"]
    return out


# --------------------------------------------------------------------------------------
# JSON-ready public wrappers
# --------------------------------------------------------------------------------------


def to_jsonable(obj):
    """Fractions become "p/q" strings (integers as plain digit strings); containers recurse."""
    if isinstance(obj, bool) or obj is None or isinstance(obj, str):
        return obj
    if isinstance(obj, int):
        return obj
    if isinstance(obj, Fraction):
        return frac_str(obj)
    if isinstance(obj, dict):
        return {str(k): to_jsonable(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [to_jsonable(v) for v in obj]
    raise RuntimeError(f"to_jsonable: unsupported type {type(obj).__name__}")


def _fmat(M) -> Matrix:
    return [[Fraction(x) for x in row] for row in M]


def lmi_bit_report(res: dict) -> dict:
    """Bit sizes (numerator bits + denominator bits) of the reported bounds and certificates."""
    out: dict = {}
    if "alpha_star" in res:
        out["alpha_star"] = frac_bits(res["alpha_star"])
    if "lo" in res:
        out["lo"] = frac_bits(res["lo"])
    if "lower" in res:
        low = res["lower"]
        out["lower_certificate_value"] = frac_bits(low["value"])
        out["dual_weight_max"] = max((frac_bits(y) for y in low["weights"]), default=0)
        out["dual_witness_entry_max"] = max((_vec_bits(v) for v in low["witnesses"]), default=0)
    if "upper" in res:
        up = res["upper"]
        out["hi"] = frac_bits(up["alpha"])
        out["lam_max"] = max((frac_bits(x) for x in up["lam"]), default=0)
    return out


def solve_pencil(A, C, width=Fraction(1, 1000), scale_cap: int = 64) -> dict:
    """One-parameter pencil alpha*A + C; JSON-ready result including the problem data."""
    A, C = _fmat(A), _fmat(C)
    res = solve_pencil_raw(A, C, Fraction(width), scale_cap)
    return to_jsonable({"problem": {"A": A, "C": C}, **res})


def solve_lmi(A, C, Ns, params: dict | None = None) -> dict:
    """Multi-parameter problem alpha*A + C + sum_k lam_k*N_k; JSON-ready result."""
    A, C, Ns = _fmat(A), _fmat(C), [_fmat(Nk) for Nk in Ns]
    prm = dict(DEFAULT_LMI_PARAMS)
    if params:
        prm.update(params)
    res = solve_lmi_raw(A, C, Ns, params)
    return to_jsonable(
        {"problem": {"A": A, "C": C, "N": Ns}, "params": prm, "bits": lmi_bit_report(res), **res}
    )


def solve_binary_form(a, c, params: dict | None = None, a_gram=None) -> dict:
    """SOS lifting of the binary forms alpha*a + c; JSON-ready result."""
    prm = dict(DEFAULT_LMI_PARAMS)
    if params:
        prm.update(params)
    gram = _fmat(a_gram) if a_gram is not None else None
    res = solve_binary_form_raw(a, c, params, gram)
    return to_jsonable({"params": prm, "bits": lmi_bit_report(res["lmi"]), **res})


# --------------------------------------------------------------------------------------
# Deterministic certificate suite
# --------------------------------------------------------------------------------------


class _Lcg:
    """Small explicit linear congruential generator (fixed seeds, no clocks)."""

    def __init__(self, seed: int) -> None:
        self.state = (1103515245 * seed + 12345) & 0x7FFFFFFF

    def below(self, k: int) -> int:
        self.state = (1103515245 * self.state + 12345) & 0x7FFFFFFF
        return (self.state >> 12) % k

    def between(self, lo: int, hi: int) -> int:
        return lo + self.below(hi - lo + 1)


def _poly_mul(p: list, q: list) -> list[Fraction]:
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += Fraction(a) * Fraction(b)
    return out


def _poly_product(factors: list[list]) -> list[Fraction]:
    out = [Fraction(1)]
    for f in factors:
        out = _poly_mul(out, f)
    return out


def planted_instance(seed: int, K: int, spread: int = 3, n: int = 4) -> dict:
    """Planted problem with known optimum alpha0: a PSD matrix G0 of rank n-1 with integer
    kernel vector v0 (entries in [-spread, spread], one entry forced to 1), a positive definite
    A, integer N_k with v0^T N_k v0 = 0, and C := G0 - alpha0*A - sum_k lam0_k*N_k. Then
    (alpha0, lam0) is feasible and Y = v0 v0^T / (v0^T A v0) is a dual certificate for alpha0."""
    g = _Lcg(seed * 97 + K)
    i0 = g.below(n)
    v0 = [g.between(-spread, spread) for _ in range(n)]
    v0[i0] = 1
    ws = []
    for j in range(n):
        if j == i0:
            continue
        w = [0] * n
        w[j] = 1
        w[i0] = -v0[j]
        ws.append(w)
    G0 = [[Fraction(0)] * n for _ in range(n)]
    for idx, w in enumerate(ws):
        w2 = ws[(idx + 1) % len(ws)]
        r = g.between(-1, 1)
        mixed = [w[i] + r * w2[i] for i in range(n)]
        weight = g.between(1, 3)
        for i in range(n):
            for j in range(n):
                G0[i][j] += weight * mixed[i] * mixed[j]
    B = [[g.between(-1, 1) for _ in range(n)] for _ in range(n)]
    A = [
        [Fraction(sum(B[k][i] * B[k][j] for k in range(n)) + (1 if i == j else 0)) for j in range(n)]
        for i in range(n)
    ]
    Ns = []
    for _ in range(K):
        N = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                N[i][j] = N[j][i] = g.between(-2, 2)
        N[i0][i0] = 0
        N[i0][i0] = -sum(N[i][j] * v0[i] * v0[j] for i in range(n) for j in range(n))
        Ns.append(_fmat(N))
    alpha0 = Fraction(g.between(-9, 9), g.between(1, 4))
    lam0 = [Fraction(g.between(-6, 6), g.between(1, 3)) for _ in range(K)]
    C = [
        [G0[i][j] - alpha0 * A[i][j] - sum(lam0[k] * Ns[k][i][j] for k in range(K)) for j in range(n)]
        for i in range(n)
    ]
    v0f = [Fraction(x) for x in v0]
    return {
        "A": A,
        "C": C,
        "N": Ns,
        "alpha0": alpha0,
        "lam0": lam0,
        "kernel_vectors": [primitive_int_vec(v0f)],
        "dual_weights": [1 / quad_eval(A, v0f)],
    }


def planted_instance_rank2(seed: int, K: int, n: int = 4) -> dict:
    """Planted problem whose dual certificate needs two kernel vectors: G0 has rank n-2 with
    kernel span(v1, v2), and v1^T N_k v1 = -v2^T N_k v2 = s_k != 0, so that
    Y = (v1 v1^T + v2 v2^T) / (v1^T A v1 + v2^T A v2) is dual feasible but neither vector alone."""
    g = _Lcg(seed * 131 + K + 7)
    v1 = [g.between(-2, 2) for _ in range(n)]
    v2 = [g.between(-2, 2) for _ in range(n)]
    v1[0], v1[1] = 1, 0
    v2[0], v2[1] = 0, 1
    ws = []
    for j in range(2, n):
        w = [0] * n
        w[j] = 1
        w[0] = -v1[j]
        w[1] = -v2[j]
        ws.append(w)
    G0 = [[Fraction(0)] * n for _ in range(n)]
    for idx, w in enumerate(ws):
        w2 = ws[(idx + 1) % len(ws)]
        r = g.between(-1, 1) if idx == 0 and len(ws) > 1 else 0
        mixed = [w[i] + r * w2[i] for i in range(n)]
        weight = g.between(1, 3)
        for i in range(n):
            for j in range(n):
                G0[i][j] += weight * mixed[i] * mixed[j]
    B = [[g.between(-1, 1) for _ in range(n)] for _ in range(n)]
    A = [
        [Fraction(sum(B[k][i] * B[k][j] for k in range(n)) + (1 if i == j else 0)) for j in range(n)]
        for i in range(n)
    ]
    Ns = []
    for _ in range(K):
        N = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                N[i][j] = N[j][i] = g.between(-2, 2)
        s_k = g.between(1, 3)
        N[0][0] = 0
        N[1][1] = 0
        q1 = sum(N[i][j] * v1[i] * v1[j] for i in range(n) for j in range(n))
        q2 = sum(N[i][j] * v2[i] * v2[j] for i in range(n) for j in range(n))
        N[0][0] = s_k - q1
        N[1][1] = -s_k - q2
        Ns.append(_fmat(N))
    alpha0 = Fraction(g.between(-9, 9), g.between(1, 4))
    lam0 = [Fraction(g.between(-6, 6), g.between(1, 3)) for _ in range(K)]
    C = [
        [G0[i][j] - alpha0 * A[i][j] - sum(lam0[k] * Ns[k][i][j] for k in range(K)) for j in range(n)]
        for i in range(n)
    ]
    v1f = [Fraction(x) for x in v1]
    v2f = [Fraction(x) for x in v2]
    y = 1 / (quad_eval(A, v1f) + quad_eval(A, v2f))
    return {
        "A": A,
        "C": C,
        "N": Ns,
        "alpha0": alpha0,
        "lam0": lam0,
        "kernel_vectors": [primitive_int_vec(v1f), primitive_int_vec(v2f)],
        "dual_weights": [y, y],
    }


def _run_planted(inst: dict, params: dict | None) -> dict:
    A, C, Ns = inst["A"], inst["C"], inst["N"]
    G0 = lmi_matrix(inst["alpha0"], A, C, inst["lam0"], Ns)
    status, sos = exact_psd_or_refute_all(G0)
    require(status == "CERTIFIED" and verify_sos_exact(G0, sos), "planted point is not PSD")
    prm = dict(DEFAULT_LMI_PARAMS)
    if params:
        prm.update(params)
    res = solve_lmi_raw(A, C, Ns, params)
    alpha0 = inst["alpha0"]
    if res["status"] == "EXACT_PRIMAL_DUAL":
        require(res["alpha_star"] == alpha0, "planted optimum missed by an EXACT result")
    if "lower" in res:
        require(res["lower"]["value"] <= alpha0, "certified lower bound above the planted optimum")
    if "upper" in res:
        require(res["upper"]["alpha"] >= alpha0, "certified upper bound below the planted optimum")
    return {
        "problem": {"A": A, "C": C, "N": Ns},
        "planted": {
            "alpha0": alpha0,
            "lam0": inst["lam0"],
            "kernel_vectors": inst["kernel_vectors"],
            "dual_weights": inst["dual_weights"],
            "sos": _sos_rows(sos),
        },
        "params": prm,
        "bits": lmi_bit_report(res),
        **res,
    }


def _status_summary(runs: list[dict]) -> dict:
    counts: dict[str, int] = {}
    for r in runs:
        counts[r["status"]] = counts.get(r["status"], 0) + 1
    return {
        "instances": len(runs),
        "status_counts": {k: counts[k] for k in sorted(counts)},
        "rounds": [r["stats"]["rounds"] for r in runs],
        "cuts_total": [r["stats"]["cuts_total"] for r in runs],
        "max_point_bits": [r["stats"]["max_point_bits"] for r in runs],
        "max_cut_entry_bits": [r["stats"]["max_cut_entry_bits"] for r in runs],
        "caps_fired": [r["stats"]["caps_fired"] for r in runs],
        "capped_sub_searches": [
            sum(1 for e in r["stats"]["sub_searches"] if e["caps_fired"]) for r in runs
        ],
        "certified_gap": [
            r["upper"]["alpha"] - r["lower"]["value"] if "upper" in r and "lower" in r else None
            for r in runs
        ],
    }


def _planted_family(
    maker, seeds: list[int], params: dict | None, keep_certificates: bool = True
) -> dict:
    prm = dict(DEFAULT_LMI_PARAMS)
    if params:
        prm.update(params)
    out: dict = {"params": prm, "certificates_included": keep_certificates}
    for K in (1, 2, 3):
        runs = []
        for seed in seeds:
            run = _run_planted(maker(seed, K), params)
            run["seed"] = seed
            del run["params"]
            runs.append(run)
        summary = _status_summary(runs)
        if not keep_certificates:
            for run in runs:
                for key in ("lower", "upper", "conditional_lower"):
                    run.pop(key, None)
        out[f"K{K}"] = {"summary": summary, "instances": runs}
    return out


# (seed, K) of the small planted generator on which the default run ends ENCLOSURE although the
# planted optimum is rational: all such pairs among seeds 1-301, K = 1, 2, 3 (PROOF.md, 4.3)
SMALL_GENERATOR_ENCLOSURE_INSTANCES = [(92, 1), (132, 2), (164, 2), (280, 2)]


def _listed_family(pairs: list[tuple[int, int]], params: dict | None) -> dict:
    prm = dict(DEFAULT_LMI_PARAMS)
    if params:
        prm.update(params)
    runs = []
    for seed, K in pairs:
        run = _run_planted(planted_instance(seed, K), params)
        run["seed"] = seed
        run["K"] = K
        del run["params"]
        runs.append(run)
    return {"params": prm, "instances": runs}


def build_univariate_section() -> dict:
    big = 10**12
    m61, m89 = 2**61 - 1, 2**89 - 1
    cases = [
        (
            "large_coefficients",
            _poly_product([[-(big + 1), big], [7, 3 * 10**15], [-2, 0, 1]]),
        ),
        (
            "mersenne_ratio",
            _poly_product([[-m89, m61], [-1, -1, 0, 1]]),
        ),
        ("small_control", _poly_product([[-3, 2], [5, 1], [1, 0, 1]])),
        ("repeated_roots", _poly_product([[-1, 3]] * 2 + [[-4, 1]] * 3 + [[-3, 0, 1]])),
        ("no_rational_root", [1, 0, -10, 0, 1]),
    ]
    out_cases = {}
    for name, poly in cases:
        ints = poly_primitive_int(poly)
        roots = rational_roots_exact(poly)
        for r in roots:
            require(poly_eval(poly, r) == 0, f"{name}: reported root is not a root")
        intervals = [
            _refine_squarefree(poly_squarefree_part(poly), a, b, Fraction(1, 1000))
            for a, b in isolate_real_roots(poly)
        ]
        out_cases[name] = {
            "polynomial": [Fraction(z) for z in ints],
            "max_coefficient_bits": max(abs(z).bit_length() for z in ints),
            "rational_roots": roots,
            "distinct_real_roots": count_real_roots(poly),
            "isolating_intervals": [[a, b] for a, b in intervals],
        }
    simplest = []
    for lo, hi in [
        (Fraction(314, 100), Fraction(315, 100)),
        (Fraction(0), Fraction(1, 2)),
        (Fraction(-7, 3), Fraction(-9, 4)),
        (Fraction(1618033, 10**6), Fraction(1618034, 10**6)),
        (Fraction(-1, 3), Fraction(1, 7)),
        (Fraction(5, 2), Fraction(11, 2)),
        (Fraction(-11, 2), Fraction(-5, 2)),
        (Fraction(14142135, 10**7), Fraction(14142136, 10**7)),
    ]:
        simplest.append({"lo": lo, "hi": hi, "simplest": simplest_rational_between(lo, hi)})
    return {"rational_root_cases": out_cases, "simplest_rational_cases": simplest}


def suite_a_pencils() -> dict:
    """The three Suite A pencils of `verge.lakatos.build_suite_a` (same matrices)."""
    A1 = [[Fraction(1 if i == j == 0 else 0) for j in range(3)] for i in range(3)]
    C1 = _fmat([[0, -1, -1], [-1, 2, -2], [-1, -2, 3]])
    w_diag = [2, 3, 5, 7]
    A2 = [[Fraction(w_diag[i] if i == j else 0) for j in range(4)] for i in range(4)]
    C2 = [[Fraction(-1) for _ in range(4)] for _ in range(4)]
    u1, u2, u3 = [1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1]
    A3 = _identity(4)
    C3 = [
        [
            -(
                Fraction(1, 3) * u1[i] * u1[j]
                + Fraction(1, 5) * u2[i] * u2[j]
                + Fraction(7, 12) * u3[i] * u3[j]
            )
            for j in range(4)
        ]
        for i in range(4)
    ]
    return {
        "Q_Schur": (A1, C1, Fraction(9, 2)),
        "Q_WCS": (A2, C2, Fraction(247, 210)),
        "Q_MM": (A3, C3, Fraction(7, 3)),
    }


def large_coefficient_pencils() -> dict:
    """Pencils alpha*A + C with C = -alpha0*A + (rank-deficient PSD part), so that the threshold
    is the planted rational alpha0 and the determinant polynomial has integer coefficients far
    above 10^9 (at fd48e34 the cutoff of the divisor search in
    `verge.lakatos.exact_rational_roots`)."""
    a0 = Fraction(10**12 + 1, 10**12)
    A2 = _fmat([[2, 1], [1, 2]])
    w = [1, -3]
    C2 = [[-a0 * A2[i][j] + w[i] * w[j] for j in range(2)] for i in range(2)]
    b0 = Fraction(2**89 - 1, 2**61 - 1)
    A3 = _fmat([[2, 1, 0], [1, 3, 1], [0, 1, 2]])
    u1, u2 = [1, 0, -2], [0, 1, 1]
    C3 = [
        [-b0 * A3[i][j] + u1[i] * u1[j] + 5 * u2[i] * u2[j] for j in range(3)] for i in range(3)
    ]
    return {"rational_2x2": (A2, C2, a0), "mersenne_ratio_3x3": (A3, C3, b0)}


ENCLOSURE_WIDTHS = [Fraction(1, 10), Fraction(1, 1000), Fraction(1, 10**6), Fraction(1, 10**12)]


def build_one_parameter_section() -> dict:
    suite_a = {}
    for name, (A, C, expected) in suite_a_pencils().items():
        res = solve_pencil(A, C)
        require(res["status"] == "EXACT", f"{name}: expected status EXACT")
        require(res["alpha_star"] == frac_str(expected), f"{name}: threshold mismatch")
        res["expected_alpha_star"] = frac_str(expected)
        suite_a[name] = res

    def neg(rows: list) -> Matrix:
        return [[-Fraction(x) for x in row] for row in rows]

    P = _fmat([[1, 0, -1], [0, 1, -1]])

    def congruence(M2: Matrix) -> Matrix:
        return [
            [
                sum(P[a][i] * M2[a][b] * P[b][j] for a in range(2) for b in range(2))
                for j in range(3)
            ]
            for i in range(3)
        ]

    fib = _fmat([[0, 1], [1, 1]])
    irrational_problems = {
        "golden_ratio": (_identity(2), neg(fib)),
        "heptagon_cubic": (_identity(3), neg([[0, 1, 0], [1, 0, 1], [0, 1, 1]])),
        "path4_reducible_quartic": (
            _identity(4),
            neg([[0, 1, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 0]]),
        ),
        "singular_A": (
            _fmat([[1, 0, 0], [0, 1, 0], [0, 0, 0]]),
            _fmat([[0, -1, -1], [-1, -1, 0], [-1, 0, 2]]),
        ),
        "common_kernel_golden": (congruence(_identity(2)), congruence(neg(fib))),
    }
    irrational = {}
    for name, (A, C) in irrational_problems.items():
        runs = []
        for width in ENCLOSURE_WIDTHS:
            res = solve_pencil(A, C, width)
            require(res["status"] == "ENCLOSURE", f"{name}: expected status ENCLOSURE")
            runs.append(res)
        irrational[name] = {"problem": runs[0]["problem"], "runs": runs}

    degenerate_problems = {
        "rational_with_common_kernel": (
            congruence(_fmat([[2, 0], [0, 3]])),
            congruence(_fmat([[-1, -1], [-1, -1]])),
        ),
        "never_psd_negative_on_ker_A": (_fmat([[1, 0], [0, 0]]), _fmat([[0, 0], [0, -1]])),
        "never_psd_isotropic": (_fmat([[1, 0], [0, 0]]), _fmat([[0, 1], [1, 0]])),
        "psd_for_all_alpha": (_fmat([[0, 0], [0, 0]]), _fmat([[2, 1], [1, 2]])),
        "A_zero_C_indefinite": (_fmat([[0, 0], [0, 0]]), _fmat([[1, 0], [0, -1]])),
        "A_not_psd": (_fmat([[1, 0], [0, -1]]), _fmat([[1, 0], [0, 1]])),
    }
    degenerate = {name: solve_pencil(A, C) for name, (A, C) in degenerate_problems.items()}

    large = {}
    for name, (A, C, expected) in large_coefficient_pencils().items():
        res = solve_pencil(A, C)
        require(res["status"] == "EXACT", f"{name}: expected status EXACT")
        require(res["alpha_star"] == frac_str(expected), f"{name}: threshold mismatch")
        res["expected_alpha_star"] = frac_str(expected)
        large[name] = res
    return {
        "suite_a": suite_a,
        "irrational": irrational,
        "degenerate": degenerate,
        "large_coefficients": large,
    }


def build_multi_parameter_section() -> dict:
    def wide(seed: int, K: int) -> dict:
        return planted_instance(seed, K, 45)

    tight = {"target_width": Fraction(1, 10**9), "max_rounds": 40}
    ablation = {"scale_cap": 0, "max_bits": 1000}
    out = {
        "planted_small": _planted_family(planted_instance, list(range(1, 9)), None),
        "planted_rank2": _planted_family(planted_instance_rank2, list(range(1, 5)), None),
        "planted_wide": _planted_family(wide, list(range(1, 7)), None),
        "planted_wide_tight": _planted_family(wide, list(range(1, 4)), tight),
        "ablation_no_rounding": _planted_family(
            planted_instance, list(range(1, 5)), ablation, False
        ),
        # seeds 101.. are the held-out seeds of PROOF.md section 7 (a protocol that is stated
        # there, not evidenced by the history of this repository)
        "holdout_small": _planted_family(planted_instance, list(range(101, 107)), None),
        "holdout_wide": _planted_family(wide, list(range(101, 105)), None),
    }
    inst = planted_instance(1, 2)
    caps = {
        "max_bits_30": _run_planted(inst, {"max_bits": 30}),
        "max_rounds_3": _run_planted(inst, {"max_rounds": 3}),
        "lam_box_1": _run_planted(inst, {"lam_box": Fraction(1)}),
        "default_caps": _run_planted(inst, None),
    }
    require(caps["max_bits_30"]["stats"]["caps_fired"] == ["max_bits"], "max_bits cap not named")
    require(caps["max_rounds_3"]["stats"]["caps_fired"] == ["max_rounds"], "max_rounds cap not named")
    require("lam_box" in caps["lam_box_1"]["stats"]["caps_fired"], "lam_box cap not named")
    require("face_rounds" in caps["lam_box_1"]["stats"]["caps_fired"], "face_rounds cap not named")
    require(caps["default_caps"]["stats"]["caps_fired"] == [], "default run fired a cap")
    out["caps"] = caps
    # the four instances of the small generator that end ENCLOSURE at the default target width,
    # and the same four at target width 1/10^6
    out["small_generator_enclosures"] = _listed_family(SMALL_GENERATOR_ENCLOSURE_INSTANCES, None)
    out["small_generator_enclosures_tight"] = _listed_family(
        SMALL_GENERATOR_ENCLOSURE_INSTANCES, {"target_width": Fraction(1, 10**6)}
    )
    # inf alpha = 0 is not attained: [[alpha, 1], [1, lam]] is PSD iff alpha*lam >= 1, alpha > 0
    out["optimum_not_attained"] = solve_lmi(
        _fmat([[1, 0], [0, 0]]), _fmat([[0, 1], [1, 0]]), [_fmat([[0, 0], [0, 1]])]
    )
    # alpha* = -5000 lies below the default alpha_box of 1024
    out["optimum_below_alpha_box"] = solve_lmi(
        _fmat([[1, 0], [0, 1]]), _fmat([[5000, 0], [0, 5000]]), [_fmat([[0, 1], [1, 0]])]
    )
    for name in ("optimum_not_attained", "optimum_below_alpha_box"):
        require(out[name]["status"] == "OPTIMAL_WITHIN_BOX", f"{name}: wrong status")
    # feasible only for lam >= 100, which the default box [-64, 64] excludes
    out["infeasible_within_box"] = solve_lmi(
        _fmat([[1, 0], [0, 0]]), _fmat([[0, 0], [0, -100]]), [_fmat([[0, 0], [0, 1]])]
    )
    require(
        out["infeasible_within_box"]["status"] == "INFEASIBLE_WITHIN_BOX",
        "box-infeasible instance: wrong status",
    )
    out["infeasible"] = solve_lmi(
        _fmat([[1, 0, 0], [0, 0, 0], [0, 0, 0]]),
        _fmat([[0, 0, 0], [0, -1, 0], [0, 0, 0]]),
        [_fmat([[0, 0, 0], [0, 1, 0], [0, 0, -1]])],
    )
    out["unbounded"] = solve_lmi(
        _fmat([[1, 0], [0, 0]]), _fmat([[-1, 0], [0, -1]]), [_fmat([[1, 0], [0, 1]])]
    )
    out["A_not_psd"] = solve_lmi(
        _fmat([[1, 0], [0, -1]]), _fmat([[1, 0], [0, 1]]), [_fmat([[0, 1], [1, 0]])]
    )
    require(out["infeasible"]["status"] == "INFEASIBLE", "infeasible instance: wrong status")
    require(out["unbounded"]["status"] == "UNBOUNDED_BELOW", "unbounded instance: wrong status")
    require(out["A_not_psd"]["status"] == "OUT_OF_SCOPE_A_NOT_PSD", "A_not_psd: wrong status")
    return to_jsonable(out)


def binary_form_cases() -> dict:
    """name -> (a, c, expected threshold or None); coefficient of x^(2d-m) y^m at index m."""
    circle2 = [1, 0, 2, 0, 1]
    circle3 = [1, 0, 3, 0, 3, 0, 1]
    q3_star = _poly_product([[1, -2], [1, -2], [1, 1, 1]])
    s3_star = _poly_product([[1, -1], [1, -1], [1, 2], [1, 2], [1, 0, 1]])
    s4_star = _poly_product([[1, -3], [1, -3], [1, 0, 1, 0, 2]])
    # (x^2 + y^2)^2 * (alpha*(x^2 + y^2) - x^2 - x*y): repeated factor for every alpha
    double_factor = [-x for x in _poly_product([circle2, [1, 1, 0]])]
    return {
        "quartic_x4_y4_x2y2": ([0, 0, 1, 0, 0], [1, 0, 0, 0, 1], Fraction(-2)),
        "quartic_x4_y4_cross": ([1, 0, 0, 0, 1], [0, 1, 0, 1, 0], Fraction(1)),
        "quartic_planted_zero_2_1": (
            circle2,
            [q3_star[i] - Fraction(3, 5) * circle2[i] for i in range(5)],
            Fraction(3, 5),
        ),
        "sextic_circle_x2y2": (circle3, [0, 0, -1, 0, -1, 0, 0], Fraction(1, 4)),
        "sextic_x6_y6_x3y3": ([1, 0, 0, 0, 0, 0, 1], [0, 0, 0, -2, 0, 0, 0], Fraction(1)),
        "sextic_planted_two_zeros": (
            circle3,
            [s3_star[i] + Fraction(1, 2) * circle3[i] for i in range(7)],
            Fraction(-1, 2),
        ),
        "sextic_planted_one_zero": (
            circle3,
            [s4_star[i] - Fraction(2, 3) * circle3[i] for i in range(7)],
            Fraction(2, 3),
        ),
        "quartic_sqrt2": (circle2, [-1, -1, -1, -1, 0], None),
        "quartic_enclosure": (circle2, [-1, -1, 0, 0, 0], None),
        "sextic_enclosure": (circle3, [0, -1, 0, 0, 0, 1, 1], None),
        "quartic_infeasible": ([0, 0, 1, 0, 0], [-1, 0, 0, 0, 1], None),
        "quartic_p_star_zero": (circle2, [-2 * x for x in circle2], Fraction(2)),
        "quartic_x4_y4_enclosure": ([1, 0, 0, 0, 1], [0, -1, -1, 0, 0], None),
        "sextic_double_circle_factor": (circle3, double_factor, None),
    }


def build_binary_form_section() -> dict:
    out = {}
    for name, (a, c, expected) in binary_form_cases().items():
        res = solve_binary_form(a, c)
        if expected is not None:
            require(res["lmi"]["status"] == "EXACT_PRIMAL_DUAL", f"{name}: expected an exact result")
            require(res["lmi"]["alpha_star"] == frac_str(expected), f"{name}: threshold mismatch")
            res["expected_alpha_star"] = frac_str(expected)
        out[name] = res
    return out


def build_certificate() -> dict:
    return {
        "schema_version": "verge-m13-lmi-lakatos-v1",
        "oracle_discipline": "exact_Q_int_Fraction_zero_floats_zero_bare_asserts",
        "univariate": to_jsonable(build_univariate_section()),
        "one_parameter": build_one_parameter_section(),
        "multi_parameter": build_multi_parameter_section(),
        "binary_forms": build_binary_form_section(),
    }


def certificate_text(obj, indent: int = 0) -> str:
    """Deterministic JSON text: sorted keys, one key per line, lists of scalars on one line."""
    pad = " " * indent
    if isinstance(obj, dict):
        if not obj:
            return "{}"
        parts = [
            f"{pad} {json.dumps(k)}: {certificate_text(obj[k], indent + 1)}" for k in sorted(obj)
        ]
        return "{\n" + ",\n".join(parts) + "\n" + pad + "}"
    if isinstance(obj, list):
        if all(not isinstance(x, (dict, list)) for x in obj):
            return json.dumps(obj)
        parts = [f"{pad} {certificate_text(x, indent + 1)}" for x in obj]
        return "[\n" + ",\n".join(parts) + "\n" + pad + "]"
    return json.dumps(obj)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate the deterministic exact-Q certificate of the LMI Lakatos suite."
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Write the certificate JSON here instead of printing it to standard output.",
    )
    args = parser.parse_args(argv)
    text = certificate_text(build_certificate()) + "\n"
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text, encoding="utf-8")
    else:
        sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
