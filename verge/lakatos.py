"""
Suite A (M13): an exact Lakatos loop on symmetric matrix pencils M(alpha) = alpha*A + C.

exact_psd_or_refute_all decides by exact symmetric congruence (LDL^T) whether a symmetric
rational matrix is PSD, returning either an SOS certificate M = sum d_k ell_k ell_k^T
(d_k > 0) or primitive integer vectors v with v^T M v < 0. run_lakatos_loop uses such
refutations to raise a lower bound on alpha* = min{alpha : M(alpha) PSD} for PSD A, and
reports convergence only with a certificate that alpha* is exact. build_suite_a runs it
on fixed pencil families and writes everything a separate checker needs to re-derive the
reported numbers.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import permutations
from math import gcd

from verge.exact import frac_bits, frac_str, require


def quad_eval(M: list[list[Fraction]], v: list[Fraction]) -> Fraction:
    n = len(M)
    total = Fraction(0)
    for i in range(n):
        vi = v[i]
        if vi == 0:
            continue
        row = M[i]
        for j in range(n):
            if v[j] != 0 and row[j] != 0:
                total += vi * row[j] * v[j]
    return total


def primitive_int_vec(v: list[Fraction]) -> list[Fraction]:
    den = 1
    for x in v:
        den = den * x.denominator // gcd(den, x.denominator)
    ints = [int(x * den) for x in v]
    g = reduce(gcd, (abs(z) for z in ints if z != 0), 0)
    if g > 1:
        ints = [z // g for z in ints]
    for z in ints:
        if z != 0:
            if z < 0:
                ints = [-u for u in ints]
            break
    return [Fraction(z) for z in ints]


def rref_basis(vecs: list[list[Fraction]]) -> list[list[Fraction]]:
    if not vecs:
        return []
    n = len(vecs[0])
    M = [[Fraction(x) for x in row] for row in vecs]
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, len(M)):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = Fraction(1) / M[r][c]
        for j in range(c, n):
            M[r][j] *= inv
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                for j in range(c, n):
                    M[i][j] -= fac * M[r][j]
        r += 1
    return [primitive_int_vec(M[i]) for i in range(r)]


def basis_rank(vecs: list[list[Fraction]]) -> int:
    return len(rref_basis(vecs))


def _exact_scalar(x: object, label: str) -> Fraction:
    if isinstance(x, bool) or not isinstance(x, (int, Fraction)):
        raise RuntimeError(f"{label} must be an int or a Fraction, got {type(x).__name__}")
    return Fraction(x)


def _exact_symmetric_matrix(M: object, label: str) -> list[list[Fraction]]:
    """Copy M into Fractions after checking it is a square symmetric matrix of exact numbers."""
    if not isinstance(M, (list, tuple)):
        raise RuntimeError(f"{label} must be a list of rows")
    n = len(M)
    rows: list[list[Fraction]] = []
    for i, row in enumerate(M):
        if not isinstance(row, (list, tuple)) or len(row) != n:
            raise RuntimeError(f"{label} must be square: row {i} does not have {n} entries")
        rows.append([_exact_scalar(x, label) for x in row])
    for i in range(n):
        for j in range(i + 1, n):
            if rows[i][j] != rows[j][i]:
                raise RuntimeError(f"{label} must be symmetric: entries ({i},{j}) and ({j},{i}) differ")
    return rows


def exact_psd_or_refute_all(
    M: list[list[Fraction]],
) -> tuple[str, list[tuple[Fraction, list[Fraction]]] | list[list[Fraction]]]:
    """
    Decide exactly whether the symmetric matrix M is positive semidefinite.

    M must be square and symmetric with int or Fraction entries; anything else raises
    RuntimeError. The method is a symmetric congruence LDL^T that eliminates positive
    diagonal pivots, always taking the lowest remaining index with a positive diagonal.

    Returns:
      - ("CERTIFIED", [(d_k, ell_k), ...]) with every d_k > 0 and
        sum_k d_k ell_k ell_k^T == M exactly, so M is positive semidefinite.
      - ("REFUTED", [v_1, v_2, ...]) where every v_i is a primitive integer vector with
        v_i^T M v_i < 0, so M is not positive semidefinite.

    What the witness list is, and is not:
      - When positive pivots run out, the remaining block R has no positive diagonal
        entry. One witness is returned for each negative diagonal entry of R. Only if R
        has no negative diagonal entry (its diagonal is then all zero) is one witness
        returned for each non-zero off-diagonal entry of R.
      - The list is not a complete set of violating directions, the witnesses need not be
        linearly independent, and their number is not the number of negative eigenvalues.
        Examples: [[0,1,0],[1,0,0],[0,0,-1]] has two negative eigenvalues and gets one
        witness; [[-1,5],[5,-1]] has one negative eigenvalue and gets two witnesses.
    """
    R = _exact_symmetric_matrix(M, "M")
    n = len(R)
    rem = list(range(n))
    elim: list[tuple[int, Fraction, list[Fraction]]] = []
    while True:
        pos = [p for p in rem if R[p][p] > 0]
        if not pos:
            break
        p = pos[0]
        d = R[p][p]
        ell = [Fraction(0)] * n
        ell[p] = Fraction(1)
        others = [j for j in rem if j != p]
        for j in others:
            ell[j] = R[p][j] / d
        for i in others:
            for j in others:
                R[i][j] = R[i][j] - d * ell[i] * ell[j]
        elim.append((p, d, ell))
        rem = others

    witnesses: list[list[Fraction]] = []
    for p in rem:
        if R[p][p] < 0:
            v = [Fraction(0)] * n
            v[p] = Fraction(1)
            for ep, _, ell in reversed(elim):
                v[ep] = -sum(ell[j] * v[j] for j in range(n) if j != ep)
            witnesses.append(primitive_int_vec(v))

    if not witnesses:
        for idx_i, i in enumerate(rem):
            for j in rem[idx_i + 1 :]:
                if R[i][j] != 0:
                    v = [Fraction(0)] * n
                    v[i] = Fraction(1)
                    v[j] = Fraction(-1) if R[i][j] > 0 else Fraction(1)
                    for ep, _, ell in reversed(elim):
                        v[ep] = -sum(ell[k] * v[k] for k in range(n) if k != ep)
                    witnesses.append(primitive_int_vec(v))

    if witnesses:
        return ("REFUTED", witnesses)
    return ("CERTIFIED", [(d, ell) for _, d, ell in elim])


def verify_sos_exact(
    M: list[list[Fraction]], sos: list[tuple[Fraction, list[Fraction]]]
) -> bool:
    n = len(M)
    for d, ell in sos:
        if d <= 0 or len(ell) != n:
            return False
    for i in range(n):
        for j in range(n):
            acc = Fraction(0)
            for d, ell in sos:
                acc += d * ell[i] * ell[j]
            if acc != M[i][j]:
                return False
    return True


def exact_det(M: list[list[Fraction]]) -> Fraction:
    n = len(M)
    if n == 0:
        return Fraction(1)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for k in range(n):
        piv = None
        for r in range(k, n):
            if A[r][k] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            det = -det
        det *= A[k][k]
        for r in range(k + 1, n):
            fac = A[r][k] / A[k][k]
            for c in range(k, n):
                A[r][c] -= fac * A[k][c]
    return det


def poly_mul(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_add(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    m = max(len(p), len(q))
    res = [Fraction(0)] * m
    for i, a in enumerate(p):
        res[i] += a
    for i, b in enumerate(q):
        res[i] += b
    return res


def lagrange_poly(pts: list[tuple[Fraction, Fraction]]) -> list[Fraction]:
    poly = [Fraction(0)]
    for i, (xi, yi) in enumerate(pts):
        basis = [Fraction(1)]
        denom = Fraction(1)
        for j, (xj, _) in enumerate(pts):
            if i != j:
                basis = poly_mul(basis, [-xj, Fraction(1)])
                denom *= xi - xj
        scale = yi / denom
        poly = poly_add(poly, [c * scale for c in basis])
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def poly_eval_1d(coeffs: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


class ZeroPolynomialError(RuntimeError):
    """Raised when a root search is asked for the identically zero polynomial."""


def _poly_trim(p: list[Fraction]) -> list[Fraction]:
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def _scale_to_int_poly(p: list[Fraction]) -> list[int]:
    """Multiply p by a positive rational so that it becomes a primitive integer polynomial.

    The sign of every coefficient is kept, so sign evaluations are unchanged.
    """
    den = 1
    for c in p:
        den = den * c.denominator // gcd(den, c.denominator)
    ints = [c.numerator * (den // c.denominator) for c in p]
    g = reduce(gcd, (abs(z) for z in ints), 0)
    if g > 1:
        ints = [z // g for z in ints]
    return ints


def _poly_divmod(a: list[Fraction], b: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    b = _poly_trim([Fraction(c) for c in b])
    require(b[-1] != 0, "polynomial division by zero")
    r = _poly_trim([Fraction(c) for c in a])
    db = len(b) - 1
    if len(r) - 1 < db:
        return [Fraction(0)], r
    q = [Fraction(0)] * (len(r) - db)
    for shift in range(len(r) - 1 - db, -1, -1):
        coef = r[shift + db] / b[-1]
        q[shift] = coef
        if coef != 0:
            for i in range(db + 1):
                r[shift + i] -= coef * b[i]
    remainder = r[:db] if db > 0 else [Fraction(0)]
    return _poly_trim(q), _poly_trim(remainder)


def _poly_is_zero(p: list[Fraction]) -> bool:
    return all(c == 0 for c in p)


def _poly_gcd(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    a, b = _poly_trim(a), _poly_trim(b)
    while not _poly_is_zero(b):
        a, b = b, _poly_divmod(a, b)[1]
    return [Fraction(c) for c in _scale_to_int_poly(a)]


def _horner_int(p: list[int], x: int) -> int:
    acc = 0
    for c in reversed(p):
        acc = acc * x + c
    return acc


def _monic_squarefree_sturm(poly: list[Fraction]) -> tuple[int, list[int], list[list[int]]]:
    """Reduce a non-constant rational polynomial f to integer form for real-root work.

    With f scaled to a primitive integer polynomial a_0 + ... + a_d x^d (a_d > 0), the
    substitution y = a_d * x gives the monic integer polynomial
        g(y) = a_d^(d-1) f(y / a_d) = y^d + sum_{i<d} a_i a_d^(d-1-i) y^i,
    so every rational root of f is y / a_d for an integer root y of g. Returns a_d, the
    squarefree part s of g (monic, integer) and the Sturm sequence of s with every
    member scaled by a positive constant to a primitive integer polynomial.
    """
    ints = _scale_to_int_poly(_poly_trim([Fraction(c) for c in poly]))
    if ints[-1] < 0:
        ints = [-z for z in ints]
    d = len(ints) - 1
    require(d >= 1, "real-root reduction needs a non-constant polynomial")
    ad = ints[-1]
    g = [Fraction(ints[i] * ad ** (d - 1 - i)) for i in range(d)] + [Fraction(1)]
    dg = [Fraction(i) * g[i] for i in range(1, d + 1)]
    common = _poly_gcd(g, dg)
    sq_frac, rem = _poly_divmod(g, common)
    require(_poly_is_zero(rem), "squarefree division left a remainder")
    sq = _scale_to_int_poly(sq_frac)
    if sq[-1] < 0:
        sq = [-z for z in sq]
    require(sq[-1] == 1, "squarefree part of a monic integer polynomial must be monic")
    seq: list[list[int]] = [sq]
    if len(sq) > 1:
        seq.append(_scale_to_int_poly([Fraction(i * sq[i]) for i in range(1, len(sq))]))
        while True:
            r = _poly_divmod([Fraction(c) for c in seq[-2]], [Fraction(c) for c in seq[-1]])[1]
            if _poly_is_zero(r):
                break
            seq.append(_scale_to_int_poly([-c for c in r]))
    return ad, sq, seq


def _sign_variations(seq: list[list[int]], x: int) -> int:
    count = 0
    prev = 0
    for p in seq:
        v = _horner_int(p, x)
        if v == 0:
            continue
        s = 1 if v > 0 else -1
        if prev != 0 and s != prev:
            count += 1
        prev = s
    return count


def _sign_variations_at(seq: list[list[int]], num: int, den: int) -> int:
    """Sign variations of seq at the rational num/den (den > 0), by homogenised evaluation."""
    count = 0
    prev = 0
    for p in seq:
        acc = 0
        dpow = 1
        for c in reversed(p):
            acc = acc * num + c * dpow
            dpow *= den
        # acc = den^deg(p) * p(num/den), which has the sign of p(num/den) since den > 0.
        if acc == 0:
            continue
        s = 1 if acc > 0 else -1
        if prev != 0 and s != prev:
            count += 1
        prev = s
    return count


def _root_bound(sq: list[int]) -> int:
    """Cauchy bound: every root y of the monic polynomial sq satisfies |y| < bound."""
    if len(sq) <= 1:
        return 1
    return 1 + max(abs(c) for c in sq[:-1])


def exact_rational_roots(poly: list[Fraction]) -> list[Fraction]:
    """
    Every rational root of a polynomial with rational coefficients (lowest degree first),
    sorted ascending, each listed once.

    Method, exact and without factoring any coefficient: scale to a primitive integer
    polynomial, substitute y = a_d * x so that rational roots become integer roots of a
    monic integer polynomial g, take the squarefree part of g, and locate its real roots
    with Sturm sign-variation counts on integer intervals, halving each interval that
    holds a root until it has width one; the right end is then tested exactly. The number
    of halvings per root is about the bit length of the Cauchy root bound of g.

    A non-zero constant has no roots ([]). The identically zero polynomial raises
    ZeroPolynomialError, since every rational is a root of it.
    """
    coeffs = _poly_trim([Fraction(c) for c in poly])
    if _poly_is_zero(coeffs):
        raise ZeroPolynomialError("identically zero polynomial: every rational is a root")
    if len(coeffs) == 1:
        return []
    ad, sq, seq = _monic_squarefree_sturm(coeffs)
    bound = _root_bound(sq)
    found: list[int] = []
    stack = [(-bound, bound, _sign_variations(seq, -bound), _sign_variations(seq, bound))]
    while stack:
        a, b, va, vb = stack.pop()
        count = va - vb
        require(count >= 0, "Sturm count must be non-negative")
        if count == 0:
            continue
        if b - a == 1:
            if _horner_int(sq, b) == 0:
                found.append(b)
            continue
        mid = (a + b) // 2
        vm = _sign_variations(seq, mid)
        stack.append((a, mid, va, vm))
        stack.append((mid, b, vm, vb))
    return sorted(Fraction(y, ad) for y in found)


def largest_real_root(
    poly: list[Fraction], at_least: Fraction | None = None, refine_halvings: int = 0
) -> tuple[str, Fraction | None, Fraction | None, Fraction | None]:
    """
    Locate the largest real root of a non-zero rational polynomial exactly.

    Returns one of
      ("NONE", None, None, None)        no real root (above the search start, see below);
      ("RATIONAL", r, None, None)       the largest real root is the rational r;
      ("IRRATIONAL", None, lo, hi)      the largest real root is irrational and lies in
                                        the open interval (lo, hi); there is no root >= hi.
    If at_least is given the search starts just below it, so "NONE" then means that
    there is no real root >= at_least, and a returned root may still lie below at_least.
    In the irrational case the interval is first found with width 1/a_d and then halved
    refine_halvings more times. Raises ZeroPolynomialError for the zero polynomial.
    """
    coeffs = _poly_trim([Fraction(c) for c in poly])
    if _poly_is_zero(coeffs):
        raise ZeroPolynomialError("identically zero polynomial has no largest root")
    if len(coeffs) == 1:
        return ("NONE", None, None, None)
    ad, sq, seq = _monic_squarefree_sturm(coeffs)
    bound = _root_bound(sq)
    lo = -bound
    if at_least is not None:
        scaled = Fraction(at_least) * ad
        lo = max(lo, scaled.numerator // scaled.denominator - 1)
    if lo >= bound:
        return ("NONE", None, None, None)
    v_lo = _sign_variations(seq, lo)
    v_top = _sign_variations(seq, bound)
    if v_lo - v_top == 0:
        return ("NONE", None, None, None)
    # Exponential search upward from lo for an upper end with no root above it.
    step = 1
    hi = min(lo + step, bound)
    v_hi = _sign_variations(seq, hi)
    while v_hi - v_top > 0:
        lo, v_lo = hi, v_hi
        step *= 2
        hi = min(lo + step, bound)
        v_hi = _sign_variations(seq, hi)
    # Invariant: at least one root in (lo, hi], none in (hi, bound].
    while hi - lo > 1:
        mid = (lo + hi) // 2
        v_mid = _sign_variations(seq, mid)
        if v_mid - v_hi >= 1:
            lo, v_lo = mid, v_mid
        else:
            hi, v_hi = mid, v_mid
    if _horner_int(sq, hi) == 0:
        return ("RATIONAL", Fraction(hi, ad), None, None)
    # The largest root is in the open interval (lo, hi): no integer lies inside it.
    den = 1
    for _ in range(refine_halvings):
        lo, hi, den = 2 * lo, 2 * hi, 2 * den
        mid = lo + (hi - lo) // 2
        v_mid = _sign_variations_at(seq, mid, den)
        v_hi = _sign_variations_at(seq, hi, den)
        if v_mid - v_hi >= 1:
            lo = mid
        else:
            hi = mid
    return ("IRRATIONAL", None, Fraction(lo, den * ad), Fraction(hi, den * ad))


def _nullspace_basis(M: list[list[Fraction]]) -> list[list[Fraction]]:
    """Primitive integer basis of the right null space of M (exact RREF)."""
    rows = len(M)
    n = len(M[0]) if rows else 0
    R = [[Fraction(x) for x in row] for row in M]
    pivcols: list[int] = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, rows):
            if R[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        R[r], R[piv] = R[piv], R[r]
        inv = Fraction(1) / R[r][c]
        R[r] = [x * inv for x in R[r]]
        for i in range(rows):
            if i != r and R[i][c] != 0:
                fac = R[i][c]
                R[i] = [R[i][j] - fac * R[r][j] for j in range(n)]
        pivcols.append(c)
        r += 1
    basis: list[list[Fraction]] = []
    for f in range(n):
        if f in pivcols:
            continue
        v = [Fraction(0)] * n
        v[f] = Fraction(1)
        for i, pc in enumerate(pivcols):
            v[pc] = -R[i][f]
        basis.append(primitive_int_vec(v))
    return basis


def subspace_project(
    M: list[list[Fraction]], V: list[list[Fraction]]
) -> list[list[Fraction]]:
    m = len(V)
    n = len(M)
    return [
        [
            sum(V[a][i] * M[i][j] * V[b][j] for i in range(n) for j in range(n))
            for b in range(m)
        ]
        for a in range(m)
    ]


def pencil_mat(
    A: list[list[Fraction]], C: list[list[Fraction]], alpha: Fraction
) -> list[list[Fraction]]:
    n = len(A)
    return [[alpha * A[i][j] + C[i][j] for j in range(n)] for i in range(n)]


STRATEGIES = ("multimode_rref", "sequential_novel", "naive_first_only")
DEFAULT_BIT_CAP = 2000
# Larger caps would let witness entries outgrow Python's int-to-decimal-text limit.
MAX_BIT_CAP = 4000
# Extra halvings of the root interval when the threshold is shown to be irrational.
BRACKET_REFINE_HALVINGS = 32

# Statuses returned by run_lakatos_loop.
STATUS_CONVERGED = "CONVERGED"
STATUS_PSD_AT_START = "PSD_AT_START"
STATUS_NOT_RATIONAL = "THRESHOLD_NOT_RATIONAL"
STATUS_INFEASIBLE = "INFEASIBLE"
STATUS_BIT_CAP = "BIT_CAP_REACHED"
STATUS_MAX_STEPS = "MAX_STEPS_REACHED"

# Tightening modes recorded in each REFUTED trace entry.
MODE_DET_ROOT = "SUBSPACE_DET_ROOT"
MODE_CUT_ROOT_NOT_RATIONAL = "RAYLEIGH_CUT_SUBSPACE_ROOT_NOT_RATIONAL"
MODE_CUT_DET_ZERO = "RAYLEIGH_CUT_SUBSPACE_DET_ZERO"


def _int_list(v: list[Fraction]) -> list[int]:
    out = []
    for x in v:
        require(x.denominator == 1, "expected an integer vector")
        out.append(x.numerator)
    return out


_MAX_PRINT_BITS = 12000


def _printable(x: Fraction, vec: list[Fraction]) -> bool:
    """True when x and vec can be written as decimal text (Python limits int-to-str size)."""
    if x.numerator.bit_length() > _MAX_PRINT_BITS or x.denominator.bit_length() > _MAX_PRINT_BITS:
        return False
    return all(abs(c.numerator).bit_length() <= _MAX_PRINT_BITS for c in vec)


def _sos_json(sos: list[tuple[Fraction, list[Fraction]]]) -> list[dict]:
    return [
        {"weight": frac_str(d), "linear_form": [frac_str(c) for c in ell]} for d, ell in sos
    ]


def _require_psd_matrix(A: list[list[Fraction]], label: str) -> None:
    status, _ = exact_psd_or_refute_all(A)
    if status != "CERTIFIED":
        raise RuntimeError(
            f"{label} must be positive semidefinite (checked exactly). For an indefinite "
            "A the set of alpha with alpha*A + C PSD can be a bounded interval, and this "
            "method is not defined there."
        )


def _pick_witnesses(
    strategy: str, witnesses: list[list[Fraction]], V: list[list[Fraction]]
) -> list[int]:
    """Indices into witnesses of the ones the strategy uses this round."""
    if strategy == "multimode_rref":
        return list(range(len(witnesses)))
    if strategy == "sequential_novel":
        cur_rank = len(V)
        for idx, w in enumerate(witnesses):
            if basis_rank(V + [w]) > cur_rank:
                return [idx]
        return [0]
    return [0]


def _subspace_step(
    A: list[list[Fraction]],
    C: list[list[Fraction]],
    V: list[list[Fraction]],
    best_ray: Fraction,
    best_w: list[Fraction],
) -> dict:
    """
    One tightening step on the witness subspace V (rows: primitive integer basis).

    Requires A PSD. The sub-pencil M_V(alpha) = V M(alpha) V^T is first reduced by its
    common kernel ker(A_V) cap ker(C_V): the basis W used below spans the row space of
    [A_V; C_V], so the reduced pencil has no common kernel. Argument (not machine-checked):
    with A PSD and no common kernel, M_W(alpha) is singular for no alpha above its PSD
    threshold t_V, so if the reduced determinant is not identically zero, t_V is its
    largest real root, t_V >= best_ray, and t_V <= alpha* because M(alpha) PSD implies
    M_W(alpha) PSD.

    Returns a dict with "kind" one of
      "STEP"        next alpha found: "next_alpha", "boundary_vector" b with
                    b^T M(next_alpha) b == 0 and b^T A b > 0, "mode", "det_dim";
      "NOT_RATIONAL_FULL"  V is the whole space and the largest determinant root is
                    irrational: "root_interval" (lo, hi);
      "INFEASIBLE"  the sub-pencil is PSD for no alpha: "reason".
    """
    n = len(A)
    m = len(V)
    AV = subspace_project(A, V)
    CV = subspace_project(C, V)
    W = rref_basis([row for row in AV + CV if any(x != 0 for x in row)])
    if len(W) < m:
        basis = [
            primitive_int_vec([sum(W[r][a] * V[a][i] for a in range(m)) for i in range(n)])
            for r in range(len(W))
        ]
        AW = subspace_project(A, basis)
        CW = subspace_project(C, basis)
    else:
        basis = V
        AW, CW = AV, CV
    k = len(basis)
    pts = [(Fraction(t), exact_det(pencil_mat(AW, CW, Fraction(t)))) for t in range(k + 1)]
    poly = lagrange_poly(pts)
    base = {"det_dim": k, "common_kernel_dim": m - k}
    if _poly_is_zero(poly):
        out = dict(base)
        out.update(
            {"kind": "STEP", "mode": MODE_CUT_DET_ZERO, "next_alpha": best_ray, "boundary_vector": best_w}
        )
        return out
    kind, root, lo, hi = largest_real_root(
        poly, at_least=best_ray, refine_halvings=BRACKET_REFINE_HALVINGS if m == n else 0
    )
    below_cut = (
        kind == "NONE"
        or (kind == "RATIONAL" and root is not None and root < best_ray)
        or (kind == "IRRATIONAL" and hi is not None and hi <= best_ray)
    )
    if below_cut:
        out = dict(base)
        out.update({"kind": "INFEASIBLE", "reason": "NO_SUBSPACE_DET_ROOT_AT_OR_ABOVE_RAYLEIGH_CUT"})
        return out
    if kind == "RATIONAL" and root is not None:
        Mw = pencil_mat(AW, CW, root)
        st_sub, _ = exact_psd_or_refute_all(Mw)
        if st_sub != "CERTIFIED":
            out = dict(base)
            out.update({"kind": "INFEASIBLE", "reason": "LARGEST_SUBSPACE_DET_ROOT_NOT_PSD"})
            return out
        b_vec: list[Fraction] | None = None
        for u in _nullspace_basis(Mw):
            if quad_eval(AW, u) > 0:
                b_vec = primitive_int_vec(
                    [sum(u[r] * basis[r][i] for r in range(k)) for i in range(n)]
                )
                break
        require(b_vec is not None, "no kernel vector with positive A-norm at the determinant root")
        require(quad_eval(pencil_mat(A, C, root), b_vec) == 0, "boundary vector not on the null quadric")
        require(quad_eval(A, b_vec) > 0, "boundary vector has A-norm <= 0")
        out = dict(base)
        out.update({"kind": "STEP", "mode": MODE_DET_ROOT, "next_alpha": root, "boundary_vector": b_vec})
        return out
    if m == n:
        out = dict(base)
        out.update({"kind": "NOT_RATIONAL_FULL", "root_interval": (lo, hi)})
        return out
    out = dict(base)
    out.update(
        {"kind": "STEP", "mode": MODE_CUT_ROOT_NOT_RATIONAL, "next_alpha": best_ray, "boundary_vector": best_w}
    )
    return out


def run_lakatos_loop(
    A: list[list[Fraction]],
    C: list[list[Fraction]],
    alpha0: Fraction,
    strategy: str,
    max_steps: int = 12,
    bit_cap: int = DEFAULT_BIT_CAP,
) -> dict:
    """
    Tighten a lower bound on alpha* = min{alpha : alpha*A + C is PSD} from a start alpha0.

    Preconditions, checked exactly before any work (RuntimeError otherwise): A and C are
    square, symmetric, of the same size, with int or Fraction entries; A is positive
    semidefinite; strategy is one of STRATEGIES; 1 <= bit_cap <= MAX_BIT_CAP;
    frac_bits(alpha0) <= bit_cap. With A PSD the PSD set of the pencil is empty or a
    half-line [alpha*, oo).

    Each round evaluates M(alpha) exactly. If it is refuted, the strategy picks witnesses
    (all of them for 'multimode_rref'; one for the others: the first that enlarges the
    span V for 'sequential_novel', the first for 'naive_first_only'), adds them to V,
    and the next alpha is the PSD threshold of the sub-pencil on V when that is a
    rational determinant root, otherwise the largest Rayleigh cut -w^T C w / w^T A w of
    the picked witnesses. Every next alpha comes with a boundary vector b, b^T A b > 0,
    b^T M(next) b = 0, which proves that every smaller alpha is refuted.

    Returned "status":
      CONVERGED             M(alpha) is certified PSD (exact SOS) and the previous step's
                            boundary vector proves every smaller alpha refuted, so
                            alpha_star is exact. Carries alpha_star, sos_certificate,
                            sharpness_vector.
      PSD_AT_START          M(alpha0) is already PSD: alpha0 is only an upper bound; no
                            alpha_star is reported.
      THRESHOLD_NOT_RATIONAL V is the whole space and the largest real root of
                            det M(alpha) is irrational, so alpha* is irrational; the result
                            is a bracket, not alpha*.
      INFEASIBLE            no alpha makes M(alpha) PSD: a witness w with w^T A w = 0 and
                            w^T C w < 0, or the determinant argument in _subspace_step.
      BIT_CAP_REACHED       the next alpha would have more than bit_cap bits; it is not
                            evaluated. An abort, not a convergence statement.
      MAX_STEPS_REACHED     max_steps rounds were all refuted.
    max_alpha_bits is the largest frac_bits over the alphas actually evaluated.
    """
    if strategy not in STRATEGIES:
        raise RuntimeError(f"Unknown strategy {strategy!r}; expected one of {STRATEGIES}")
    A = _exact_symmetric_matrix(A, "A")
    C = _exact_symmetric_matrix(C, "C")
    if len(A) != len(C):
        raise RuntimeError("A and C must have the same size")
    if isinstance(max_steps, bool) or not isinstance(max_steps, int) or max_steps < 1:
        raise RuntimeError("max_steps must be a positive int")
    if isinstance(bit_cap, bool) or not isinstance(bit_cap, int) or not 1 <= bit_cap <= MAX_BIT_CAP:
        raise RuntimeError(f"bit_cap must be an int in 1..{MAX_BIT_CAP}")
    alpha = _exact_scalar(alpha0, "alpha0")
    if frac_bits(alpha) > bit_cap:
        raise RuntimeError("alpha0 has more bits than bit_cap")
    _require_psd_matrix(A, "A")

    V: list[list[Fraction]] = []
    trace: list[dict] = []
    max_alpha_bits = 0
    boundary: list[Fraction] | None = None

    def finish(status: str, extra: dict) -> dict:
        res = {
            "strategy": strategy,
            "status": status,
            "converged": status == STATUS_CONVERGED,
            "tightening_steps": sum(1 for e in trace if e["verdict"] == "REFUTED"),
            "max_alpha_bits": max_alpha_bits,
            "subspace_dim_reached": len(V),
            "bit_cap": bit_cap,
            "max_steps": max_steps,
            "trace": trace,
        }
        res.update(extra)
        return res

    for step in range(max_steps):
        M = pencil_mat(A, C, alpha)
        max_alpha_bits = max(max_alpha_bits, frac_bits(alpha))
        status, payload = exact_psd_or_refute_all(M)
        if status == "CERTIFIED":
            sos = payload  # type: ignore[assignment]
            if not verify_sos_exact(M, sos):  # type: ignore[arg-type]
                raise RuntimeError("internal error: SOS reconstruction failed")
            trace.append(
                {
                    "step": step,
                    "alpha": frac_str(alpha),
                    "alpha_bits": frac_bits(alpha),
                    "verdict": "CERTIFIED",
                    "sos_terms": len(sos),
                }
            )
            if step == 0:
                return finish(
                    STATUS_PSD_AT_START,
                    {"upper_bound": frac_str(alpha), "upper_bound_sos": _sos_json(sos)},  # type: ignore[arg-type]
                )
            require(boundary is not None, "internal error: no boundary vector for a certified step")
            return finish(
                STATUS_CONVERGED,
                {
                    "alpha_star": frac_str(alpha),
                    "sos_certificate": _sos_json(sos),  # type: ignore[arg-type]
                    "sharpness_vector": _int_list(boundary),  # type: ignore[arg-type]
                },
            )

        witnesses = payload  # type: ignore[assignment]
        require(len(witnesses) >= 1, "REFUTED must provide at least one witness")
        values = [quad_eval(M, w) for w in witnesses]  # type: ignore[arg-type]
        for val in values:
            if not val < 0:
                raise RuntimeError("internal error: refutation witness is not strictly negative")
        picked_idx = _pick_witnesses(strategy, witnesses, V)  # type: ignore[arg-type]
        picked = [witnesses[i] for i in picked_idx]  # type: ignore[index]

        entry = {
            "step": step,
            "alpha": frac_str(alpha),
            "alpha_bits": frac_bits(alpha),
            "verdict": "REFUTED",
            "witnesses": [_int_list(w) for w in witnesses],  # type: ignore[arg-type]
            "witness_values": [frac_str(v) for v in values],
            "picked": picked_idx,
        }

        rays: list[tuple[Fraction, list[Fraction]]] = []
        for w in picked:
            wAw = quad_eval(A, w)
            if wAw == 0:
                # w^T M(alpha) w = w^T C w < 0 for every alpha: infeasible.
                entry["zero_a_norm_witness"] = _int_list(w)
                trace.append(entry)
                return finish(
                    STATUS_INFEASIBLE,
                    {"infeasible_reason": "WITNESS_WITH_ZERO_A_NORM", "infeasibility_witness": _int_list(w)},
                )
            rays.append((-quad_eval(C, w) / wAw, w))
        best_ray, best_w = rays[0]
        for ray, w in rays[1:]:
            if ray > best_ray:
                best_ray, best_w = ray, w
        if not best_ray > alpha:
            raise RuntimeError("internal error: Rayleigh cut does not advance alpha")

        V = rref_basis(V + picked)
        info = _subspace_step(A, C, V, best_ray, best_w)
        entry.update(
            {
                "primary_witness": _int_list(best_w),
                "rayleigh_cut": frac_str(best_ray),
                "subspace_dim": len(V),
                "det_dim": info["det_dim"],
                "common_kernel_dim": info["common_kernel_dim"],
            }
        )
        if info["kind"] == "INFEASIBLE":
            entry["tighten_mode"] = "NONE"
            trace.append(entry)
            return finish(
                STATUS_INFEASIBLE,
                {
                    "infeasible_reason": info["reason"],
                    "best_refuted_alpha": frac_str(alpha),
                    "best_refuted_witness": _int_list(best_w),
                },
            )
        if info["kind"] == "NOT_RATIONAL_FULL":
            lo, hi = info["root_interval"]
            entry["tighten_mode"] = "NONE"
            entry["largest_det_root_interval"] = [frac_str(lo), frac_str(hi)]
            trace.append(entry)
            bracket_lo, bracket_lo_w = alpha, best_w
            if lo > alpha and frac_bits(lo) <= bit_cap:
                st_lo, w_lo = exact_psd_or_refute_all(pencil_mat(A, C, lo))
                require(st_lo == "REFUTED", "internal error: M refuted below the threshold root expected")
                bracket_lo, bracket_lo_w = lo, w_lo[0]  # type: ignore[assignment]
            extra = {
                "bracket_lo": frac_str(bracket_lo),
                "bracket_lo_witness": _int_list(bracket_lo_w),  # type: ignore[arg-type]
                "largest_det_root_interval": [frac_str(lo), frac_str(hi)],
            }
            if frac_bits(hi) <= bit_cap:
                M_hi = pencil_mat(A, C, hi)
                st_hi, sos_hi = exact_psd_or_refute_all(M_hi)
                if st_hi != "CERTIFIED":
                    return finish(
                        STATUS_INFEASIBLE,
                        {
                            "infeasible_reason": "REFUTED_ABOVE_LARGEST_DET_ROOT",
                            "best_refuted_alpha": frac_str(alpha),
                            "best_refuted_witness": _int_list(best_w),
                            "refuted_above_root_at": frac_str(hi),
                        },
                    )
                require(verify_sos_exact(M_hi, sos_hi), "internal error: SOS at bracket end")  # type: ignore[arg-type]
                extra["bracket_hi"] = frac_str(hi)
                extra["bracket_hi_sos"] = _sos_json(sos_hi)  # type: ignore[arg-type]
            else:
                extra["bracket_hi"] = None
            return finish(STATUS_NOT_RATIONAL, extra)

        chosen = info["next_alpha"]
        boundary = info["boundary_vector"]
        printable = _printable(chosen, boundary)  # type: ignore[arg-type]
        entry.update(
            {
                "next_alpha": frac_str(chosen) if printable else None,
                "next_alpha_bits": frac_bits(chosen),
                "tighten_mode": info["mode"],
                "boundary_vector": _int_list(boundary) if printable else None,  # type: ignore[arg-type]
            }
        )
        trace.append(entry)
        if frac_bits(chosen) > bit_cap:
            return finish(
                STATUS_BIT_CAP,
                {
                    "best_refuted_alpha": frac_str(alpha),
                    "best_refuted_witness": _int_list(best_w),
                    "candidate_alpha_bits": frac_bits(chosen),
                },
            )
        alpha = chosen

    last = trace[-1]
    return finish(
        STATUS_MAX_STEPS,
        {
            "best_refuted_alpha": last["alpha"],
            "best_refuted_witness": last["primary_witness"],
        },
    )


def _bisection_point_depth(star: Fraction, lo: Fraction, hi: Fraction) -> int | None:
    """Depth j at which star is a bisection point lo + (hi - lo) * k / 2^j of [lo, hi].

    Bisection of [lo, hi] only evaluates such points, so it can end exactly on star
    only if this depth exists. None when star is outside [lo, hi] or
    (star - lo) / (hi - lo) does not have a power-of-two denominator.
    """
    if not lo <= star <= hi:
        return None
    t = (star - lo) / (hi - lo)
    den = t.denominator
    if den & (den - 1):
        return None
    return den.bit_length() - 1


def _check_bracket(
    A: list[list[Fraction]], C: list[list[Fraction]], lo: Fraction, hi: Fraction
) -> list[tuple[Fraction, list[Fraction]]]:
    """Require lo < hi, M(lo) refuted and M(hi) certified PSD; return the SOS at hi."""
    if not lo < hi:
        raise RuntimeError("bracket needs lo < hi")
    st_lo, _ = exact_psd_or_refute_all(pencil_mat(A, C, lo))
    if st_lo != "REFUTED":
        raise RuntimeError("lower bracket end must be refuted (M(lo) not PSD)")
    M_hi = pencil_mat(A, C, hi)
    st_hi, sos_hi = exact_psd_or_refute_all(M_hi)
    if st_hi != "CERTIFIED":
        raise RuntimeError("upper bracket end must be PSD")
    require(verify_sos_exact(M_hi, sos_hi), "internal error: SOS at upper bracket end")  # type: ignore[arg-type]
    return sos_hi  # type: ignore[return-value]


def run_dyadic_bisection_baseline(
    A: list[list[Fraction]],
    C: list[list[Fraction]],
    lo: Fraction,
    hi: Fraction,
    exact_star: Fraction,
    steps: int = 24,
) -> dict:
    """
    Plain bisection on [lo, hi] for `steps` steps with an exact PSD check at each midpoint.

    Requires A and C square symmetric of the same size, A PSD, M(lo) refuted and M(hi)
    PSD (all checked). exact_star is used only to report exact_hit, the gap, and the
    arithmetic fact threshold_bisection_depth (see _bisection_point_depth).
    """
    A = _exact_symmetric_matrix(A, "A")
    C = _exact_symmetric_matrix(C, "C")
    if len(A) != len(C):
        raise RuntimeError("A and C must have the same size")
    _require_psd_matrix(A, "A")
    a, b = _exact_scalar(lo, "lo"), _exact_scalar(hi, "hi")
    star = _exact_scalar(exact_star, "exact_star")
    _check_bracket(A, C, a, b)
    lo0, hi0 = a, b
    for _ in range(steps):
        mid = (a + b) / 2
        M_mid = pencil_mat(A, C, mid)
        st, payload = exact_psd_or_refute_all(M_mid)
        if st == "CERTIFIED":
            require(verify_sos_exact(M_mid, payload), "internal error: SOS at midpoint")  # type: ignore[arg-type]
            b = mid
        else:
            a = mid
    gap = b - star
    depth = _bisection_point_depth(star, lo0, hi0)
    return {
        "steps": steps,
        "start_lo": frac_str(lo0),
        "start_hi": frac_str(hi0),
        "bracket_lo": frac_str(a),
        "bracket_hi": frac_str(b),
        "exact_hit": b == star,
        "upper_gap_exact": frac_str(gap),
        "upper_gap_bits": frac_bits(gap),
        "threshold_bisection_depth": depth,
    }


def _largest_true_k(pred) -> int:  # type: ignore[no-untyped-def]
    """Largest k >= 1 with pred(k), for pred true at 1 and false from some k on."""
    lo = 1
    hi = 2
    while pred(hi):
        lo = hi
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if pred(mid):
            lo = mid
        else:
            hi = mid
    return lo


def _simplest_nonnegative(a: Fraction, b: Fraction, a_closed: bool, b_closed: bool) -> Fraction:
    def too_small(p: int, q: int) -> bool:
        x = Fraction(p, q)
        return x < a or (x == a and not a_closed)

    def too_large(p: int, q: int) -> bool:
        x = Fraction(p, q)
        return x > b or (x == b and not b_closed)

    lp, lq, rp, rq = 0, 1, 1, 0
    while True:
        mp, mq = lp + rp, lq + rq
        if too_small(mp, mq):
            k = _largest_true_k(lambda t: too_small(lp + t * rp, lq + t * rq))
            lp, lq = lp + k * rp, lq + k * rq
        elif too_large(mp, mq):
            k = _largest_true_k(lambda t: too_large(rp + t * lp, rq + t * lq))
            rp, rq = rp + k * lp, rq + k * lq
        else:
            return Fraction(mp, mq)


def simplest_rational_in(lo: Fraction, hi: Fraction) -> Fraction:
    """
    The simplest rational in the half-open interval (lo, hi]: the smallest denominator,
    and among those the smallest absolute value. Found by a Stern-Brocot descent in which
    each run of equal moves is taken in one jump (continued-fraction steps).
    """
    lo, hi = Fraction(lo), Fraction(hi)
    if not lo < hi:
        raise RuntimeError("simplest_rational_in needs lo < hi")
    if lo < 0 <= hi:
        return Fraction(0)
    if hi < 0:
        return -_simplest_nonnegative(-hi, -lo, True, False)
    return _simplest_nonnegative(lo, hi, False, True)


def _sharpness_vector(A: list[list[Fraction]], M: list[list[Fraction]]) -> list[Fraction] | None:
    """A kernel vector u of M with u^T A u > 0, or None.

    For M = M(s) PSD and A PSD such a u exists exactly when s = alpha*: it shows
    u^T M(beta) u = (beta - s) u^T A u < 0 for every beta < s. If A vanishes on ker M(s),
    M(s - e) stays PSD for small e > 0.
    """
    for u in _nullspace_basis(M):
        if quad_eval(A, u) > 0:
            return u
    return None


def run_bisection_reconstruction_baseline(
    A: list[list[Fraction]],
    C: list[list[Fraction]],
    lo: Fraction,
    hi: Fraction,
    max_rounds: int = 64,
) -> dict:
    """
    Bisection with rational reconstruction; it does not use any known alpha*.

    Requires A PSD, M(lo) refuted and M(hi) PSD (2 PSD checks). Each round: take the
    simplest rational s in (lo, hi]; PSD-check it unless already checked; if M(s) is PSD,
    run the sharpness check (a kernel vector of M(s) with positive A-norm) once per
    distinct s and stop with alpha* = s if it succeeds, else hi = s; if refuted, lo = s.
    Then PSD-check the midpoint of (lo, hi) and halve. psd_checks counts every exact PSD
    check, including the two bracket checks; kernel_checks counts sharpness checks.
    """
    A = _exact_symmetric_matrix(A, "A")
    C = _exact_symmetric_matrix(C, "C")
    if len(A) != len(C):
        raise RuntimeError("A and C must have the same size")
    _require_psd_matrix(A, "A")
    a, b = _exact_scalar(lo, "lo"), _exact_scalar(hi, "hi")
    _check_bracket(A, C, a, b)
    lo0, hi0 = a, b
    psd_checks = 2
    kernel_checks = 0
    known: dict[Fraction, bool] = {a: False, b: True}
    sharp_tried: set[Fraction] = set()
    rounds: list[dict] = []
    for rnd in range(1, max_rounds + 1):
        s = simplest_rational_in(a, b)
        if s not in known:
            psd_checks += 1
            st, _ = exact_psd_or_refute_all(pencil_mat(A, C, s))
            known[s] = st == "CERTIFIED"
        record = {"round": rnd, "simplest": frac_str(s), "simplest_psd": known[s]}
        if known[s]:
            if s not in sharp_tried:
                sharp_tried.add(s)
                kernel_checks += 1
                M_s = pencil_mat(A, C, s)
                v = _sharpness_vector(A, M_s)
                if v is not None:
                    st_s, sos_s = exact_psd_or_refute_all(M_s)
                    require(st_s == "CERTIFIED" and verify_sos_exact(M_s, sos_s), "internal error: SOS at s")  # type: ignore[arg-type]
                    rounds.append(record)
                    return {
                        "status": STATUS_CONVERGED,
                        "start_lo": frac_str(lo0),
                        "start_hi": frac_str(hi0),
                        "alpha_star": frac_str(s),
                        "sharpness_vector": _int_list(v),
                        "sos_certificate": _sos_json(sos_s),  # type: ignore[arg-type]
                        "psd_checks": psd_checks,
                        "kernel_checks": kernel_checks,
                        "rounds_used": rnd,
                        "rounds": rounds,
                    }
            b = s
        else:
            a = s
        mid = (a + b) / 2
        psd_checks += 1
        st_mid, _ = exact_psd_or_refute_all(pencil_mat(A, C, mid))
        known[mid] = st_mid == "CERTIFIED"
        record["mid"] = frac_str(mid)
        record["mid_psd"] = known[mid]
        if known[mid]:
            b = mid
        else:
            a = mid
        rounds.append(record)
    return {
        "status": "ROUND_LIMIT_REACHED",
        "start_lo": frac_str(lo0),
        "start_hi": frac_str(hi0),
        "bracket_lo": frac_str(a),
        "bracket_hi": frac_str(b),
        "psd_checks": psd_checks,
        "kernel_checks": kernel_checks,
        "rounds_used": max_rounds,
        "rounds": rounds,
    }


SWEEP_DENOMINATOR = 40
SUITE_MAX_STEPS = 12
DYADIC_BRACKET = (Fraction(0), Fraction(10))
DYADIC_STEPS = 24
Q_SCHUR_ALT_BRACKET = (Fraction(0), Fraction(16))


def _diag(entries: list[Fraction]) -> list[list[Fraction]]:
    n = len(entries)
    return [[entries[i] if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def _congruence(P: list[list[Fraction]], D: list[list[Fraction]]) -> list[list[Fraction]]:
    """P^T D P."""
    n = len(P)
    return [
        [sum(P[k][i] * D[k][l] * P[l][j] for k in range(n) for l in range(n)) for j in range(n)]
        for i in range(n)
    ]


def _suite_a_families() -> list[tuple[str, list[list[Fraction]], list[list[Fraction]], Fraction, list[int]]]:
    """(name, A, C, alpha*, canonical ray) for each Suite A family.

    The canonical ray r satisfies r^T A r > 0 and r^T M(alpha*) r = 0, which shows that
    every alpha < alpha* is refuted.
    """
    # Q_Schur (3x3, alpha* = 9/2): A = e1 e1^T has rank 1.
    A1 = _diag([Fraction(1), Fraction(0), Fraction(0)])
    C1 = [
        [Fraction(0), Fraction(-1), Fraction(-1)],
        [Fraction(-1), Fraction(2), Fraction(-2)],
        [Fraction(-1), Fraction(-2), Fraction(3)],
    ]
    # Q_WCS (4x4 weighted Cauchy-Schwarz, alpha* = 247/210 = sum of 1/w_i).
    A2 = _diag([Fraction(w) for w in (2, 3, 5, 7)])
    C2 = [[Fraction(-1) for _ in range(4)] for _ in range(4)]
    # Q_MM (4x4, A = I, -C has spectrum {0, 4/5, 4/3, 7/3}, alpha* = 7/3).
    u1, u2, u3 = [1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1]
    A3 = _diag([Fraction(1)] * 4)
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
    # Q_Cong5 (5x5): M(alpha) = P^T (alpha I + D) P with P unit upper triangular, so
    # A = P^T P and alpha* = max(-D_ii) = 2. From alpha0 = 0 the refuter returns 4
    # witnesses of rank 4 < 5. P and D were the first draw of a seeded search for a pencil
    # with a proper step-0 witness subspace of dimension >= 2.
    P4 = [
        [1, 0, 0, 0, 0],
        [0, 1, 0, 1, 0],
        [0, 0, 1, 1, 1],
        [0, 0, 0, 1, -1],
        [0, 0, 0, 0, 1],
    ]
    P = [[Fraction(x) for x in row] for row in P4]
    D = _diag([Fraction(d) for d in (-1, 2, -2, 1, -1)])
    A4 = _congruence(P, _diag([Fraction(1)] * 5))
    C4 = _congruence(P, D)
    return [
        ("Q_Schur", A1, C1, Fraction(9, 2), [2, 5, 4]),
        ("Q_WCS", A2, C2, Fraction(247, 210), [105, 70, 42, 30]),
        ("Q_MM", A3, C3, Fraction(7, 3), [1, 1, -1, -1]),
        ("Q_Cong5", A4, C4, Fraction(2), [0, 0, 1, 0, 0]),
    ]


def _outcome_key(run: dict) -> str:
    if run["status"] == STATUS_CONVERGED:
        return f"CONVERGED_IN_{run['tightening_steps']}"
    return run["status"]


def _compact_run(run: dict) -> dict:
    """The run without SOS payloads (the SOS at alpha* is emitted once per family)."""
    return {k: v for k, v in run.items() if k not in ("sos_certificate", "upper_bound_sos")}


def _matrix_json(M: list[list[Fraction]]) -> list[list[str]]:
    return [[frac_str(x) for x in row] for row in M]


def _histogram(keys: list[str]) -> dict[str, int]:
    hist: dict[str, int] = {}
    for key in keys:
        hist[key] = hist.get(key, 0) + 1
    return dict(sorted(hist.items()))


def _gate_converged_to(name: str, label: str, run: dict, star: Fraction) -> None:
    """Gate: the run converged, and to alpha*."""
    if run["status"] != STATUS_CONVERGED:
        raise RuntimeError(f"{name}: {label} did not converge")
    if Fraction(run["alpha_star"]) != star:
        raise RuntimeError(f"{name}: {label} converged to a value other than alpha*")


def _gate_value_if_converged(name: str, label: str, run: dict, star: Fraction) -> None:
    """Gate: a run that reports convergence reports alpha*, and no start below alpha* is PSD."""
    if run["status"] == STATUS_PSD_AT_START:
        raise RuntimeError(f"{name}: {label} start is already PSD")
    if run["status"] == STATUS_CONVERGED and Fraction(run["alpha_star"]) != star:
        raise RuntimeError(f"{name}: {label} converged to a value other than alpha*")


def _sharpness_probes(
    name: str,
    A: list[list[Fraction]],
    C: list[list[Fraction]],
    star: Fraction,
    ray: list[int],
    epsilons: list[Fraction],
) -> tuple[list[dict], list[dict]]:
    """Gate: M(star - eps) refuted (synthesized witness and canonical ray), M(star + eps) certified."""
    below_checks = []
    above_checks = []
    ray_vec = [Fraction(z) for z in ray]
    for eps in epsilons:
        alpha_lo = star - eps
        M_lo = pencil_mat(A, C, alpha_lo)
        st_lo, w_lo_list = exact_psd_or_refute_all(M_lo)
        if st_lo != "REFUTED":
            raise RuntimeError(f"{name}: M(alpha* - eps) is not refuted")
        w_lo = w_lo_list[0]  # type: ignore[index]
        val_lo = quad_eval(M_lo, w_lo)  # type: ignore[arg-type]
        ray_val = quad_eval(M_lo, ray_vec)
        if not (val_lo < 0 and ray_val < 0):
            raise RuntimeError(f"{name}: below-alpha* witness or canonical ray not strictly negative")
        below_checks.append(
            {
                "epsilon": frac_str(eps),
                "alpha": frac_str(alpha_lo),
                "synthesized_witness": _int_list(w_lo),  # type: ignore[arg-type]
                "synthesized_value": frac_str(val_lo),
                "canonical_ray": ray,
                "canonical_ray_value": frac_str(ray_val),
            }
        )
        alpha_hi = star + eps
        M_hi = pencil_mat(A, C, alpha_hi)
        st_hi, sos_hi = exact_psd_or_refute_all(M_hi)
        if st_hi != "CERTIFIED" or not verify_sos_exact(M_hi, sos_hi):  # type: ignore[arg-type]
            raise RuntimeError(f"{name}: M(alpha* + eps) is not certified PSD")
        above_checks.append(
            {"epsilon": frac_str(eps), "alpha": frac_str(alpha_hi), "sos_certificate": _sos_json(sos_hi)}  # type: ignore[arg-type]
        )
    return below_checks, above_checks


def build_suite_a() -> dict:
    """
    Run Suite A and return its certificate section.

    Gates (each raises RuntimeError when it fails; tests/test_lakatos_robustness.py feeds
    each one an input that makes it fail): _gate_converged_to (multimode_rref and
    sequential_novel from alpha0 = 0, and the reconstruction baseline, end CONVERGED at
    the family's alpha*); _gate_value_if_converged (every other run in the suite that
    reports convergence reports alpha*, and no start below alpha* is PSD);
    _sharpness_probes (M(alpha* - eps) refuted by a synthesized witness and by the
    canonical ray, M(alpha* + eps) certified by an exact SOS, for four eps).
    Everything else (step counts, stop reasons, histograms, the dyadic results) is
    measured and reported, not required.
    """
    epsilons = [Fraction(1), Fraction(1, 10), Fraction(1, 1000), Fraction(1, 1000000)]
    results: dict[str, dict] = {}
    for name, A, C, star, ray in _suite_a_families():
        runs0 = {s: run_lakatos_loop(A, C, Fraction(0), s, max_steps=SUITE_MAX_STEPS) for s in STRATEGIES}
        for s in ("multimode_rref", "sequential_novel"):
            _gate_converged_to(name, f"{s} from alpha0 = 0", runs0[s], star)
        _gate_value_if_converged(name, "naive_first_only from alpha0 = 0", runs0["naive_first_only"], star)
        step0 = runs0["multimode_rref"]["trace"][0]
        step0_witnesses = [[Fraction(x) for x in w] for w in step0["witnesses"]]

        sweep: dict[str, dict] = {}
        for s in STRATEGIES:
            entries = []
            for k in range(SWEEP_DENOMINATOR):
                a0 = star * Fraction(k, SWEEP_DENOMINATOR)
                r = run_lakatos_loop(A, C, a0, s, max_steps=SUITE_MAX_STEPS)
                _gate_value_if_converged(name, f"{s} sweep start k={k}", r, star)
                entries.append({"k": k, "alpha0": frac_str(a0), "outcome": _outcome_key(r), "run": _compact_run(r)})
            sweep[s] = {
                "histogram": _histogram([e["outcome"] for e in entries]),
                "runs": entries,
            }

        dyadic = run_dyadic_bisection_baseline(A, C, DYADIC_BRACKET[0], DYADIC_BRACKET[1], star, steps=DYADIC_STEPS)
        recon = run_bisection_reconstruction_baseline(A, C, DYADIC_BRACKET[0], DYADIC_BRACKET[1])
        _gate_converged_to(name, "bisection with reconstruction", recon, star)
        below_checks, above_checks = _sharpness_probes(name, A, C, star, ray, epsilons)


        results[name] = {
            "dim": len(A),
            "A": _matrix_json(A),
            "C": _matrix_json(C),
            "expected_alpha_star": frac_str(star),
            "canonical_minimal_ray": ray,
            "multimode_rref": runs0["multimode_rref"],
            "sequential_novel": runs0["sequential_novel"],
            "naive_first_only_ablation": runs0["naive_first_only"],
            "step0_from_zero": {
                "witness_count": len(step0_witnesses),
                "witness_rank": basis_rank(step0_witnesses),
            },
            "start_sweep": {
                "starts": f"alpha0 = k/{SWEEP_DENOMINATOR} * alpha*, k = 0..{SWEEP_DENOMINATOR - 1}",
                "max_steps": SUITE_MAX_STEPS,
                "bit_cap": DEFAULT_BIT_CAP,
                "strategies": sweep,
            },
            "dyadic_bisection_24_steps": dyadic,
            "bisection_reconstruction_baseline": recon,
            "sharpness_below_alpha_star": below_checks,
            "sharpness_above_alpha_star": above_checks,
        }

    fam = {name: (A, C, star) for name, A, C, star, _ in _suite_a_families()}
    A1, C1, star1 = fam["Q_Schur"]
    schur_alt = run_dyadic_bisection_baseline(
        A1, C1, Q_SCHUR_ALT_BRACKET[0], Q_SCHUR_ALT_BRACKET[1], star1, steps=DYADIC_STEPS
    )

    A3, C3, star3 = fam["Q_MM"]
    order_runs = []
    for perm in permutations(range(len(A3))):
        Ap = [[A3[perm[i]][perm[j]] for j in range(len(A3))] for i in range(len(A3))]
        Cp = [[C3[perm[i]][perm[j]] for j in range(len(A3))] for i in range(len(A3))]
        r = run_lakatos_loop(Ap, Cp, Fraction(0), "naive_first_only", max_steps=SUITE_MAX_STEPS)
        _gate_value_if_converged("Q_MM", f"naive_first_only coordinate order {list(perm)}", r, star3)
        order_runs.append({"order": list(perm), "outcome": _outcome_key(r), "run": _compact_run(r)})

    summary = {
        "families": sorted(results),
        "from_zero_outcomes": {
            name: {s: _outcome_key(results[name][key]) for s, key in (
                ("multimode_rref", "multimode_rref"),
                ("sequential_novel", "sequential_novel"),
                ("naive_first_only", "naive_first_only_ablation"),
            )}
            for name in sorted(results)
        },
        "q_mm_naive_coordinate_orders": _histogram([e["outcome"] for e in order_runs]),
        "reconstruction_psd_checks": {
            name: results[name]["bisection_reconstruction_baseline"]["psd_checks"] for name in sorted(results)
        },
        "dyadic_0_10_exact_hits": sum(
            1 for name in results if results[name]["dyadic_bisection_24_steps"]["exact_hit"]
        ),
    }

    return {
        "suite": "Suite_A_M13_Executable_Lakatos",
        "families": results,
        "dyadic_q_schur_bracket_0_16": schur_alt,
        "q_mm_naive_coordinate_orders": {
            "strategy": "naive_first_only",
            "alpha0": "0",
            "orders": order_runs,
        },
        "summary": summary,
    }
