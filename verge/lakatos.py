"""
Suite A (M13): Executable Lakatos Loop (Prove || Refute || Tighten) in exact Q.

Uses exact rational symmetric congruence LDL^T to either emit a certified sum-of-squares
factorisation M = sum d_k ell_k ell_k^T (d_k > 0) or synthesise primitive integer
counterexample vectors v satisfying v^T M v < 0, then lifts those counterexamples into
a canonical RREF subspace to compute the exact rational tightening step.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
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


def _require_psd_matrix(A: list[list[Fraction]], label: str) -> None:
    status, _ = exact_psd_or_refute_all(A)
    if status != "CERTIFIED":
        raise RuntimeError(
            f"{label} must be positive semidefinite (checked exactly). For an indefinite "
            "A the set of alpha with alpha*A + C PSD can be a bounded interval, and this "
            "method is not defined there."
        )


def run_lakatos_loop(
    A: list[list[Fraction]],
    C: list[list[Fraction]],
    alpha0: Fraction,
    strategy: str,
    max_steps: int = 12,
) -> dict:
    """
    Strategies:
      - 'multimode_rref': Multi-mode refutation (M5) + canonical RREF subspace (M2)
                          + exact subspace determinant tightening (M13).
      - 'sequential_novel': 1 witness per round, prioritising rank-expanding witnesses
                            outside span(V) (M5 sequential escalation) + RREF subspace.
      - 'naive_first_only': Ablation (no M5 diversity): takes witnesses[0] only,
                            witnessing DI-2 local-mode stall & DI-3 bit-width swell.

    Preconditions, checked before any work (RuntimeError otherwise): A and C are square,
    symmetric, of the same size, with int or Fraction entries; A is positive
    semidefinite; strategy is one of STRATEGIES. For an indefinite A the PSD set of the
    pencil can be a bounded interval, and the determinant step below could return its
    upper end.
    """
    if strategy not in STRATEGIES:
        raise RuntimeError(f"Unknown strategy {strategy!r}; expected one of {STRATEGIES}")
    A = _exact_symmetric_matrix(A, "A")
    C = _exact_symmetric_matrix(C, "C")
    if len(A) != len(C):
        raise RuntimeError("A and C must have the same size")
    _require_psd_matrix(A, "A")
    alpha = _exact_scalar(alpha0, "alpha0")
    V: list[list[Fraction]] = []
    trace: list[dict] = []
    max_alpha_bits = frac_bits(alpha)

    for step in range(max_steps):
        M = pencil_mat(A, C, alpha)
        status, payload = exact_psd_or_refute_all(M)
        if status == "CERTIFIED":
            sos = payload  # type: ignore[assignment]
            require(verify_sos_exact(M, sos), f"SOS verification failed at {alpha}")
            trace.append(
                {
                    "step": step,
                    "alpha": frac_str(alpha),
                    "alpha_bits": frac_bits(alpha),
                    "verdict": "CERTIFIED",
                    "sos_terms": len(sos),
                }
            )
            return {
                "strategy": strategy,
                "converged": True,
                "alpha_star": frac_str(alpha),
                "tightening_steps": step,
                "max_alpha_bits": max_alpha_bits,
                "sos_certificate": [
                    {"weight": frac_str(d), "linear_form": [frac_str(c) for c in ell]}
                    for d, ell in sos
                ],
                "trace": trace,
            }

        witnesses = payload  # type: ignore[assignment]
        require(len(witnesses) >= 1, "REFUTED must provide at least one witness")

        for w in witnesses:
            if not quad_eval(M, w) < 0:
                raise RuntimeError("internal error: refutation witness is not strictly negative")

        if strategy == "multimode_rref":
            picked = witnesses
        elif strategy == "sequential_novel":
            cur_rank = len(V)
            novel = [w for w in witnesses if basis_rank(V + [w]) > cur_rank]
            picked = [novel[0]] if novel else [witnesses[0]]
        elif strategy == "naive_first_only":
            picked = [witnesses[0]]
        else:
            raise RuntimeError("Unknown strategy")

        rays: list[tuple[Fraction, list[Fraction]]] = []
        for w in picked:
            wAw = quad_eval(A, w)
            wCw = quad_eval(C, w)
            require(wAw > 0, "Encountered unbounded-below negative cone")
            ray = -wCw / wAw
            require(ray > alpha, "Rayleigh cut must strictly advance alpha")
            rays.append((ray, w))
        best_ray, best_w = max(rays, key=lambda pair: pair[0])

        V = rref_basis(V + picked)
        m = len(V)
        AV = subspace_project(A, V)
        CV = subspace_project(C, V)
        pts = [
            (Fraction(k), exact_det(pencil_mat(AV, CV, Fraction(k))))
            for k in range(m + 1)
        ]
        poly = lagrange_poly(pts)
        rroots = [] if _poly_is_zero(poly) else [r for r in exact_rational_roots(poly) if r >= best_ray]
        chosen = best_ray
        tighten_mode = "RAYLEIGH_CUT"
        for r in reversed(rroots):
            st_sub, _ = exact_psd_or_refute_all(pencil_mat(AV, CV, r))
            if st_sub == "CERTIFIED":
                chosen = r
                tighten_mode = f"SUBSPACE_DET_DIM_{m}"
                break

        max_alpha_bits = max(max_alpha_bits, frac_bits(chosen))
        if frac_bits(chosen) > 2000:
            trace.append(
                {
                    "step": step,
                    "alpha_bits": frac_bits(alpha),
                    "verdict": "REFUTED_BIT_BLOWUP_STOP",
                    "subspace_dim": m,
                    "next_alpha_bits": frac_bits(chosen),
                    "tighten_mode": tighten_mode,
                }
            )
            return {
                "strategy": strategy,
                "converged": False,
                "stalled_reason": "DI2_DI3_LOCAL_MODE_COEFFICIENT_SWELL",
                "tightening_steps": step + 1,
                "subspace_dim_reached": m,
                "max_alpha_bits": max_alpha_bits,
                "trace": trace,
            }

        trace.append(
            {
                "step": step,
                "alpha": frac_str(alpha),
                "alpha_bits": frac_bits(alpha),
                "verdict": "REFUTED",
                "witnesses_used": len(picked),
                "primary_witness": [int(x) for x in best_w],
                "witness_value": frac_str(quad_eval(M, best_w)),
                "subspace_dim": m,
                "rayleigh_cut": frac_str(best_ray),
                "next_alpha": frac_str(chosen),
                "tighten_mode": tighten_mode,
            }
        )
        alpha = chosen

    return {
        "strategy": strategy,
        "converged": False,
        "stalled_reason": "MAX_STEPS_REACHED",
        "tightening_steps": max_steps,
        "subspace_dim_reached": len(V),
        "max_alpha_bits": max_alpha_bits,
        "trace": trace,
    }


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
    A = _exact_symmetric_matrix(A, "A")
    C = _exact_symmetric_matrix(C, "C")
    if len(A) != len(C):
        raise RuntimeError("A and C must have the same size")
    _require_psd_matrix(A, "A")
    a, b = _exact_scalar(lo, "lo"), _exact_scalar(hi, "hi")
    _check_bracket(A, C, a, b)
    for _ in range(steps):
        mid = (a + b) / 2
        M_mid = pencil_mat(A, C, mid)
        st, payload = exact_psd_or_refute_all(M_mid)
        if st == "CERTIFIED":
            require(verify_sos_exact(M_mid, payload), "internal error: SOS at midpoint")  # type: ignore[arg-type]
            b = mid
        else:
            a = mid
    exact_hit = b == exact_star
    gap = b - exact_star
    return {
        "steps": steps,
        "bracket_lo": frac_str(a),
        "bracket_hi": frac_str(b),
        "exact_hit": exact_hit,
        "upper_gap_exact": frac_str(gap),
        "upper_gap_bits": frac_bits(gap),
    }


def build_suite_a() -> dict:
    # Family 1: Q_Schur (3x3, exact alpha* = 9/2)
    A1 = [[Fraction(1 if i == j == 0 else 0) for j in range(3)] for i in range(3)]
    C1 = [
        [Fraction(0), Fraction(-1), Fraction(-1)],
        [Fraction(-1), Fraction(2), Fraction(-2)],
        [Fraction(-1), Fraction(-2), Fraction(3)],
    ]
    # Family 2: Q_WCS (4x4 Weighted Cauchy-Schwarz, exact alpha* = 247/210)
    w_diag = [2, 3, 5, 7]
    A2 = [[Fraction(w_diag[i] if i == j else 0) for j in range(4)] for i in range(4)]
    C2 = [[Fraction(-1) for _ in range(4)] for _ in range(4)]
    # Family 3: Q_MM (4x4 Multi-Mode Spectral Pencil, exact spectrum {0, 4/5, 4/3, 7/3})
    u1, u2, u3 = [1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1]
    A3 = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
    B3 = [
        [
            Fraction(1, 3) * u1[i] * u1[j]
            + Fraction(1, 5) * u2[i] * u2[j]
            + Fraction(7, 12) * u3[i] * u3[j]
            for j in range(4)
        ]
        for i in range(4)
    ]
    C3 = [[-B3[i][j] for j in range(4)] for i in range(4)]

    families = [
        ("Q_Schur", A1, C1, Fraction(9, 2), [2, 5, 4]),
        ("Q_WCS", A2, C2, Fraction(247, 210), [105, 70, 42, 30]),
        ("Q_MM", A3, C3, Fraction(7, 3), [1, 1, -1, -1]),
    ]
    epsilons = [
        Fraction(1, 1),
        Fraction(1, 10),
        Fraction(1, 1000),
        Fraction(1, 1000000),
    ]

    results = {}
    for name, A, C, expected_star, canonical_ray in families:
        mm_res = run_lakatos_loop(A, C, Fraction(0), "multimode_rref", max_steps=12)
        seq_res = run_lakatos_loop(A, C, Fraction(0), "sequential_novel", max_steps=12)
        naive_res = run_lakatos_loop(A, C, Fraction(0), "naive_first_only", max_steps=8)
        dyadic_res = run_dyadic_bisection_baseline(
            A, C, Fraction(0), Fraction(10), expected_star, steps=24
        )

        require(mm_res["converged"], f"{name} multimode_rref failed to converge")
        require(seq_res["converged"], f"{name} sequential_novel failed to converge")
        require(
            mm_res["alpha_star"] == frac_str(expected_star),
            f"{name} multimode alpha* mismatch",
        )
        require(
            seq_res["alpha_star"] == frac_str(expected_star),
            f"{name} sequential alpha* mismatch",
        )

        below_checks = []
        above_checks = []
        for eps in epsilons:
            alpha_lo = expected_star - eps
            M_lo = pencil_mat(A, C, alpha_lo)
            st_lo, w_lo_list = exact_psd_or_refute_all(M_lo)
            require(st_lo == "REFUTED", f"{name} should refute at alpha* - {eps}")
            w_lo = w_lo_list[0]  # type: ignore[index]
            val_lo = quad_eval(M_lo, w_lo)
            require(val_lo < 0, f"{name} counterexample not strictly negative")
            ray_vec = [Fraction(z) for z in canonical_ray]
            ray_val = quad_eval(M_lo, ray_vec)
            require(ray_val < 0, f"{name} canonical ray failed to refute")
            below_checks.append(
                {
                    "epsilon": frac_str(eps),
                    "alpha": frac_str(alpha_lo),
                    "refuted": True,
                    "synthesized_witness": [int(x) for x in w_lo],
                    "synthesized_value": frac_str(val_lo),
                    "canonical_ray": canonical_ray,
                    "canonical_ray_value": frac_str(ray_val),
                }
            )

            alpha_hi = expected_star + eps
            M_hi = pencil_mat(A, C, alpha_hi)
            st_hi, sos_hi = exact_psd_or_refute_all(M_hi)
            require(st_hi == "CERTIFIED", f"{name} should certify at alpha* + {eps}")
            require(verify_sos_exact(M_hi, sos_hi), f"{name} SOS invalid above alpha*")  # type: ignore[arg-type]
            above_checks.append(
                {
                    "epsilon": frac_str(eps),
                    "alpha": frac_str(alpha_hi),
                    "certified": True,
                    "sos_terms": len(sos_hi),
                }
            )

        results[name] = {
            "dim": len(A),
            "A": [[frac_str(x) for x in row] for row in A],
            "C": [[frac_str(x) for x in row] for row in C],
            "expected_alpha_star": frac_str(expected_star),
            "canonical_minimal_ray": canonical_ray,
            "multimode_rref": mm_res,
            "sequential_novel": seq_res,
            "naive_first_only_ablation": naive_res,
            "dyadic_bisection_24_steps": dyadic_res,
            "sharpness_below_alpha_star": below_checks,
            "sharpness_above_alpha_star": above_checks,
        }

    require(
        not results["Q_MM"]["naive_first_only_ablation"]["converged"],
        "Expected naive_first_only ablation to witness DI-2/DI-3 stall on Q_MM",
    )
    require(
        not results["Q_WCS"]["dyadic_bisection_24_steps"]["exact_hit"],
        "Expected 24-step dyadic bisection to miss non-dyadic 247/210",
    )
    require(
        not results["Q_MM"]["dyadic_bisection_24_steps"]["exact_hit"],
        "Expected 24-step dyadic bisection to miss non-dyadic 7/3",
    )

    return {
        "suite": "Suite_A_M13_Executable_Lakatos",
        "all_families_exact_certified": True,
        "di2_di3_ablation_witnessed": True,
        "families": results,
    }
