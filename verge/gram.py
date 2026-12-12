"""Real rational Gram lifts for Hermitian trigonometric matrix polynomials.

C[r] multiplies exp(+i r.k), so the block monomial at p is exp(-i p.k) I.
Off-diagonal Fourier blocks can be nonsymmetric. No numerical operation,
including the optional NumPy search, is part of certificate acceptance.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, lcm

Matrix = tuple[tuple[Q, ...], ...]
Coefficients = dict[tuple[int, ...], Matrix]


@dataclass(frozen=True)
class Gram:
    degree: int
    epsilon: Q
    matrix: Matrix


def _rational(x):
    if type(x) not in (int, Q):
        raise ValueError("expected integers or fractions")
    return Q(x) if type(x) is int else x


def _square(block, n):
    if not 1 <= n <= 512:
        raise ValueError("expected matrix order between 1 and 512")
    if len(block) != n or any(len(row) != n for row in block):
        raise ValueError("inconsistent matrix shape")
    return tuple(tuple(map(_rational, row)) for row in block)


def _coefficients(coeffs):
    if not coeffs:
        raise ValueError("empty symbol")
    origin = (0,) * len(next(iter(coeffs)))
    if not origin or origin not in coeffs or not coeffs[origin]:
        raise ValueError("missing constant block")
    n = len(coeffs[origin])
    blocks = {}
    for r, block in coeffs.items():
        if type(r) is not tuple or len(r) != len(origin) or any(type(j) is not int for j in r):
            raise ValueError("invalid harmonic")
        block = _square(block, n)
        if r == origin or any(map(any, block)):
            blocks[r] = block
    for r, block in blocks.items():
        if blocks.get(tuple(-j for j in r)) != tuple(zip(*block)):
            raise ValueError("missing transposed Fourier coefficient")
    return origin, n, blocks


def _order(origin, n, degree):
    if type(degree) is not int or degree < 0:
        raise ValueError("expected nonnegative degree")
    for _ in origin:
        n *= degree + 1
        if n > 512:
            raise ValueError("Gram lift exceeds order 512")
    return n


def _positive(matrix):
    """Exact unpivoted LDL. A nonpositive pivot suffices to reject."""
    a = [list(row) for row in matrix]
    for p, pivot in enumerate(a):
        if pivot[p] <= 0:
            return False
        for j in range(p + 1, len(a)):
            row = a[j]
            if row[p]:
                factor = row[p] / pivot[p]
                for i in range(p + 1, j + 1):
                    if a[i][p]:
                        row[i] -= factor * a[i][p]
    return True


def _groups(origin, degree, n):
    """Block offsets with the same exponent difference."""
    basis = tuple(product(range(degree + 1), repeat=len(origin)))
    groups = {}
    for i, p in enumerate(basis):
        for j, q in enumerate(basis):
            r = tuple(x - y for x, y in zip(p, q))
            groups.setdefault(r, []).append((i * n, j * n))
    return groups


def verify_gram(coeffs: Coefficients, cert: Gram) -> bool:
    """Reconstruct every harmonic, including missing ones, and check strict LDL."""
    if type(cert) is not Gram:
        return False
    try:
        origin, n, blocks = _coefficients(coeffs)
        epsilon = _rational(cert.epsilon)
        size = _order(origin, n, cert.degree)
        matrix = _square(cert.matrix, size)
    except (TypeError, ValueError, KeyError):
        return False
    if epsilon <= 0 or matrix != tuple(zip(*matrix)):
        return False
    groups = _groups(origin, cert.degree, n)
    if not blocks.keys() <= groups.keys():
        return False
    for r, pairs in groups.items():
        for i, j in product(range(n), repeat=2):
            target = blocks[r][i][j] if r in blocks else 0
            if r == origin and i == j:
                target -= epsilon
            if sum(matrix[p+i][q+j] for p, q in pairs) != target:
                return False
    return _positive(matrix)


def _separable(origin, blocks, degree, epsilon):
    """Exact sum of squares for sums of univariate quadratics in cos(k_j)."""
    size = (degree + 1)**len(origin)
    matrix = [[Q(0)] * size for _ in range(size)]
    minimum = blocks[origin][0][0]
    for axis in range(len(origin)):
        step = (degree + 1)**(len(origin) - 1 - axis)
        unit = tuple(int(i == axis) for i in range(len(origin)))
        second = tuple(2 * i for i in unit)
        # The nonconstant harmonics give a*x^2 + b*x - a/2.
        a = 4 * blocks.get(second, ((Q(0),),))[0][0]
        b = 2 * blocks.get(unit, ((Q(0),),))[0][0]
        sign = 1 if b >= 0 else -1
        half = Q(1, 2)
        if a > 0 and abs(b) <= 2*a:
            minimum -= a/2 + b*b/(4*a)
            factors = [(a, (half, b/(2*a), half))]
        else:
            # Use 1 - x² = |1 - z²|²/4 and 1 ± x = |1 ± z|²/2.
            minimum += a/2 - abs(b)
            factors = [((abs(b) - 2*max(0, a))/2, (1, sign)),
                       (a, (half, sign, half)) if a > 0 else (-a, (half, 0, -half))]
        for weight, vector in factors:
            if weight:
                for i, j in product(range(len(vector)), repeat=2):
                    matrix[step*i][step*j] += weight * vector[i] * vector[j]
    if epsilon is None:
        epsilon = minimum/2
    if minimum <= epsilon:
        return None
    for i, row in enumerate(matrix):
        row[i] += (minimum - epsilon)/size
    return Gram(degree, epsilon, tuple(map(tuple, matrix)))


def _project(origin, n, blocks, degree, epsilon, scale):
    """Alternate a clipped eigendecomposition with affine coefficient projection."""
    import numpy as np

    groups = _groups(origin, degree, n)
    size = n * (degree + 1)**len(origin)
    # Each entry belongs to exactly one sum. Correct its residual uniformly.
    ids = np.empty((size, size), dtype=int)
    targets = []
    for r, pairs in groups.items():
        labels = len(targets) + np.arange(n*n).reshape(n, n)
        for p, q in pairs:
            ids[p:p+n, q:q+n] = labels
        for i, j in product(range(n), repeat=2):
            value = blocks[r][i][j] if r in blocks else Q(0)
            targets.append(value - epsilon if r == origin and i == j else value)
    index = ids.ravel()
    counts = np.bincount(index)
    goal = np.asarray([float(x / scale) for x in targets])
    matrix = (goal / counts)[ids]
    for step in range(480):
        values, vectors = np.linalg.eigh(matrix)
        if values[0] > 0:
            # Round first, then enforce every sum in Q, including implicit zeros.
            grid = 1 << 40
            rounded = [scale * Q(round(float(x)*grid), grid) for x in matrix.ravel()]
            residual = targets.copy()
            for i, x in zip(index, rounded):
                residual[i] -= x
            shift = [x/int(count) for x, count in zip(residual, counts)]
            exact = [x + shift[i] for i, x in zip(index, rounded)]
            return Gram(degree, epsilon, tuple(tuple(exact[i:i+size])
                                               for i in range(0, len(exact), size)))
        floor = 2**(-6 - 4*(step//80))
        matrix = (vectors * np.maximum(values, floor)) @ vectors.T
        sums = np.bincount(index, weights=matrix.ravel())
        matrix += ((goal - sums) / counts)[ids]
        matrix = (matrix + matrix.T)/2
    return None


def gram(coeffs: Coefficients, degree: int = 2, *, epsilon: Q | None = None) -> Gram | None:
    """Seek a strict rational lift. None means no certificate was found.

    Degree is a bound in each variable. An explicitly requested epsilon must
    be positive. The scalar separable path defaults to half its exact minimum.
    """
    origin, n, blocks = _coefficients(coeffs)
    _order(origin, n, degree)
    if epsilon is not None:
        epsilon = _rational(epsilon)
        if epsilon <= 0:
            raise ValueError("expected positive epsilon")
    if any(max(map(abs, r)) > degree for r in blocks):
        return None
    if n == 1 and all(sum(map(bool, r)) <= 1 and max(map(abs, r)) <= 2 for r in blocks):
        cert = _separable(origin, blocks, degree, epsilon)
    else:
        scale = max(blocks[origin][i][i] for i in range(n))
        if scale <= 0 or epsilon is not None and epsilon >= scale:
            return None
        # In a positive symbol every entry is bounded by the largest mean
        # diagonal (integrate pointwise Cauchy-Schwarz).
        if any(abs(x) > scale for block in blocks.values() for row in block for x in row):
            return None
        cert = _project(origin, n, blocks, degree, epsilon or scale/(1 << 24), scale)
    return cert if cert is not None and verify_gram(blocks, cert) else None


@lru_cache(maxsize=32)
def _pi(bits):
    """Approximate π * 2**bits with a certified integer error via Machin's identity."""
    def arctan(d):
        # Each floored term costs at most one unit. Once a term rounds
        # to zero, the alternating remainder costs at most one more.
        value, j, power = 0, 0, d
        while term := (1 << bits) // ((2*j + 1)*power):
            value += -term if j % 2 else term
            j += 1
            power *= d*d
        return value, j + 1

    a, da = arctan(5)
    b, db = arctan(239)
    return 16*a - 4*b, 16*da + 4*db


@lru_cache(maxsize=4096)
def _cosine(m, n, bits):
    """Integer enclosure for D * 2 cos(2πm/n), D=2**bits and 0 < 2m < n."""
    scale = 1 << bits
    pi, error = _pi(bits)
    x = 2*m*pi // n
    # Outward-rounded cosine series at x/D. After two terms the omitted
    # terms decrease since |x/D| < 4. Stop with tail bounded by one unit.
    lo = hi = lower = upper = scale
    j = 0
    while True:
        j += 1
        divisor = scale*scale * (2*j-1) * (2*j)
        lo = lo * x*x // divisor
        hi = (hi * x*x + divisor-1) // divisor
        if j >= 2 and hi <= 1:
            break
        lower, upper = (lower-hi, upper-lo) if j % 2 else (lower+lo, upper+hi)
    # Angle error <= error + 1, amplified by at most one for cosine.
    center = min(2*scale, max(-2*scale, lower + upper))
    return center, upper - lower + 2*(error + 2)


def _sign_at_turn(terms, m, n):
    if n <= 2:
        value = sum(-c if r*m % 2 else c for r, c in terms)
        return (value > 0) - (value < 0)

    # Fold harmonics modulo n. terms contains the full Laurent series.
    a = [0] * (n//2 + 1)
    for r, c in terms:
        a[min(r % n, -r % n)] += c
    # Work with twice the symbol, as a polynomial in x=2 cos(k) with
    # coefficients in the basis P_j(x)=2 cos(jk), |P'_j(x)| <= j².
    while len(a) > 1 and not a[-1]:
        a.pop()
    if len(a) == 1:
        return (a[0] > 0) - (a[0] < 0)
    derivative = sum(c*r*r for r, c in enumerate(map(abs, a)))
    bits = 40
    while True:
        scale = 1 << bits
        x, radius = _cosine(m, n, bits)
        prev, cur = 2, x
        value = 2*a[0]*scale + a[1]*x
        for c in a[2:]:
            prev, cur = cur, x*cur - scale*scale*prev
            value = scale*value + c*cur
        error = derivative * radius * scale**(len(a)-2)
        if abs(value) > error:
            return 1 if value > 0 else -1
        # x_true is an algebraic integer of degree <= h with all conjugates
        # in [-2,2]. A nonzero polynomial value has absolute norm >= 1.
        bound = 2 * sum(map(abs, a))
        if (abs(value) + error) * bound**((n-1)//2 - 1) < scale**(len(a)-1):
            return 0
        bits *= 2


def first_negative_turn(coeffs: Coefficients, limit: int = 64, *,
                        include_zero: bool = False) -> Q | None:
    """Exact least-denominator negative phase of a scalar chain up to limit.

    Each reduced phase appears once up to inversion. To find the first
    failure of strict positivity, including marginal phases, set include_zero.
    """
    origin, n, blocks = _coefficients(coeffs)
    if n != 1 or origin != (0,) or type(limit) is not int or limit < 1:
        raise ValueError("expected scalar chain and positive integer period limit")
    scale = lcm(*(block[0][0].denominator for block in blocks.values()))
    terms = [(r, int(scale * block[0][0])) for (r,), block in blocks.items()]
    for period in range(1, limit + 1):
        for m in range(period//2 + 1):
            if gcd(period, m) == 1:
                sign = _sign_at_turn(terms, m, period)
                if sign < 0 or (include_zero and not sign):
                    return Q(m, period)
    return None


def _leading_minors(entries, indices, period, n):
    """Sylvester test in Z[z]/(z^period - 1), evaluated at z=exp(2πi/period)."""
    rows = [[[] for _ in range(n)] for _ in range(n)]
    for r, nonzero in entries:
        power = sum(a*b for a, b in zip(indices, r)) % period
        for i, j, value in nonzero:
            rows[i][j].append((power, value))

    # For each subset of columns, append the next row by cofactor expansion.
    # Retain only minors of the current order and stop at the first bad prefix.
    minors = {0: [1]}
    for i, row in enumerate(rows):
        updated = {}
        for subset, minor in minors.items():
            for j, terms in enumerate(row):
                bit = 1 << j
                if not terms or subset & bit:
                    continue
                sign = -1 if (subset >> (j + 1)).bit_count() % 2 else 1
                result = updated.setdefault(subset | bit, [0] * period)
                for power, value in terms:
                    for degree, c in enumerate(minor):
                        if c:
                            result[(degree + power) % period] += sign * value * c
        minors = updated
        leading = minors.get((1 << (i+1)) - 1)
        # Hermitian symmetry makes the determinant a real cosine polynomial.
        if not leading or _sign_at_turn(enumerate(leading), 1, period) <= 0:
            return False
    return True


def first_bad_phase(coeffs: Coefficients, limit: int = 12) -> tuple[Q, ...] | None:
    """First nonpositive phase in order of increasing common denominator.

    Returns None if all sectors through the limit pass. This bounded search
    uses at most 12 displacement coordinates and 100,000 grid points.
    """
    origin, n, blocks = _coefficients(coeffs)
    if type(limit) is not int or not 1 <= limit <= 256 or n > 12 or len(origin) > 3:
        raise ValueError("expected 1 to 3 axes, up to 12 coordinates and limit in 1..256")
    if sum(j**len(origin) for j in range(1, limit+1)) > 100_000:
        raise ValueError("too many grid points for exact phase search")
    if n == 1 and origin == (0,):
        turn = first_negative_turn(blocks, limit, include_zero=True)
        return None if turn is None else (turn,)
    scale = lcm(*(x.denominator for block in blocks.values() for row in block for x in row))
    entries = [(r, [(i, j, int(x*scale)) for i, row in enumerate(block)
                    for j, x in enumerate(row) if x]) for r, block in blocks.items()]
    for period in range(1, limit+1):
        for indices in product(range(period), repeat=len(origin)):
            if gcd(period, *indices) != 1 or indices > tuple(-i % period for i in indices):
                continue
            if not _leading_minors(entries, indices, period, n):
                return tuple(Q(i if 2*i <= period else i-period, period) for i in indices)
    return None
