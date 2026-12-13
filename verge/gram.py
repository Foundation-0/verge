"""Real rational Gram lifts for Hermitian trigonometric matrix polynomials.

C[r] multiplies exp(+i r.k), so the block monomial at p is exp(-i p.k) I.
Off-diagonal Fourier blocks can be nonsymmetric. No numerical operation,
including the optional NumPy search, is part of certificate acceptance.
"""

from __future__ import annotations

from array import array
import ctypes as ct
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, lcm
from pathlib import Path
import subprocess
import tempfile

Matrix = tuple[tuple[Q, ...], ...]
Mask = tuple[tuple[int, ...], ...]
Coefficients = dict[tuple[int, ...], Matrix]


@dataclass(frozen=True)
class Gram:
    degree: int
    epsilon: Q
    # With explicit masks, store one square matrix per mask in the same order.
    # The empty mask list denotes the original single dense tensor basis.
    matrix: Matrix | tuple[Matrix, ...]
    blocks: tuple[Mask, ...] = ()
    bits: int | None = None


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


def _cosets(origin, degree, blocks):
    """Group taps by the quotient of F_2^d by the span of supported shifts."""
    def parity(point):
        return sum((x & 1) << i for i, x in enumerate(point))

    pivots = {}

    def reduce(v):
        for bit in sorted(pivots, reverse=True):
            if v & bit:
                v ^= pivots[bit]
        return v

    for r in blocks:
        v = reduce(parity(r))
        if v:
            pivots[1 << (v.bit_length()-1)] = v
    parts = {}
    for p in product(range(degree+1), repeat=len(origin)):
        parts.setdefault(reduce(parity(p)), []).append(p)
    return tuple(map(tuple, parts.values()))


def _pressure(masks, degree, blocks):
    """Keep cheapest reads of each frequency, breaking ties toward the centre."""
    cost = {p: sum(abs(2*x-degree) for x in p) for mask in masks for p in mask}
    best = {}
    taps = {}
    for mask in masks:
        for p in mask:
            for q in mask:
                r = tuple(x-y for x, y in zip(p, q))
                if r not in blocks or p == q:
                    continue
                score = (cost[p] + cost[q], min(cost[p], cost[q]))
                if r not in best or score < best[r]:
                    best[r], taps[r] = score, set()
                if score == best[r]:
                    taps[r].update((p, q))
    keep = set().union(*taps.values()) if taps else {min(cost, key=cost.get)}
    return tuple(part for mask in masks if (part := tuple(p for p in mask if p in keep)))


def _groups(masks, n):
    """Index all reads, including those whose target is an implicit zero."""
    groups = {}
    for k, mask in enumerate(masks):
        for i, p in enumerate(mask):
            for j, q in enumerate(mask):
                r = tuple(x - y for x, y in zip(p, q))
                groups.setdefault(r, []).append((k, i*n, j*n))
    return groups


def _layout(origin, n, cert):
    if type(cert.degree) is not int or cert.degree < 0 or type(cert.blocks) is not tuple:
        raise ValueError("invalid mask header")
    if cert.bits is not None and (type(cert.bits) is not int or not 2 <= cert.bits <= 40):
        raise ValueError("invalid rounding precision")
    if not cert.blocks:
        _order(origin, n, cert.degree)
        basis = tuple(product(range(cert.degree+1), repeat=len(origin)))
        return (basis,), (cert.matrix,)
    if len(cert.matrix) != len(cert.blocks):
        raise ValueError("wrong block count")
    seen = set()
    for mask in cert.blocks:
        if type(mask) is not tuple or not mask or (len(seen)+len(mask))*n > 512:
            raise ValueError("invalid mask size")
        for p in mask:
            if (type(p) is not tuple or len(p) != len(origin)
                    or any(type(v) is not int or not 0 <= v <= cert.degree for v in p)
                    or p in seen):
                raise ValueError("invalid or duplicate tap")
            seen.add(p)
    return cert.blocks, cert.matrix


def verify_gram(coeffs: Coefficients, cert: Gram) -> bool:
    """Reconstruct every harmonic, including missing ones, and check strict LDL."""
    if type(cert) is not Gram:
        return False
    try:
        origin, n, blocks = _coefficients(coeffs)
        epsilon = _rational(cert.epsilon)
        masks, matrices = _layout(origin, n, cert)
        matrices = tuple(_square(a, n*len(mask)) for a, mask in zip(matrices, masks, strict=True))
    except (TypeError, ValueError, KeyError, AttributeError, IndexError):
        return False
    if epsilon <= 0 or any(a != tuple(zip(*a)) for a in matrices):
        return False
    groups = _groups(masks, n)
    if not blocks.keys() <= groups.keys():
        return False
    for r, pairs in groups.items():
        for i, j in product(range(n), repeat=2):
            target = blocks[r][i][j] if r in blocks else 0
            if r == origin and i == j:
                target -= epsilon
            if sum(matrices[k][p+i][q+j] for k, p, q in pairs) != target:
                return False
    return all(map(_positive, matrices))


@lru_cache(maxsize=1)
def _c_verifier():
    with tempfile.TemporaryDirectory() as tmp:
        lib = Path(tmp) / "gram.so"
        subprocess.run(["cc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                        "-fPIC", "-shared", str(Path(__file__).with_name("gram_verify.c")),
                        "-o", str(lib)], check=True)
        fn = ct.CDLL(str(lib)).verge_gram
    fn.argtypes = [ct.c_void_p, ct.c_size_t]
    fn.restype = ct.c_int
    return fn


def _append_square(words, a, size):
    if len(a) != size:
        raise ValueError("invalid row count")
    for row in a:
        if len(row) != size:
            raise ValueError("invalid column count")
        for x in row:
            if type(x) is not Q and type(x) is not int:
                raise ValueError("expected exact entry")
            words.append(x.numerator)
            words.append(x.denominator)


def _native_gram(coeffs, cert):
    """Marshal rationals without narrowing. A negative status requests Python."""
    if type(cert) is not Gram or not coeffs:
        return 0
    try:
        origin = (0,) * len(next(iter(coeffs)))
        n = len(coeffs[origin])
        if not origin or not 1 <= n <= 512:
            return 0
        masks, matrices = _layout(origin, n, cert)
        if len(origin) > 3 or len(coeffs)*n*n > 1 << 20:
            return -1
        words = [len(origin), n, cert.degree, len(coeffs), len(masks)]
        for r in coeffs:
            if (type(r) is not tuple or len(r) != len(origin)
                    or any(type(j) is not int for j in r)):
                return 0
            words.extend(r)
        for mask in masks:
            words.append(len(mask))
            for p in mask:
                words.extend(p)
        eps = _rational(cert.epsilon)
        words.extend((eps.numerator, eps.denominator))
        for c in coeffs.values():
            _append_square(words, c, n)
        for mask, a in zip(masks, matrices, strict=True):
            _append_square(words, a, n*len(mask))
        data = array("q", words)
    except OverflowError:
        return -1
    except (TypeError, ValueError, KeyError, AttributeError, IndexError):
        return 0
    return _c_verifier()(*data.buffer_info())


def verify_gram_c(coeffs: Coefficients, cert: Gram) -> bool:
    """Check all harmonic sums and strict pivots in C, retrying wide inputs in Q."""
    status = _native_gram(coeffs, cert)
    return verify_gram(coeffs, cert) if status < 0 else status == 1


def _separable(origin, blocks, degree, epsilon, prune):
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
    if prune and len(origin) > 1:
        # Keep exactly the axial taps used by nonzero squares. Leave
        # legacy one-dimensional chains in their original wire format.
        active = [i for i, row in enumerate(matrix) if row[i]] or [0]
        basis = tuple(product(range(degree+1), repeat=len(origin)))
        mask = tuple(basis[i] for i in active)
        extra = (minimum - epsilon)/len(active)
        a = tuple(tuple(matrix[i][j] + (extra if i == j else 0) for j in active)
                  for i in active)
        return Gram(degree, epsilon, (a,), (mask,))
    for i, row in enumerate(matrix):
        row[i] += (minimum - epsilon)/size
    return Gram(degree, epsilon, tuple(map(tuple, matrix)))


def _round(matrix, index, counts, targets, sizes, scale, degree, epsilon, masks):
    """Try every bit depth in order. Positive definiteness need not be monotone."""
    ids = index.tolist()
    counts = counts.tolist()
    # Work on the physical grid for ordinary magnitudes. Change the unit by
    # a power of two for extreme scales to keep tiny or huge symbols usable.
    exponent = scale.numerator.bit_length() - scale.denominator.bit_length()
    unit_scale = Q(2)**exponent if abs(exponent) > 16 else Q(1)
    values = (matrix * float(scale/unit_scale)).tolist()
    for bits in range(2, 41):
        grid = 1 << bits
        rounded = [round(x * grid) for x in values]
        sums = [0] * len(targets)
        for i, x in zip(ids, rounded):
            sums[i] += x
        unit = unit_scale/grid
        shifts = [(x - unit*total)/count for x, total, count in zip(targets, sums, counts)]
        exact = [unit*x + shifts[i] for i, x in zip(ids, rounded)]
        matrices = []
        start = 0
        for size in sizes:
            end = start + size*size
            a = tuple(tuple(exact[i:i+size]) for i in range(start, end, size))
            if not _positive(a):
                break
            matrices.append(a)
            start = end
        else:
            return Gram(degree, epsilon, tuple(matrices), masks, bits)
    return None


def _project(origin, n, blocks, degree, epsilon, scale, masks):
    """Project onto the product of PSD cones, then onto shared coefficient sums."""
    import numpy as np

    sizes = [n*len(mask) for mask in masks]
    labels = [np.empty((size, size), dtype=int) for size in sizes]
    targets = []
    for r, pairs in _groups(masks, n).items():
        indices = len(targets) + np.arange(n*n).reshape(n, n)
        for k, p, q in pairs:
            labels[k][p:p+n, q:q+n] = indices
        for i, j in product(range(n), repeat=2):
            value = blocks[r][i][j] if r in blocks else Q(0)
            targets.append(value - epsilon if r == origin and i == j else value)
    index = np.concatenate([a.ravel() for a in labels])
    counts = np.bincount(index)
    goal = np.asarray([float(x / scale) for x in targets])
    flat = (goal / counts)[index]
    matrices = []
    offset = 0
    for size in sizes:
        matrices.append(flat[offset:offset+size*size].reshape(size, size))
        offset += size*size
    for step in range(480):
        factors = [np.linalg.eigh(a) for a in matrices]
        if all(w[0] > 0 for w, _ in factors):
            return _round(flat, index, counts, targets, sizes, scale, degree, epsilon, masks)
        floor = 2**(-6 - 4*(step//120))
        for a, (values, vectors) in zip(matrices, factors):
            a[:] = (vectors * np.maximum(values, floor)) @ vectors.T
        sums = np.bincount(index, weights=flat)
        flat += ((goal - sums) / counts)[index]
        for a in matrices:
            a[:] = (a + a.T)/2
    return None


def gram(coeffs: Coefficients, degree: int = 2, *, epsilon: Q | None = None,
         prune: bool = True) -> Gram | None:
    """Seek a strict rational lift. None means no certificate was found.

    Degree is a bound in each variable. An explicitly requested epsilon must
    be positive. The scalar separable path defaults to half its exact minimum.
    Set prune=False to search every tap in each parity coset immediately.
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
        cert = _separable(origin, blocks, degree, epsilon, prune)
    else:
        scale = max(blocks[origin][i][i] for i in range(n))
        if scale <= 0 or epsilon is not None and epsilon >= scale:
            return None
        # In a positive symbol every entry is bounded by the largest mean
        # diagonal (integrate pointwise Cauchy-Schwarz).
        if any(abs(x) > scale for block in blocks.values() for row in block for x in row):
            return None
        masks = _cosets(origin, degree, blocks)
        margin = epsilon or scale/(1 << 24)
        if prune:
            sparse = _pressure(masks, degree, blocks)
            if sparse != masks:
                cert = _project(origin, n, blocks, degree, margin, scale, sparse)
                if cert is not None and verify_gram(blocks, cert):
                    return cert
        cert = _project(origin, n, blocks, degree, margin, scale, masks)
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
