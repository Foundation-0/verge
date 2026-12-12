"""Locate the first nonpositive Bloch sector on a finite grid, exactly."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd

from verge.stability import MARGINAL, UNSTABLE, Matrix, Vector, certify, rational


@dataclass(frozen=True)
class Failure:
    """The cyclic coordinate of cell z is period * turns.z modulo period.

    A buckling witness is ordered by cyclic coordinate, then free displacement.
    For a marginal sector both witness and energy are absent.
    """

    period: int
    turns: Vector
    witness: Vector | None
    energy: Q | None
    verdict: str


def _directions(n, rank):
    # Surjections Z^rank -> Z/n up to relabeling the cyclic coordinate.
    if rank == 1:
        yield (1 % n,)
        return
    units = [k for k in range(2, n) if gcd(k, n) == 1]
    for m in product(range(n), repeat=rank):
        if gcd(*m, n) == 1 and all(m <= tuple(k * x % n for x in m) for k in units):
            yield m


def _turns(m, j, n):
    residues = (j * x % n for x in m)
    return tuple(Q(x if 2 * x <= n else x - n, n) for x in residues)


def _cyclic(blocks, width, n, m):
    """Wrap the convolution on one cyclic quotient, including aliased shifts."""
    first = [[Q(0)] * (n * width) for _ in range(width)]
    for r, block in blocks.items():
        offset = width * (sum(x * y for x, y in zip(m, r)) % n)
        for row, values in zip(first, block):
            for j, value in enumerate(values, offset):
                row[j] += value
    return tuple(tuple(row[-s:] + row[:-s]) for s in range(0, n * width, width) for row in first)


@lru_cache(maxsize=4096)
def _cos_bounds(j, n, scale):
    """Enclose scale*cos(2 pi j/n) by adjacent integers, 0 <= j <= n/2.

    The path matrix with unit off-diagonals and final diagonal -(n mod 2)
    has order h = floor((n-1)/2). Its characteristic polynomial at 2x is
    U_h(x) + (n mod 2) U_{h-1}(x). The sine formula for U gives the desired
    roots, j = 1..h, in descending order. Count roots above a dyadic point by
    Sturm sign changes of the leading minors, skipping zeros. Each minor of
    order s is scaled by scale**s, keeping the recurrence integral.
    """
    if not j or 2 * j == n:
        value = -scale if j else scale
        return value, value
    h = (n - 1) // 2
    lo, hi = -scale, scale
    while hi - lo > 1:
        x = (lo + hi) // 2
        prev, curr, positive, changes = 0, 1, True, 0
        for s in range(1, h + 1):
            diagonal = 2 * x + (scale if s == h and n % 2 else 0)
            prev, curr = curr, diagonal * curr - scale**2 * prev
            if curr and (curr > 0) != positive:
                positive = not positive
                changes += 1
        if changes >= j:
            lo = x
        else:
            hi = x
    return lo, hi


def _frequency(matrix, u, n, width):
    """Identify a negative primitive frequency of a real negative trial."""
    # All smaller periods passed, so no proper divisor can be responsible.
    if n in (1, 2, 3, 4, 6):
        return 1
    ku = [sum(x * y for x, y in zip(row, u) if x and y) for row in matrix]
    # At frequency j, the Fourier trial energy is sum_p h[p] cos(2 pi j p/n).
    # Its mean over all j is h[0] = u^T K u < 0. Pick enough precision that
    # the error in every upper bound is strictly smaller than -h[0].
    h = [sum(x * ku[(i + p * width) % len(u)] for i, x in enumerate(u) if x)
         for p in range(n)]
    scale = 1 << (sum(map(abs, h)) // -h[0]).bit_length()
    for j in range(1, n // 2 + 1):
        if gcd(j, n) != 1:
            continue
        upper = 0
        for p, weight in enumerate(h):
            r = j * p % n
            lo, hi = _cos_bounds(min(r, n - r), n, scale)
            upper += weight * (lo if weight < 0 else hi)
        if upper < 0:
            return j
    raise ArithmeticError("negative cyclic energy without a negative Fourier component")


def first_failure(coeffs: dict[tuple[int, ...], Matrix], limit: int = 32) -> Failure | None:
    """Search common orders 1..limit. None leaves larger orders undecided.

    Every character with reduced common denominator n factors through one
    of the cyclic quotients below. Exact Sylvester inertia on each quotient
    tests all its frequencies at once. Orders above 256 or dense matrices
    larger than 512 are outside this bounded search.
    """
    if type(limit) is not int or not 1 <= limit <= 256:
        raise ValueError("expected a positive period limit up to 256")
    if not coeffs or not isinstance(next(iter(coeffs)), tuple):
        raise ValueError("expected Fourier blocks indexed by integer tuples")
    rank = len(next(iter(coeffs)))
    origin = (0,) * rank
    if not 1 <= rank <= 3 or origin not in coeffs or not coeffs[origin]:
        raise ValueError("expected one to three axes and a nonempty constant block")
    width = len(coeffs[origin])
    if width > 512:
        raise ValueError("cyclic matrix order exceeds 512")
    blocks = {}
    for r, block in coeffs.items():
        if type(r) is not tuple or len(r) != rank or any(type(x) is not int for x in r):
            raise ValueError("invalid harmonic")
        if len(block) != width or any(len(row) != width for row in block):
            raise ValueError("inconsistent block dimensions")
        blocks[r] = tuple(tuple(map(rational, row)) for row in block)
    for r, block in blocks.items():
        if blocks.get(tuple(-x for x in r)) != tuple(zip(*block)):
            raise ValueError("expected conjugate-transpose symmetry")

    for n in range(1, limit + 1):
        if n * width > 512:
            raise ValueError("cyclic matrix order exceeds 512")
        marginal = None
        for m in _directions(n, rank):
            matrix = _cyclic(blocks, width, n, m)
            result = certify(matrix)
            if result.verdict == UNSTABLE:
                j = _frequency(matrix, result.witness, n, width)
                # Relabel the cyclic coordinate by j to make the failing
                # Bloch phase the fundamental one, preserving trial energy.
                inv = pow(j, -1, n)
                witness = tuple(result.witness[(inv * s % n) * width + i]
                                for s in range(n) for i in range(width))
                return Failure(n, _turns(m, j, n), witness, result.energy, UNSTABLE)
            if result.verdict == MARGINAL:
                # Proper divisors passed. Singularity at any primitive root
                # implies it at all conjugates since the determinant is rational
                # in the root. Continue to prefer a negative sector at this n.
                marginal = Failure(n, _turns(m, 1, n), None, None, MARGINAL)
        if marginal is not None:
            return marginal
    return None
