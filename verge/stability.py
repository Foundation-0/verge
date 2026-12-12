"""Exact inertia, negative directions and stiffness boundaries for rational forms."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from math import gcd, isqrt, lcm, prod

from verge.exact import require
from verge.lakatos import primitive_int_vec

Vector = tuple[Q, ...]
Matrix = tuple[Vector, ...]
STABLE = "CERTIFIED_STABLE"
MARGINAL = "MARGINAL_MECHANISM"
UNSTABLE = "UNSTABLE_BUCKLING"


def rational(value: int | Q) -> Q:
    if type(value) not in (int, Q):
        raise TypeError("expected an integer or Fraction")
    return value if type(value) is Q else Q(value)


def _symmetric(rows) -> Matrix:
    a = tuple(tuple(map(rational, row)) for row in rows)
    if any(len(row) != len(a) for row in a) or any(
        a[i][j] != a[j][i] for i in range(len(a)) for j in range(i)
    ):
        raise ValueError("expected a symmetric square matrix")
    return a


@dataclass(frozen=True)
class Certificate:
    inertia: tuple[int, int, int]
    witness: Vector | None = None
    energy: Q | None = None

    @property
    def verdict(self) -> str:
        _, zero, negative = self.inertia
        return UNSTABLE if negative else MARGINAL if zero else STABLE


def witness_energy(entries, witness: Vector) -> Q:
    """Replay a vector against nonzero (row, column, value) triples, both triangles."""
    total = Q(0)
    for i, j, x in entries:
        if not (0 <= i < len(witness) and 0 <= j < len(witness)):
            raise ValueError("matrix coordinate outside witness")
        total += rational(x) * rational(witness[i]) * rational(witness[j])
    return total


def _integers(row: Vector) -> dict[int, int]:
    scale = lcm(*(x.denominator for x in row))
    return {j: x.numerator * (scale // x.denominator) for j, x in enumerate(row) if x}


def _subtract(row: dict[int, int], pivot: dict[int, int], j: int) -> None:
    """Clear column j, keeping a positive multiple of the new Schur row."""
    a, b = pivot[j], row[j]
    factor = gcd(a, b) * (1 if a > 0 else -1)
    a, b = a // factor, b // factor
    for k in row:
        row[k] *= a
    for k, x in pivot.items():
        value = row.get(k, 0) - b * x
        if value:
            row[k] = value
        else:
            del row[k]
    common = gcd(*row.values())
    if common > 1:
        for k in row:
            row[k] //= common


def _eliminate(matrix: Matrix, kernel: list[Vector] | None = None) -> Certificate:
    # Each sparse row is independently scaled by a positive integer or rational.
    # Signs, zero pattern and the equations for back substitution are unchanged.
    rows = {i: _integers(row) for i, row in enumerate(matrix)}
    history = []
    pos = neg = 0
    witness = energy = None

    def lift(seed: dict[int, int]) -> Vector:
        v = [Q(seed.get(i, 0)) for i in range(len(matrix))]
        for p, row in reversed(history):
            v[p] = -sum((a * v[j] for j, a in row.items() if j != p), Q(0)) / row[p]
        return tuple(primitive_int_vec(v))

    while rows:
        i = min((p for p, r in rows.items() if p in r),
                key=lambda p: len(rows[p]), default=None)
        if i is not None:
            pivot = rows.pop(i)
            if pivot[i] > 0:
                pos += 1
            else:
                neg += 1
                if witness is None:
                    witness = lift({i: 1})
            if witness is None:
                history.append((i, pivot))
            for p in pivot:
                if p != i:
                    _subtract(rows[p], pivot, i)
        else:
            i = next((p for p, r in rows.items() if r), None)
            if i is None:
                break
            # The pivot [[0,b],[b,0]] contributes one sign of each kind.
            # Its two rows already solve for the opposite coordinates.
            left = rows.pop(i)
            j = next(iter(left))
            right = rows.pop(j)
            if witness is None:
                witness = lift({i: 1, j: -1 if left[j] > 0 else 1})
            pos += 1
            neg += 1
            for p in (left.keys() | right.keys()) - {i, j}:
                if j in rows[p]:
                    _subtract(rows[p], left, j)
                if i in rows[p]:
                    _subtract(rows[p], right, i)

    if witness is not None:
        entries = ((i, j, x) for i, row in enumerate(matrix) for j, x in enumerate(row) if x)
        energy = witness_energy(entries, witness)
        require(energy < 0, "failed exact witness replay")
    elif kernel is not None:
        kernel.extend(lift({i: 1}) for i in rows)
    return Certificate((pos, len(rows), neg), witness, energy)


def certify(matrix) -> Certificate:
    """Sylvester inertia in positive, zero, negative order."""
    return _eliminate(_symmetric(matrix))


def restrict(matrix: Matrix, basis: list[Vector]) -> Matrix:
    """Pull a symmetric form back to the coordinates of a row basis."""
    products = [tuple(sum((x * y for x, y in zip(row, v, strict=True) if x and y), Q(0))
                      for row in matrix) for v in basis]
    return tuple(tuple(sum((x * y for x, y in zip(row, v, strict=True) if x and y), Q(0))
                       for row in products) for v in basis)


@dataclass(frozen=True)
class Pencil:
    """Tangent stiffness k M + G in the free displacement coordinates."""

    material: Matrix
    geometric: Matrix

    def __post_init__(self):
        object.__setattr__(self, "material", _symmetric(self.material))
        object.__setattr__(self, "geometric", _symmetric(self.geometric))
        if len(self.material) != len(self.geometric):
            raise ValueError("incompatible stiffness dimensions")

    def at(self, k: int | Q) -> Matrix:
        k = rational(k)
        return tuple(tuple(k * a + b if a else b for a, b in zip(m, g))
                     for m, g in zip(self.material, self.geometric))

    def certify(self, k: int | Q) -> Certificate:
        return _eliminate(self.at(k))

    def mechanisms(self) -> Certificate:
        """Geometric inertia on ker M = ker A for positive axial weights."""
        basis = []
        if _eliminate(self.material, basis).inertia[2]:
            raise ValueError("material stiffness must be positive semidefinite")
        result = _eliminate(restrict(self.geometric, basis))
        if result.witness is None:
            return result
        # Return the displacement in the original free coordinates.
        lifted = tuple(sum(a * x for a, x in zip(result.witness, col)) for col in zip(*basis))
        return Certificate(result.inertia, lifted, result.energy)


def critical_stiffness(pencil: Pencil, *, bracket_only: bool = False) -> tuple[Q, Q]:
    """Infimum for strict stability at k >= 0. Equal endpoints give an exact root.

    The default recovers even large rational roots. For large algebraic problems
    bracket_only stops after 12 decimal places of absolute accuracy.
    """
    if pencil.mechanisms().verdict != STABLE:
        raise ValueError("no finite stiffness gives strict stability on the mechanism space")
    lo, hi = Q(0), Q(1)
    if pencil.certify(lo).verdict != UNSTABLE:
        return lo, lo
    while pencil.certify(hi).verdict == UNSTABLE:
        lo, hi = hi, hi * 2
    if pencil.certify(hi).verdict == MARGINAL:
        return hi, hi

    # Clear denominators row by row in det(k M + G). The product of the
    # row 1-norms bounds every integer coefficient by the Leibniz formula.
    # Thus it bounds the reduced denominator of any rational root.
    bound = prod(sum(map(abs, _integers(m + g).values()))
                 for m, g in zip(pencil.material, pencil.geometric))
    target = Q(1, 10**12)
    while True:
        while hi - lo >= target:
            mid = (lo + hi) / 2
            verdict = pencil.certify(mid).verdict
            if verdict == MARGINAL:
                return mid, mid
            if verdict == STABLE:
                hi = mid
            else:
                lo = mid
        # Two distinct rationals with denominators <= D differ by >= 1/D².
        d = isqrt(int(1 / (hi - lo)))
        candidate = ((lo + hi) / 2).limit_denominator(d)
        if lo < candidate < hi and pencil.certify(candidate).verdict == MARGINAL:
            return candidate, candidate
        if bracket_only or d >= bound:
            return lo, hi
        target = max(target**2, Q(1, bound**2))
