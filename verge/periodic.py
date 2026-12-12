"""Fixed-period pin joints, finite quotients and exact Bloch forms.

Coordinates are ordered by cell, joint and axis. Fixed components and one
representative of each free uniform translation are omitted. Nonreal phases
append a second copy for the coefficient of i sqrt(D).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction as Q
from itertools import product
from math import lcm

from verge.lakatos import basis_rank
from verge.stability import Certificate, MARGINAL, Pencil, STABLE, UNSTABLE, Vector, rational

Index = tuple[int, ...]
Phase = Vector | tuple[tuple[Q, Q], ...]


@dataclass(frozen=True)
class Bar:
    i: int
    j: int
    shift: Index
    stress: Q
    weight: Q = Q(1)


@dataclass(frozen=True)
class Cell:
    points: tuple[Vector, ...]
    periods: tuple[Vector, ...]
    bars: tuple[Bar, ...]
    fixed: Index = ()
    directions: tuple[Vector, ...] = field(init=False, repr=False)

    def __post_init__(self):
        if not self.points or not self.bars:
            raise ValueError("missing points or bars")
        dim = len(self.points[0])
        width = dim * len(self.points)
        for name in ("points", "periods"):
            data = tuple(tuple(map(rational, v)) for v in getattr(self, name))
            if dim not in (2, 3) or any(len(v) != dim for v in data):
                raise ValueError("expected consistent 2D or 3D coordinates")
            object.__setattr__(self, name, data)
        if basis_rank(list(self.periods)) != len(self.periods):
            raise ValueError("dependent period vectors")
        if any(type(i) is not int or not 0 <= i < width for i in self.fixed):
            raise ValueError("invalid support component")
        object.__setattr__(self, "fixed", tuple(self.fixed))
        bars, directions = [], []
        residual = [Q(0)] * width
        for b in self.bars:
            if any(type(i) is not int or not 0 <= i < len(self.points) for i in (b.i, b.j)):
                raise ValueError("invalid bar endpoint")
            if len(b.shift) != len(self.periods) or any(type(s) is not int for s in b.shift):
                raise ValueError("invalid cell shift")
            b = Bar(b.i, b.j, tuple(b.shift), rational(b.stress), rational(b.weight))
            direction = tuple(self.points[b.j][h] - self.points[b.i][h] +
                              sum(s * p[h] for s, p in zip(b.shift, self.periods))
                              for h in range(dim))
            if not any(direction) or b.weight <= 0:
                raise ValueError("expected nonzero length and positive axial weight")
            for h, x in enumerate(direction):
                residual[dim * b.i + h] -= b.stress * x
                residual[dim * b.j + h] += b.stress * x
            bars.append(b)
            directions.append(direction)
        if any(x for i, x in enumerate(residual) if i not in self.fixed):
            raise ValueError("prestress violates Maxwell equilibrium at a free component")
        object.__setattr__(self, "bars", tuple(bars))
        object.__setattr__(self, "directions", tuple(directions))


def _rotation(turn: Q, radicand: int):
    """Rational matrix for multiplication by exp(2 pi i turn)."""
    if not radicand:
        return ((1 if turn % 1 == 0 else -1,),)
    if radicand == 1:
        c, s = ((1, 0), (0, 1), (-1, 0), (0, -1))[int(4 * (turn % 1))]
    else:
        a, b = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))[int(6 * (turn % 1))]
        c, s = Q(a, 2), Q(b, 2)
    return ((c, -radicand * s), (s, c))


def _unit_rotation(units, shift, radicand):
    """Power a product of rational unit multipliers, conjugating for negative shifts."""
    a, b = 1, 0
    for (c, s), n in zip(units, shift, strict=True):
        if n < 0:
            n, s = -n, -s
        while n:
            if n % 2:
                a, b = a * c - b * s, a * s + b * c
            c, s = c * c - s * s, 2 * c * s
            n //= 2
    return ((a, -b), (b, a)) if radicand else ((a,),)


def _rotations(cell: Cell, phase: Phase):
    if phase and isinstance(phase[0], tuple):
        units = tuple((rational(c), rational(s)) for c, s in phase)
        if any(c * c + s * s != 1 for c, s in units):
            raise ValueError("expected rational points on the unit circle")
        radicand = int(any(s for c, s in units))
        identity = all(c == 1 for c, s in units)
        rotations = (_unit_rotation(units, b.shift, radicand) for b in cell.bars)
    else:
        turns = tuple(map(rational, phase))
        order = lcm(*(q.denominator for q in turns))
        if order not in (1, 2, 3, 4, 6):
            raise ValueError("supported Bloch orders are 1, 2, 3, 4 and 6")
        radicand = {3: 3, 4: 1, 6: 3}.get(order, 0)
        identity = order == 1
        rotations = (_rotation(sum(q * s for q, s in zip(turns, b.shift)), radicand)
                     for b in cell.bars)
    return identity, radicand, rotations


def _assemble(cell: Cell, shape: Index, shifts: tuple[Index, ...], phase: Phase) -> Pencil:
    dim = len(cell.points[0])
    width = len(cell.points) * dim
    identity, radicand, rotations = _rotations(cell, phase)
    metric = (1, radicand) if radicand else (1,)
    copies = {index: i for i, index in enumerate(product(*(range(n) for n in shape)))}
    pinned = {c * width + j for c in copies.values() for j in cell.fixed}
    if identity:
        pinned.update(set(range(dim)) - {j % dim for j in cell.fixed})
    free = [i for i in range(width * len(copies)) if i not in pinned]
    slots = {j: i for i, j in enumerate(free)}
    size = len(free) * len(metric)
    mat = [[Q(0)] * size for _ in range(size)]
    geo = [[Q(0)] * size for _ in range(size)]

    for bar, d, delta, rot in zip(cell.bars, cell.directions, shifts, rotations, strict=True):
        for index, c in copies.items():
            target = tuple((x + s) % n for x, s, n in zip(index, delta, shape))
            a = c * width + bar.i * dim
            b = copies[target] * width + bar.j * dim
            for part, scale in enumerate(metric):
                # One sparse row per component of the relative displacement.
                axial = {}
                for h, x in enumerate(d):
                    row = {}
                    if a + h in slots:
                        row[slots[a + h] + part * len(free)] = -1
                    if b + h in slots:
                        for j, z in enumerate(rot[part]):
                            if z:
                                col = slots[b + h] + j * len(free)
                                row[col] = row.get(col, 0) + z
                    for i, y in row.items():
                        if x and y:
                            axial[i] = x * y
                        for j, z in row.items():
                            geo[i][j] += scale * bar.stress * y * z
                for i, y in axial.items():
                    for j, z in axial.items():
                        mat[i][j] += scale * bar.weight * y * z
    return Pencil(mat, geo)


def quotient(cell: Cell, shape: Index, projection: tuple[Index, ...]) -> Pencil:
    """Reduce integer shifts by the rows of projection, modulo shape."""
    if any(type(n) is not int or n <= 0 for n in shape):
        raise ValueError("positive integer periods required")
    if len(shape) != len(projection) or any(
        len(row) != len(cell.periods) or any(type(x) is not int for x in row)
        for row in projection
    ):
        raise ValueError("invalid quotient map")
    shifts = tuple(tuple(sum(x * y for x, y in zip(row, b.shift)) for row in projection)
                   for b in cell.bars)
    return _assemble(cell, shape, shifts, ())


def supercell(cell: Cell, shape: Index) -> Pencil:
    """Periodic repetition with fixed periods and supports repeated per cell."""
    n = len(cell.periods)
    return quotient(cell, shape, tuple(tuple(int(i == j) for i in range(n)) for j in range(n)))


def bloch(cell: Cell, phase: Phase) -> Pencil:
    """One-cell symbol in turns or explicit rational (cos, sin) pairs."""
    if len(phase) != len(cell.periods):
        raise ValueError("one phase per period required")
    return _assemble(cell, (), ((),) * len(cell.bars), phase)


@dataclass(frozen=True)
class Scan:
    supercells: dict[Index, Certificate]
    sectors: dict[Phase, Certificate]
    mechanisms: Certificate

    @property
    def verdict(self) -> str:
        outcomes = {c.verdict for c in (*self.supercells.values(), *self.sectors.values())}
        return UNSTABLE if UNSTABLE in outcomes else MARGINAL if MARGINAL in outcomes else STABLE


def default_grid(rank: int):
    """Small finite scan, with two extra long-wave probes for planar periods."""
    shapes = tuple(product((1, 2), repeat=rank))
    phases = tuple(q for q in product((0, Q(1, 2), Q(1, 3)), repeat=rank) if any(q))
    if rank == 2:
        shapes += ((3, 1), (1, 4))
        phases += (
            (Q(1, 3), Q(-1, 3)),
            ((Q(99, 101), Q(20, 101)), (Q(24, 25), Q(7, 25))),
            ((1, 0), (Q(143, 145), Q(24, 145))),
        )
    return shapes, phases


def scan(cell: Cell, k: Q, *, shapes=None, phases=None) -> Scan:
    """Use the default grid or an explicit finite set, always including the primitive cell."""
    unit = (1,) * len(cell.periods)
    if shapes is None and phases is None:
        shapes, phases = default_grid(len(unit))
    base = supercell(cell, unit)
    cells = {unit: base.certify(k)}
    for shape in shapes or ():
        if any(type(n) is not int for n in shape):
            raise ValueError("integer cell counts required")
        if shape != unit:
            cells[shape] = supercell(cell, shape).certify(k)
    sectors = {phase: bloch(cell, phase).certify(k) for phase in phases or ()}
    return Scan(cells, sectors, base.mechanisms())
