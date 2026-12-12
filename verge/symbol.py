"""Real rational Fourier blocks for the fixed-period tangent stiffness."""

from collections import defaultdict
from fractions import Fraction as Q

from verge.periodic import Bar, Cell, Index
from verge.stability import Matrix, rational


def symbol(cell: Cell, stiffness: Q) -> dict[Index, Matrix]:
    """Return C[r] in K(k) = sum_r C[r] exp(i k.r).

    Only supports repeated in every copy are removed. A free translation
    therefore gives a null mode at k = 0, even if a finite-period calculation
    gauges it away. Changing the dimension at one phase would break the
    Fourier identity.
    """
    stiffness = rational(stiffness)
    dim = len(cell.points[0])
    free = [i for i in range(dim * len(cell.points)) if i not in cell.fixed]
    if not free:
        raise ValueError("expected at least one free displacement")
    slot = {j: i for i, j in enumerate(free)}
    origin = (0,) * len(cell.periods)
    blocks = defaultdict(lambda: [[Q(0)] * len(free) for _ in free])
    constant = blocks[origin]
    for bar, d in zip(cell.bars, cell.directions, strict=True):
        # Expand (z^r u_j - u_i)* H (z^r u_j - u_i). The two cross
        # terms may coincide, including with the constant block.
        forward = blocks[bar.shift]
        reverse = blocks[tuple(-s for s in bar.shift)]
        for h, x in enumerate(d):
            i, j = slot.get(dim * bar.i + h), slot.get(dim * bar.j + h)
            if i is None and j is None:
                continue
            for axis, y in enumerate(d):
                p, q = slot.get(dim * bar.i + axis), slot.get(dim * bar.j + axis)
                entry = stiffness * bar.weight * x * y
                if h == axis:
                    entry += bar.stress
                if i is not None and p is not None:
                    constant[i][p] += entry
                if j is not None and q is not None:
                    constant[j][q] += entry
                if i is not None and q is not None:
                    forward[i][q] -= entry
                    reverse[q][i] -= entry
    return {r: tuple(map(tuple, block)) for r, block in blocks.items()
            if r == origin or any(map(any, block))}


def chain(a: Q, b: Q, t: Q, *, rank: int = 1) -> Cell:
    """A transversely guided chain or square grid with one free coordinate.

    An unstressed unit tether connects each slider to a fixed support.
    Opposite copies of each in-plane bar balance the prestress. For a
    transverse displacement these bars only contribute geometric stiffness.
    At unit material stiffness the tangent becomes
    t + a sum_j (cos(k_j) - b)^2.
    """
    a, b, t = map(rational, (a, b, t))
    if type(rank) is not int or rank not in (1, 2):
        raise ValueError("expected a chain or a square grid")
    tether = rank * a * (1 - b)**2 + t
    if a <= 0 or not 0 < abs(b) < 1 or tether <= 0:
        raise ValueError("expected a > 0, 0 < |b| < 1 and positive tether weight")
    zero = (0,) * rank
    axes = tuple(tuple(int(i == j) for i in range(rank)) for j in range(rank))
    bars = [Bar(0, 1, zero, 0, tether)]
    for e in axes:
        for distance, stress in ((1, a*b), (2, -a/4)):
            # w L² > 2|s| allows a positive rest length and axial
            # tangent even at high prestress. Only s acts on the slider.
            weight = 1 + 2*abs(stress)/distance**2
            bars.append(Bar(0, 0, tuple(distance*x for x in e), stress, weight))
    return Cell((zero + (0,), zero + (1,)), tuple(e + (0,) for e in axes),
                tuple(bars), tuple(i for i in range(2 * (rank + 1)) if i != rank))
