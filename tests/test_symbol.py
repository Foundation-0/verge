"""Exact finite-period and interior checks against the pin-joint assembler."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verge.exact import require
from verge.lakatos import quad_eval
from verge.periodic import Bar, Cell, bloch, supercell
from verge.stability import STABLE, certify
from verge.symbol import chain, symbol


def test_frustrated():
    b = Q(3, 5)
    trial = (2, 1, -1, -2, -1, 1)
    for rank in (1, 2):
        t = Q(-rank, 50)
        cell = chain(1, b, t, rank=rank)
        coeffs = {r: block[0][0] for r, block in symbol(cell, 1).items()}
        origin = (0,) * rank
        require(coeffs[origin] == rank * Q(21, 25), "constant term")
        require(len(coeffs) == 1 + 4 * rank, "harmonic support")
        for r, value in coeffs.items():
            if r != origin:
                require(r.count(0) == rank - 1, "single-axis shift")
                require(value == {1: -b, 2: Q(1, 4)}[abs(sum(r))], "bar stress")

        # Check the whole Cartesian product including order-12 mixed phases.
        # Symmetric scalar coefficients remove the sine terms.
        for xs in product((1, 0, Q(-1, 2), -1), repeat=rank):
            value = coeffs[origin]
            for j, x in enumerate(xs):
                e = tuple(int(i == j) for i in range(rank))
                value += 2 * coeffs[e] * x + 2 * coeffs[tuple(2 * s for s in e)] * (2*x*x - 1)
            require(value == t + sum((x - b)**2 for x in xs), "completed square")
            require(certify([[value]]).inertia == (1, 0, 0), "mixed finite phases")
        for shape in product(range(1, 6), repeat=rank):
            require(supercell(cell, shape).certify(1).verdict == STABLE, "small periods")

        # A root of unity would make 2 cos(k) a rational algebraic integer.
        # Here 2 cos(k) = 6/5, so the true minimum has no finite period.
        interior = bloch(cell, ((b, Q(4, 5)),) * rank).at(1)
        require(quad_eval(interior, (1, 0)) == t < 0, "incommensurate mode")
        sixth = bloch(cell, (Q(1, 6),) * rank).at(1)
        require(quad_eval(sixth, (1, 0)) == Q(-rank, 100), "sixth root")
        u = tuple(trial[sum(index) % 6] for index in product(range(6), repeat=rank))
        energy = quad_eval(supercell(cell, (6,) * rank).at(1), u)
        require(energy == {1: Q(-3, 25), 2: Q(-36, 25)}[rank], "six-cell wave")
        require(energy / sum(x*x for x in u) == sixth[0][0], "Rayleigh quotient")


def test_fourier_orientation():
    cell = Cell(((0, 0), (1, 1), (2, 1)), ((3, 0), (0, 2)), (
        Bar(0, 1, (-1, 1), 0, 2), Bar(1, 2, (0, 0), 0),
        Bar(0, 2, (2, 0), 0), Bar(1, 1, (0, 1), Q(-3, 7)),
    ), (2, 4, 5))
    stiffness = Q(4, 11)
    blocks = symbol(cell, stiffness)
    require((2, 0) not in blocks, "fixed endpoint contributes only to the constant")
    require(blocks[-1, 1] != blocks[1, -1], "nonzero sine coefficient")
    for (r, s), block in blocks.items():
        require(blocks[-r, -s] == tuple(zip(*block)), "Hermitian symmetry")

    # Evaluate at (i, -1) and compare the full realification, including signs.
    n = len(blocks[0, 0])
    matrix = [[Q(0)] * (2*n) for _ in range(2*n)]
    for (r, s), block in blocks.items():
        x, y = ((1, 0), (0, 1), (-1, 0), (0, -1))[(r + 2*s) % 4]
        for i, j in product(range(n), repeat=2):
            matrix[i][j] += x * block[i][j]
            matrix[i+n][j+n] += x * block[i][j]
            matrix[i+n][j] += y * block[i][j]
            matrix[i][j+n] -= y * block[i][j]
    direct = bloch(cell, (Q(1, 4), Q(1, 2))).at(stiffness)
    require(tuple(map(tuple, matrix)) == direct, "oriented Bloch symbol")

    free = Cell(((0, 0),), ((1, 0),), (Bar(0, 0, (1,), 1),))
    blocks = symbol(free, 1)
    require(len(blocks[(0,)]) == 2, "retain both displacement axes")
    for i, j in product(range(2), repeat=2):
        require(sum(block[i][j] for block in blocks.values()) == 0,
                "retain translation nullspace at the origin")


def test_parameters():
    for args in ((0, 1, 1), (1, 0, 1), (1, -1, 1), (1, Q(1, 2), Q(-1, 4)),
                 (1, float(1), 1), (True, Q(1, 2), 1)):
        try:
            chain(*args)
        except (ValueError, TypeError):
            continue
        raise RuntimeError("invalid chain parameters accepted")


if __name__ == "__main__":
    test_frustrated()
    test_fourier_orientation()
    test_parameters()
