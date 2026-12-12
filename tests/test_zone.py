"""Exact checks for the phase reductions and witnesses in docs/ZONE.md."""
from fractions import Fraction as Q
from itertools import product
from math import gcd
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verge.lakatos import quad_eval
from verge.lattices import kagome, reentrant, square_diagonal, triangular, warren
from verge.periodic import Bar, Cell, bloch, quotient
from verge.stability import MARGINAL, STABLE, UNSTABLE


def short_grids(cell, stiffness):
    """Cover the full product of signed short phases, including mixed orders."""
    phases = set(product((0, 3, 4, 6, 8, 9), repeat=len(cell.periods)))
    # A cyclic quotient with projection p contains all multiples of p / n.
    # Start with the largest orders to avoid repeating their subgroups.
    for phase in sorted(phases, key=lambda v: (gcd(12, *v), v)):
        if phase in phases:
            g = gcd(12, *phase)
            n = 12 // g
            p = tuple(x // g for x in phase)
            yield phase, quotient(cell, (n,), (p,)).certify(stiffness).verdict
            for j in range(n):
                phases.discard(tuple(j * x % 12 for x in phase))


def cubic(a, t):
    """Realize Optifab's cubic bars at unit multiplier via weight=(κ−q)/|d|²."""
    pins = tuple(tuple(Q(sign * (i == j), 4) for j in range(3))
                 for i in range(3) for sign in (-1, 1))
    bars = [Bar(0, 1+j, (0, 0, 0), t/2, 8*(a[j//2] - t)) for j in range(6)]
    for i in range(3):
        face = tuple(int(i != j) for j in range(3))
        bars.append(Bar(0, 0, face, -t/2, (Q(1, 8) + t/2)/2))
    bars.append(Bar(0, 0, (1, 1, 1), 0, Q(1, 24)))
    return Cell(((0, 0, 0), *pins), ((1, 0, 0), (0, 1, 0), (0, 0, 1)),
                tuple(bars), tuple(range(3, 21)))


class TestZone(unittest.TestCase):
    def check_grid(self, cell, k):
        for phase, verdict in short_grids(cell, k):
            self.assertEqual(verdict, STABLE, phase)

    def test_planar_interiors(self):
        p = (Q(99, 101), Q(20, 101))
        q = (Q(24, 25), Q(7, 25))
        cases = (
            (triangular(Q(17, 10), Q(3, 7)), Q(3, 13), (p, q)),
            (reentrant(Q(3, 2), Q(1)), Q(11, 13),
             ((Q(249999, 250001), Q(1000, 250001)), (Q(143, 145), Q(24, 145)))),
            (square_diagonal(Q(3, 2), Q(17, 32)), Q(1, 10), (q, p)),
        )
        for cell, k, units in cases:
            self.check_grid(cell, k)
            result = bloch(cell, units).certify(k)
            self.assertEqual(result.inertia[2], 2)
            self.assertLess(result.energy, 0)

    def test_planar_boundaries(self):
        h, k = Q(3, 2), Q(1, 2)
        corner = (Q(1, 2),) * 2
        for make, boundary, turns in ((kagome, Q(7, 8), (0, 0)), (warren, 1, corner)):
            self.check_grid(make(h, boundary - Q(1, 1000)), k)
            self.assertEqual(bloch(make(h, boundary), turns).certify(k).verdict, MARGINAL)
            cell = make(h, boundary + Q(1, 1000))
            self.assertEqual(bloch(cell, turns).certify(k).verdict, UNSTABLE)

    def test_cubic_isotropic(self):
        cell = cubic((1, 1, 1), Q(7, 16))
        for phase in product((0, Q(1, 2)), repeat=3):
            self.assertEqual(bloch(cell, phase).certify(1).verdict, STABLE)
        quarter = bloch(cell, (Q(1, 4),) * 3).at(1)
        self.assertEqual(quad_eval(quarter, (1, -1, 0, 0, 0, 0)), -Q(1, 8))

    def test_cubic_anisotropic(self):
        gap = Q(1, 10000)
        cell = cubic(tuple(Q(x, 12) + gap for x in (65, 65, 25)), Q(1))
        self.check_grid(cell, 1)
        v = (-1, -1, 4, 0, 0, 0)
        quarter = bloch(cell, (Q(1, 4),) * 3).at(1)
        self.assertEqual(quad_eval(quarter, v), 18 * gap)
        x = Q(640, 102401)
        block = bloch(cell, ((-x, Q(102399, 102401)),) * 3).at(1)
        energy = quad_eval(block, v)
        self.assertEqual(energy, 18 * gap - x + Q(161, 2) * x**2 + Q(4, 3) * x**3)
        self.assertLess(energy, 0)


if __name__ == "__main__":
    unittest.main()
