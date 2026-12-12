"""Rational bounds, hostile partitions and independent torus decisions."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from studies.gram_gap import example
from verge.exact import require
from verge.gram import verify_gram
from verge.stability import MARGINAL, STABLE, UNSTABLE, certify
from verge.symbol import chain, symbol
from verge.torus import NONPOSITIVE, UNKNOWN, interval, sos
from verge.weyl import Weyl


def coupled():
    # Both a sine coefficient and a negative component of a shift.
    a = ((Q(1, 4), Q(1, 2)), (Q(-1, 3), 0))
    return {(0, 0): ((5, 1), (1, 4)), (1, -2): a, (-1, 2): tuple(zip(*a))}


def bounds():
    blocks = coupled()
    problem = Weyl(blocks)
    center, half = (Q(1, 2), Q(-1, 4)), (Q(1, 8), Q(1, 16))
    for chart in (0, 1):
        matrix, delta = problem.enclosure(chart, center, half)
        require(isinstance(delta, Q) and delta > 0, "exact rational bound")
        # Verify both sides of the spectral inclusion over a rational stencil.
        for i, j in product(range(-3, 4), repeat=2):
            point = tuple(c + h*u/3 for c, h, u in zip(center, half, (i, j)))
            sample, zero = problem.enclosure(chart, point, (0, 0))
            require(zero == 0, "point radius")
            for sign in (-1, 1):
                residual = [[sign*(x-y) + (delta if a == b else 0)
                             for b, (x, y) in enumerate(zip(left, right))]
                            for a, (left, right) in enumerate(zip(matrix, sample))]
                require(certify(residual).inertia[2] == 0, "exact Weyl enclosure")

        # Independent dense evaluation in radians, including the cut at +/-pi.
        grid = np.linspace(-1, 1, 101)
        u, v = np.meshgrid(grid, grid)
        x = np.pi/2 + 2*np.arctan(float(center[0])+u*float(half[0]))
        y = chart*np.pi + 2*np.arctan(float(center[1])+v*float(half[1]))
        values = sum(np.exp(1j*(i*x+j*y))[..., None, None]*np.array(block, float)
                     for (i, j), block in blocks.items())
        exact = np.array(matrix, float)
        difference = values - (exact[:2, :2] + 1j*exact[2:, :2])
        require(np.max(np.abs(np.linalg.eigvalsh(difference))) <= float(delta), "dense bound")


def replay_checks():
    for blocks in (symbol(chain(1, Q(3, 5), Q(1, 100)), 1), coupled(), example(Q(3, 2)),
                   {(0, 0, 0): ((4,),), (1, 0, -1): ((1,),), (-1, 0, 1): ((1,),)}):
        problem = Weyl(blocks)
        tree = problem.search()
        require(problem.replay(tree), "incomplete C proposal")
        require(problem.search(engine="python") == tree, "different rational subdivision")
        require(sos(blocks).verdict == STABLE, "independent lift")
        for mutation in (tree[:-1], tree+b"\x00", b"\x00"*problem.charts,
                         b"\x02"+tree[1:], b"\x01"*49+tree, None, b""):
            require(not problem.replay(mutation), "accepted invalid cover")
        require(problem.search(depth=0) is None, "depth budget")
        require(problem.search(budget=1) is None, "node budget")
    # A cover of a nearby problem must be checked against the actual input.
    stable = Weyl(symbol(chain(1, Q(3, 5), 1), 1))
    unstable = Weyl(symbol(chain(1, Q(3, 5), Q(-1, 50)), 1))
    require(not unstable.replay(stable.search()), "tree substitution")
    for malformed in ({}, {(0,): ((True,),)}, {(0,): ((float(1),),)},
                      {(0,): ((1,),), (1,): ((1,),)}, {(0,): ((1, 1), (0, 1))},
                      {(0,): ((1,),), (65,): ((1,),), (-65,): ((1,),)}):
        try:
            Weyl(malformed)
        except (TypeError, ValueError):
            continue
        raise RuntimeError("accepted invalid coefficients")


def integration():
    for rank in (1, 2):
        blocks = symbol(chain(1, Q(3, 5), Q(-rank, 50), rank=rank), 1)
        for engine in ("c", "python"):
            result = interval(blocks, engine=engine)
            require(result.verdict == UNSTABLE and result.sample.verdict != STABLE, "nonpositive center")
            require(result.failure.period == 6 and result.failure.energy < 0, "period-six failure")
        other = sos(blocks)
        require(other.period == 6 and other.verdict in (UNSTABLE, NONPOSITIVE), "Gram phase")
        require(interval(blocks, limit=4).failure is None, "premature period")
        require(sos(blocks, limit=4).verdict == UNKNOWN, "unproved release")

    # The minimum is zero, attained only at an irrational number of turns.
    blocks = symbol(chain(1, Q(3, 5), 0), 1)
    require(interval(blocks, depth=16).verdict == UNKNOWN and sos(blocks).verdict == UNKNOWN,
            "finite search cannot prove strict positivity")
    require(interval({(0,): ((0,),)}).verdict == MARGINAL, "zero mode")
    blocks = example(Q(5, 4))
    require(sos(blocks, degree=1).verdict == UNKNOWN, "degree obstruction")
    require(verify_gram(blocks, sos(blocks).proof), "degree two identity")


if __name__ == "__main__":
    bounds()
    replay_checks()
    integration()
    print("Weyl bounds, partition replay and continuous decisions passed.")
