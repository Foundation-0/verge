"""Exact market, simplex, complementarity, and hostile certificate checks."""

from dataclasses import replace
from fractions import Fraction as Q
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verge.exact import require
from verge.extremal_prices import (
    LP, LCP, _market, _sign, solve_lcp, solve_lp, verify_lcp, verify_lp,
)


def replay(problem, cert, expected=True):
    verify = verify_lp if len(problem) == 3 else verify_lcp
    for native in (False, True):
        require(verify(*problem, cert, native=native) is expected, "certificate replay")


def market():
    require(_market(((1, 0), (0, 1)), (1, -1)) == (4, -4), "constant labels")
    require(_market(((1, 1), (1, 1)), (1, 1)) == (3, 3), "coupled labels")
    rng = Random(19)
    for bits in (2, 30, 61, 150, 1919, 1920, 1921):
        for delta in (-1, 0, 1):
            a, b = (rng.randrange(1 << (bits-1), 1 << bits) for _ in range(2))
            left = (a, -b, Q(delta, 7))
            right = (b, a, Q(1, 3))
            for native in (False, True):
                require(_sign(left, right, native) == delta, "lost tiny signed residual")


def linear():
    # Cutting patterns for two lengths, with nonnegative overproduction.
    stock = (((3, 1, 0, -1, 0), (0, 1, 2, 0, -1)), (4, 5), (1, 1, 1, 0, 0))
    tiny = Q(1, 1 << 150)
    stiff = (((1, 1), (1, 1+tiny)), (2, 2+tiny), (2, 1))
    infeasible = (stiff[0], (2, 2-tiny), stiff[2])
    redundant = (((1, 1), (2, 2), (0, 0)), (2, 4, 0), (1, 2))
    unbounded = (((1, -1),), (1,), (-1, -1))
    # Beale cycling instance, doubled to clear halves.
    cycling = (((1, -11, -5, 18, 2, 0, 0), (1, -3, -1, 2, 0, 2, 0),
                (1, 0, 0, 0, 0, 0, 1)), (0, 0, 1), (-10, 57, 9, 24, 0, 0, 0))
    for scaled in (False, True):
        for problem in (stock, stiff, infeasible, redundant, unbounded, cycling):
            result = solve_lp(*problem, scaled=scaled)
            replay(problem, result)
            require(bool(result.u) == (problem == infeasible), "wrong feasibility")
            require(bool(result.ray) == (problem == unbounded), "wrong boundedness")
    optimal = solve_lp(*stiff)
    require(optimal.x == (1, 1), "ill-conditioned solution")
    for mutation in (LP(), replace(optimal, x=(1, 1+tiny)), replace(optimal, x=(True, 1)),
                     replace(optimal, y=(0, 0)), replace(optimal, u=(0, 0)),
                     replace(optimal, x=(float(1), 1)), replace(optimal, y=()), None):
        replay(stiff, mutation, False)
    replay(infeasible, LP(u=(0, 0)), False)
    replay(unbounded, LP(x=(1, 0), ray=(1, 0)), False)
    replay((stiff[0], (2, float(2)), stiff[2]), optimal, False)
    replay((stiff[0], stiff[1], (1,)), optimal, False)


def complementary():
    tiny = Q(1, 1 << 150)
    spring = (((1+tiny, -1), (-1, 1+tiny)), (-1, -1))
    singular = (((1, -1), (-1, 1)), (1, -1))
    skew = (((0, 1), (-1, 0)), (-1, 1))
    impossible = (singular[0], (1-tiny, -1))
    for scaled in (False, True):
        for problem in (spring, singular, skew, impossible, (((0,),), (0,))):
            result = solve_lcp(*problem, scaled=scaled)
            replay(problem, result)
            require(bool(result.u) == (problem == impossible), "wrong LCP feasibility")
    optimum = solve_lcp(*spring)
    require(optimum.z == (1/tiny, 1/tiny), "lost common displacement")
    for mutation in (LCP(), replace(optimum, z=(1, 1)), replace(optimum, w=(float(0), 0)),
                     replace(optimum, w=(0, 1)), replace(optimum, u=(1, 1)),
                     replace(optimum, w=()), None):
        replay(spring, mutation, False)
    replay((((1,),), (0,)), LCP(z=(1,), w=(1,)), False)
    replay(impossible, LCP(u=(1, 0)), False)
    replay(impossible, LCP(u=(0, 0)), False)
    replay((((-1,),), (1,)), LCP(z=(0,), w=(1,)), False)
    replay((((1,),), (True,)), LCP(z=(0,), w=(1,)), False)


if __name__ == "__main__":
    market()
    linear()
    complementary()
    print("Signed market, exact LP and monotone LCP replay passed.")
