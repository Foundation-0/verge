"""Exact recovery of primitive waves and real cyclic buckling witnesses."""

from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verge.exact import require
from verge.lakatos import quad_eval
from verge.periodic import Bar, Cell, quotient, supercell
from verge.periods import first_failure
from verge.stability import MARGINAL, STABLE, UNSTABLE
from verge.symbol import chain, symbol


def check_trial(cell, expected, limit):
    result = first_failure(symbol(cell, 1), limit)
    require(result is not None and result.verdict == UNSTABLE, "missing buckling mode")
    require(result.period == limit and result.turns == expected, "wrong primitive phase")
    # Rebuild the real quotient from bars, independently of Fourier assembly.
    direction = tuple(int(limit * q) for q in result.turns)
    matrix = quotient(cell, (limit,), (direction,)).at(1)
    require(quad_eval(matrix, result.witness) == result.energy < 0, "cyclic energy")


def test_frequencies():
    for b, t, phase in (
        (Q(-4, 5), Q(-1, 100), Q(2, 5)),
        (Q(3, 5), Q(-1, 50), Q(1, 6)),
        (Q(-2, 9), Q(-1, 10000), Q(2, 7)),
        (Q(-707, 1000), Q(-1, 100000), Q(3, 8)),
        (Q(-866, 1000), Q(-1, 100000), Q(5, 12)),
        # The negative interval is much narrower than a binary64 ulp.
        (Q(30901699437494742410229341718281905, 10**35), Q(-1, 10**66), Q(1, 5)),
    ):
        cell = chain(1, b, t)
        for n in range(1, phase.denominator):
            require(supercell(cell, (n,)).certify(1).verdict == STABLE, "smaller failure")
        check_trial(cell, (phase,), phase.denominator)

    # Couple two sliders asymmetrically across cells. The second harmonic of
    # the cyclic quotient fails, so the witness must be permuted by blocks.
    bars = chain(1, Q(-4, 5), Q(-1, 100)).bars
    cell = Cell(((0, 0), (0, 1), (0, 2), (0, 3)), ((1, 0),),
                bars + (Bar(2, 3, (0,), 0), Bar(0, 2, (1,), 0, Q(1, 10000))),
                (0, 2, 3, 4, 6, 7))
    check_trial(cell, (Q(2, 5),), 5)


def test_directions():
    check_trial(chain(1, Q(3, 5), Q(-1, 25), rank=2), (Q(1, 6),) * 2, 6)
    # The first failing phase has order six but neither coordinate does.
    # (cos x + 1/2)^2 + (cos y + 1)^2 - 1/100
    blocks = {(0, 0): ((Q(56, 25),),)}
    for s in (-1, 1):
        blocks[s, 0] = ((Q(1, 2),),)
        blocks[0, s] = ((1,),)
        blocks[2*s, 0] = blocks[0, 2*s] = ((Q(1, 4),),)
    require(first_failure(blocks, 5) is None, "premature failure")
    require(first_failure(blocks, 6).turns == (Q(1, 3), Q(1, 2)), "composite order")

    # The first direction at period two is marginal. A different one buckles.
    blocks = {(0, 0, 0): ((1,),)}
    for s in (-1, 1):
        blocks[s, 0, 0] = ((1,),)
        blocks[0, 0, s] = ((Q(3, 2),),)
    result = first_failure(blocks, 2)
    require(result.verdict == UNSTABLE and result.turns == (Q(1, 2), 0, Q(1, 2)),
            "prefer negative to marginal at the same order")


def test_limits():
    for b, n in ((Q(-1, 2), 3), (Q(1, 2), 6)):
        result = first_failure(symbol(chain(1, b, 0), 1), n)
        require(result.verdict == MARGINAL and result.turns == (Q(1, n),)
                and result.energy is None and result.witness is None, "singular sector")
    require(first_failure({(0,): ((-1,),)}).energy == -1, "primitive failure")
    require(first_failure(symbol(chain(1, Q(3, 5), 0), 1), 12) is None, "irrational zero")
    unit = {(0,): ((1,),)}
    for blocks, limit in ((unit, True), (unit, 0), (unit, 257), ({}, 4),
                          ({**unit, (1,): ((2,),)}, 1), ({(0,): ((True,),)}, 2),
                          ({(0,): ((1, 2),)}, 1), ({(0,): ((1, 0), (1, 1))}, 2)):
        try:
            first_failure(blocks, limit)
        except (TypeError, ValueError):
            continue
        raise RuntimeError("invalid period search accepted")


if __name__ == "__main__":
    test_frequencies()
    test_directions()
    test_limits()
