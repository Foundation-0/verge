"""Fail-closed public APIs for the two independent all-period tests."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from math import lcm

from verge.gram import Gram, first_negative_turn, gram
from verge.periods import Failure, first_failure
from verge.stability import Certificate, STABLE, UNSTABLE
from verge.weyl import Weyl

UNKNOWN = "INCONCLUSIVE"
NONPOSITIVE = "NONPOSITIVE"


@dataclass(frozen=True)
class IntervalResult:
    verdict: str
    tree: bytes | None = None
    units: tuple[tuple[Q, Q], ...] | None = None
    sample: Certificate | None = None
    failure: Failure | None = None


@dataclass(frozen=True)
class GramResult:
    verdict: str
    proof: Gram | None = None
    turns: tuple[Q, ...] | None = None

    @property
    def period(self):
        return lcm(*(t.denominator for t in self.turns)) if self.turns else None


def interval(coeffs, *, engine="c", depth=40, budget=65536, limit=None) -> IntervalResult:
    """Require a complete replay or a checked point. Also search finite orders.

    Failure of the bounded finite search cannot invalidate a strictly negative
    sample at rational unit multipliers. Such a sample may be incommensurate.
    """
    problem = Weyl(coeffs)
    proposal = problem.search(engine=engine, depth=depth, budget=budget)
    if isinstance(proposal, bytes):
        if engine == "python" or problem.replay(proposal):
            return IntervalResult(STABLE, tree=proposal)
        proposal = None
    sample = None
    if proposal is not None:
        sample = problem.sample(proposal)
        if sample.verdict == STABLE:
            sample = proposal = None

    if limit is None:
        limit = min(512 // problem.n, 32 if problem.d == 1 else 8)
    failure = first_failure(coeffs, limit)
    if sample and sample.verdict == UNSTABLE:
        verdict = UNSTABLE
    elif failure:
        verdict = failure.verdict
    elif sample:
        verdict = sample.verdict
    else:
        verdict = UNKNOWN
    return IntervalResult(verdict, units=proposal, sample=sample, failure=failure)


def sos(coeffs, degree=2, *, epsilon=None, limit=None) -> GramResult:
    """Prove positivity or locate the first nonpositive finite phase in range."""
    proof = gram(coeffs, degree, epsilon=epsilon)
    if proof is not None:
        return GramResult(STABLE, proof)
    if (0,) in coeffs and len(coeffs[0,]) == 1:
        bound = 32 if limit is None else limit
        point = first_negative_turn(coeffs, bound, include_zero=True)
        if point is not None:
            negative = first_negative_turn(coeffs, point.denominator)
            if negative is not None:
                return GramResult(UNSTABLE, turns=(negative,))
            return GramResult(NONPOSITIVE, turns=(point,))
    else:
        from verge.gram import first_bad_phase
        turns = first_bad_phase(coeffs, 8 if limit is None else limit)
        if turns is not None:
            return GramResult(NONPOSITIVE, turns=turns)
    return GramResult(UNKNOWN)
