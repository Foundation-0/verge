"""Exact depth-dependent stiffness gap and observed certificate growth."""

from fractions import Fraction as Q
import json
from pathlib import Path
from statistics import median
import sys
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from studies.check_torus import packed
from studies.gram_gap import example
from verge.exact import require
from verge.gram import gram
from verge.symbol import chain, symbol
from verge.weyl import Weyl, load_engine


def threshold(depth):
    """Infimum t>=0 with a replayable tree for (cos(k)-3/5)^2 + t."""
    problem = Weyl(symbol(chain(1, Q(3, 5), 0), 1))
    # The only t-dependent part of the shift is the rounding allowance
    # (number of stored terms + realified order)*2^-38 times t.
    slope = Q(5, 1 << 38)

    def need(c, h, left):
        matrix, delta = problem.enclosure(0, (c,), (h,))
        here = max(Q(0), (delta + problem.slack - matrix[0][0])/(1-slope))
        if left == 0 or not here:
            return here
        return min(here, max(need(c-h/2, h/2, left-1), need(c+h/2, h/2, left-1)))

    return need(Q(0), Q(1), depth)


def measure(fn, repeats=5):
    samples = []
    for _ in range(repeats):
        start = perf_counter_ns()
        result = fn()
        samples.append(perf_counter_ns()-start)
    return result, median(samples)


def cover(blocks):
    problem = Weyl(blocks)
    tree = problem.search(depth=20)
    if tree is None:
        return None
    require(problem.replay(tree), "invalid partition")
    return tree


def main():
    load_engine()
    gaps = {d: threshold(d) for d in (6, 10, 16, 20)}
    results = []
    for t in (Q(1, 10**e) for e in (1, 3, 6, 9, 10, 11)):
        blocks = symbol(chain(1, Q(3, 5), t), 1)
        tree, a = measure(lambda: cover(blocks))
        cert, b = measure(lambda: gram(blocks))
        require((tree is not None) == (t > gaps[20]), "unexpected depth threshold")
        require(cert is not None and cert.epsilon == t/2, "incorrect lift margin")
        results.append([t, len(tree) if tree else None, len(packed(cert))])
        print(t, "chain, Weyl and Gram ns", a, b, file=sys.stderr)
    matrix = []
    for t in (Q(1, 2), Q(1, 4), Q(1, 16), Q(1, 64), Q(1, 256), Q(1, 1024)):
        blocks = example(1+t)
        tree, ns = measure(lambda: cover(blocks), repeats=1)
        require(tree is not None, "missing two-dimensional cover")
        matrix.append([t, len(tree)])
        print(t, "matrix, Weyl ns", ns, file=sys.stderr)
    print(json.dumps(dict(gaps=gaps, chain=results, matrix=matrix), default=str, indent=2))


if __name__ == "__main__":
    main()
