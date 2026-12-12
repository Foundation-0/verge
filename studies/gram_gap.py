"""Sharp degree-one obstruction with the same support at both lift degrees."""

from fractions import Fraction as Q
import json
from pathlib import Path
from statistics import median
import sys
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verge.gram import gram


def example(m: Q):
    """m I with diagonal perturbations ∓cos(x)cos(y) and coupling sin(x)sin(y)."""
    blocks = {(0, 0): ((m, 0), (0, m))}
    a = Q(1, 4)
    for i in (-1, 1):
        for j in (-1, 1):
            cross = -i*j*a
            blocks[i, j] = ((-a, cross), (cross, a))
    return blocks


def main():
    # Warm up the numerical search before collecting timings.
    gram(example(Q(3, 2)), degree=1)
    records = []
    for gap in (Q(1, 2), Q(1, 4), Q(1, 16), Q(1, 64), Q(1, 256), Q(1, 1024)):
        blocks = example(1 + gap)
        for degree in (1, 2):
            times = []
            for _ in range(5):
                start = perf_counter_ns()
                cert = gram(blocks, degree, epsilon=gap/10)
                times.append(perf_counter_ns() - start)
            # See docs/GRAM.md for the matching necessity and sufficiency proof.
            possible = (1 + gap - gap/10)**2 > (2 if degree == 1 else 1)
            if (cert is not None) != possible:
                raise RuntimeError(f"unexpected lift for degree {degree}, gap {gap}")
            size = None
            if cert is not None:
                fields = [degree, cert.epsilon, cert.matrix]
                size = len(json.dumps(fields, default=str, separators=(",", ":")).encode())
            records.append(dict(gap=str(gap), degree=degree, certificate_bytes=size))
            print(gap, degree, median(times), "ns", file=sys.stderr)
    print(json.dumps(records, sort_keys=True))


if __name__ == "__main__":
    main()
