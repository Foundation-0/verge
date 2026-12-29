"""Sharp degree-one obstruction with the same support at both lift degrees."""

from fractions import Fraction as Q
import json
from pathlib import Path
from statistics import median
import sys
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from studies.check_torus import packed
from verge.exact import require
from verge.gram import gram, verify_gram, verify_gram_c


def example(m: Q):
    """m I with diagonal perturbations ∓cos(x)cos(y) and coupling sin(x)sin(y)."""
    blocks = {(0, 0): ((m, 0), (0, m))}
    a = Q(1, 4)
    for i in (-1, 1):
        for j in (-1, 1):
            cross = -i*j*a
            blocks[i, j] = ((-a, cross), (cross, a))
    return blocks


def replay_ns(blocks, cert, fn):
    require(fn(blocks, cert), "replay failure")
    times = []
    for _ in range(7):
        start = perf_counter_ns()
        for _ in range(20):
            require(fn(blocks, cert), "inconsistent replay")
        times.append((perf_counter_ns() - start)//20)
    return median(times)


def main():
    # Warm up the numerical search before collecting timings.
    gram(example(Q(3, 2)), degree=1)
    records = []
    # Full matrices at 40 bits in the original compact JSON format.
    baseline = (3862, 3878, 3931, 4085, 4084, 4373)
    for gap, before in zip((Q(1, 2**i) for i in (1, 2, 4, 6, 8, 10)), baseline, strict=True):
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
            row = dict(gap=str(gap), degree=degree, certificate_bytes=None)
            if cert is not None:
                size = len(packed(cert))
                row.update(certificate_bytes=size, bits=cert.bits, taps=list(map(len, cert.blocks)))
                if degree == 2:
                    row.update(baseline_bytes=before)
                    if gap == Q(1, 4):
                        require(size <= 1290 and 3*size <= before, "insufficient shrinkage")
                py = replay_ns(blocks, cert, verify_gram)
                native = replay_ns(blocks, cert, verify_gram_c)
                print(gap, degree, "replay ns Python", py, "C", native,
                      "speedup", round(py/native, 2), file=sys.stderr)
            records.append(row)
            print(gap, degree, median(times), "ns", file=sys.stderr)
    print(json.dumps(records, sort_keys=True))


if __name__ == "__main__":
    main()
