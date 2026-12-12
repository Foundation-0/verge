"""Five hundred grounded chains. Exact reports on stdout, timing on stderr."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
import hashlib
import json
from math import ceil
import os
from pathlib import Path
from statistics import median
import sys
from time import perf_counter_ns

os.environ.update(CUDA_VISIBLE_DEVICES="", OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="2")
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verge.exact import require
from verge.gram import verify_gram
from verge.lakatos import quad_eval
from verge.periodic import supercell
from verge.stability import STABLE, UNSTABLE
from verge.symbol import chain, symbol
from verge.torus import interval, sos
from verge.weyl import Weyl, load_engine


def cases():
    """Twenty interior minimizers, fifteen unstable and ten stable widths each."""
    for i in range(20):
        b = Q(2*i-19, 22)
        for j in range(1, 26):
            a = Q(i+j+2, 10)
            width = Q(j if j <= 15 else j-15, 23) * min(1, 1-b)
            t = (-a if j <= 15 else a) * width**2
            yield a, b, t, chain(a, b, t)


def dense_minimum(cell, angles):
    """Reassemble incidence directly from bars at every signed grid point."""
    free = [i for i in range(2*len(cell.points)) if i not in cell.fixed]
    matrix = np.zeros((len(angles), len(free), len(free)), complex)
    points = np.array(cell.points, float)
    periods = np.array(cell.periods, float)
    for bar in cell.bars:
        direction = points[bar.j]-points[bar.i]+bar.shift @ periods
        hessian = float(bar.weight)*np.outer(direction, direction)+float(bar.stress)*np.eye(2)
        phase = np.exp(1j*angles*bar.shift[0])
        columns = [(phase*(bar.j == k//2) - int(bar.i == k//2)) for k in free]
        for i, x in enumerate(free):
            for j, y in enumerate(free):
                matrix[:, i, j] += columns[i].conj()*hessian[x % 2, y % 2]*columns[j]
    return np.min(np.linalg.eigvalsh(matrix))


def packed(proof):
    fields = [proof.degree, proof.epsilon, proof.matrix]
    if proof.blocks:
        fields.extend((proof.blocks, proof.bits))
    return json.dumps(fields, default=str, separators=(",", ":")).encode()


def distribution(values):
    return dict(median=median(values), p95=sorted(values)[ceil(len(values)*Q(95, 100))-1])


def main():
    load_engine()
    grid = np.linspace(-np.pi, np.pi, 8193)
    digest = hashlib.sha256()
    timings, sizes = defaultdict(list), defaultdict(list)
    passes, misses, periods = Counter(), Counter(), Counter()
    hidden = checked = 0
    seen = set()

    def timed(name, fn, *args, **kwargs):
        start = perf_counter_ns()
        value = fn(*args, **kwargs)
        timings[name].append(perf_counter_ns() - start)
        return value

    for a, b, t, cell in cases():
        require(cell not in seen, "duplicate chain")
        seen.add(cell)
        for bar, direction in zip(cell.bars, cell.directions, strict=True):
            length2 = sum(x*x for x in direction)
            require(length2 - 2*bar.stress/bar.weight > 0, "nonpositive squared rest length")
            require(bar.weight*length2 + bar.stress > 0, "nonpositive axial tangent")
        finite = [supercell(cell, (n,)).certify(1).verdict == STABLE for n in range(1, 5)]
        require(finite[0], "unstable primitive cell")
        minimum = dense_minimum(cell, grid)
        require(abs(minimum - float(t)) < 1e-6 and minimum*t > 0, "dense oracle disagrees")
        expected = STABLE if t > 0 else UNSTABLE
        coeffs = symbol(cell, 1)
        c = timed("C", interval, coeffs)
        python = timed("Python", interval, coeffs, engine="python")
        gram = timed("Gram", sos, coeffs)
        problem = Weyl(coeffs)
        timed("C_search_only", problem.search)
        require(c == python and c.verdict == gram.verdict == expected, "compiler mismatch")
        for screen, released in zip(("1", "2", "3", "4", "C", "Python", "Gram"),
                                    finite + [r.verdict == STABLE for r in (c, python, gram)]):
            passes[screen] += int(released)
            misses[screen] += int(released and t < 0)

        if t > 0:
            require(problem.replay(c.tree) and verify_gram(coeffs, gram.proof), "replay failure")
            checked += 1
            payload = packed(gram.proof)
            sizes["Gram"].append(len(payload))
            sizes["Weyl"].append(len(c.tree))
            digest.update(c.tree + payload)
        else:
            f = c.failure
            require(c.sample.verdict != STABLE and f and f.verdict == UNSTABLE
                    and f.period == gram.period, "failing order mismatch")
            # The cyclic trial is indexed by the snapped phase numerator.
            # Map back to physical copy order and check the raw-bar supercell.
            n = f.period
            trial = tuple(f.witness[(i*f.turns[0].numerator) % n] for i in range(n))
            pencil = supercell(cell, (n,))
            require(quad_eval(pencil.at(1), trial) == f.energy < 0
                    and pencil.certify(1).verdict == UNSTABLE, "invalid supercell trial")
            if finite[3]:
                periods[n] += 1
            hidden += int(all(finite))
            digest.update(json.dumps([f.turns, gram.turns, trial, f.energy], default=str).encode())
        digest.update(json.dumps([a, b, t, finite], default=str).encode())

    require(len(seen) == 500 and checked == 200 and hidden == 139, "cohort regression")
    require(dict(misses) == {"1": 300, "2": 258, "3": 198, "4": 170, "C": 0,
                            "Python": 0, "Gram": 0}, "screen regression")
    require(sum(periods.values()) == misses["4"], "incomplete period distribution")
    report = dict(cases=len(seen), released=passes, false_stable=misses, all_four_misses=hidden,
                  four_miss_periods=periods, replayed_per_compiler=checked,
                  certificate_bytes={k: distribution(v) for k, v in sizes.items()},
                  certificates_sha256=digest.hexdigest())
    print(json.dumps(report, indent=2, sort_keys=True))
    print(json.dumps(dict(numpy=np.__version__, ns={k: distribution(v) for k, v in timings.items()}),
                     sort_keys=True), file=sys.stderr)


if __name__ == "__main__":
    main()
