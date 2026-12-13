"""Compare every exact inertia against a dense CPU eigensolve from raw bars.

Stdout holds deterministic counts. Stderr holds timings for the exact scans.
"""
from collections import Counter, defaultdict
import hashlib
from fractions import Fraction as Q
import json
from math import ceil
import os
from pathlib import Path
from statistics import median
import sys
from time import perf_counter_ns

os.environ.update(CUDA_VISIBLE_DEVICES="", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
                  OMP_NUM_THREADS="2")
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verge.lattices import study_cases
from verge.periodic import default_grid, scan

SHAPES, PHASES = default_grid(2)


def tolerance(values):
    return 64 * np.finfo(float).eps * max(1, len(values)) * max(1, max(abs(values), default=0))


def verdict(inertia):
    _, zero, negative = inertia
    if negative:
        return "UNSTABLE_BUCKLING"
    return "MARGINAL_MECHANISM" if zero else "CERTIFIED_STABLE"


def spectrum(cell, k, shape=(1, 1), phase=(0, 0), mechanisms=False):
    """Use a scalar incidence matrix and Kronecker product, retaining translations."""
    points = np.asarray(cell.points, float)
    periods = np.asarray(cell.periods, float)
    n, dim = points.shape
    copies = shape[0] * shape[1]
    m = copies * len(cell.bars)
    incidence = np.zeros((m, n * copies), complex if any(phase) else float)
    directions = np.empty((m, dim))
    stress = np.empty(m)
    weights = np.empty(m)
    rational_point = isinstance(phase[0], tuple)
    if rational_point:
        cosines, sines = np.asarray(phase, float).T
        angles = np.arctan2(sines, cosines)
    else:
        angles = 2 * np.pi * np.asarray(phase, float)
    for b, bar in enumerate(cell.bars):
        rows = slice(b * copies, (b + 1) * copies)
        directions[rows] = points[bar.j] - points[bar.i] + bar.shift @ periods
        stress[rows], weights[rows] = bar.stress, bar.weight
        factor = np.exp(1j * np.dot(angles, bar.shift)) if any(phase) else 1
        for c, (x, y) in enumerate(np.ndindex(shape)):
            target = ((x + bar.shift[0]) % shape[0]) * shape[1] + (y + bar.shift[1]) % shape[1]
            incidence[b * copies + c, n * c + bar.i] = -1
            incidence[b * copies + c, n * target + bar.j] += factor

    free = np.ones(n * dim, dtype=bool)
    free[list(cell.fixed)] = False
    free = np.tile(free, copies)
    rigidity = np.einsum("ev,ed->evd", incidence, directions).reshape(m, -1)[:, free]
    laplacian = incidence.conj().T @ (stress[:, None] * incidence)
    geo = np.kron(laplacian, np.eye(dim))[np.ix_(free, free)]
    if mechanisms:
        if not np.allclose(rigidity.T @ stress, 0, atol=1e-11):
            raise RuntimeError("Unbalanced reference cell")
        _, singular, vh = np.linalg.svd(rigidity)
        kernel = vh[np.count_nonzero(singular > tolerance(singular)):]
        tangent = kernel @ geo @ kernel.T
    else:
        tangent = geo + float(k) * (rigidity.conj().T @ (weights[:, None] * rigidity))
    eigenvalues = np.linalg.eigvalsh(tangent)
    if not np.isfinite(eigenvalues).all():
        raise RuntimeError("Nonfinite reference eigenvalues")
    tol = tolerance(eigenvalues)
    pos, neg = (int(np.count_nonzero(sign * eigenvalues > tol)) for sign in (1, -1))
    translations = 0 if any(phase) else dim - len({i % dim for i in cell.fixed})
    # A nonreal sector in the exact scan has two real coordinates per complex one.
    multiplicity = 2 if rational_point or any(q.denominator > 2 for q in phase) else 1
    zero = len(eigenvalues) - pos - neg - translations
    if zero < 0:
        raise RuntimeError("Unresolved translation modes")
    return tuple(multiplicity * x for x in (pos, zero, neg))


def main():
    counts = defaultdict(Counter)
    timings = []
    seen = set()
    digest = hashlib.sha256()
    for family, sample, cell, k in study_cases():
        if cell in seen:
            raise RuntimeError("Duplicate study case")
        seen.add(cell)
        start = perf_counter_ns()
        result = scan(cell, k)
        timings.append(perf_counter_ns() - start)

        checks = [(s, result.supercells[s], spectrum(cell, k, shape=s)) for s in SHAPES]
        checks.extend((q, result.sectors[q], spectrum(cell, k, phase=q)) for q in PHASES)
        expected = verdict(np.sum([ref for _, _, ref in checks], axis=0))
        released = result.verdict == "CERTIFIED_STABLE"
        false_release = released and expected != "CERTIFIED_STABLE"
        if not false_release and result.verdict != expected:
            raise RuntimeError(f"{family} {sample} scan: {result.verdict} vs {expected}")
        checks.append(("mechanisms", result.mechanisms, spectrum(cell, k, mechanisms=True)))
        for sector, cert, reference in checks:
            if cert.inertia != reference or cert.verdict != verdict(reference):
                raise RuntimeError(f"{family} {sample} {sector}: {cert.inertia} {cert.verdict}"
                                   f" vs {reference} {verdict(reference)}")

        # Bind the deterministic report to each sector and exact witness.
        record = [family, sample, k, [(s, c.inertia, c.witness, c.energy) for s, c, _ in checks]]
        digest.update(json.dumps(record, default=str).encode())
        mechanism = result.mechanisms.inertia
        nonempty = sum(mechanism) > 0
        passed = result.supercells[1, 1].verdict == "CERTIFIED_STABLE" and mechanism[1:] == (0, 0)
        hidden = passed and any(result.supercells[s].inertia[2] for s in ((2, 1), (2, 2)))
        root_pass = all(cert.verdict == "CERTIFIED_STABLE" for cert in result.supercells.values())
        root_pass &= all(c.verdict == "CERTIFIED_STABLE" for q, c in result.sectors.items()
                         if not isinstance(q[0], tuple))
        counts[family].update(cases=1, root_of_unity_pass=int(root_pass),
                              inertia_checks=len(checks), nonempty_mechanisms=int(nonempty),
                              baseline_pass=int(passed), baseline_false_stable=int(hidden),
                              hidden_with_mechanisms=int(hidden and nonempty),
                              unstable=int(result.verdict == "UNSTABLE_BUCKLING"),
                              released=int(released), compiler_false_stable=int(false_release))

    if len(counts) != 5 or any(c["cases"] != 100 for c in counts.values()):
        raise RuntimeError("Incomplete study")
    total = Counter()
    for family_counts in counts.values():
        total.update(family_counts)
    summary = dict(families=counts, total=total, certificates_sha256=digest.hexdigest())
    print(json.dumps(summary, indent=2, sort_keys=True))
    p95 = sorted(timings)[ceil(Q(95, 100) * len(timings)) - 1]
    print(json.dumps(dict(median_ns=median(timings), p95_ns=p95,
                          numpy=np.__version__)), file=sys.stderr)
    expected_counts = dict(cases=500, inertia_checks=9000, nonempty_mechanisms=500, baseline_pass=468,
                           baseline_false_stable=131, root_of_unity_pass=331,
                           released=311, compiler_false_stable=0)
    if any(total[k] != v for k, v in expected_counts.items()):
        raise RuntimeError("Unexpected study results")


if __name__ == "__main__":
    main()
