"""Prestress and tension-only benchmarks. Counts on stdout, CPU timings on stderr."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
import hashlib
import json
import os
from pathlib import Path
from statistics import median
import sys
from time import perf_counter_ns

os.environ.update(CUDA_VISIBLE_DEVICES="", OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="2")
import numpy as np
import scipy
from scipy.optimize import linprog

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verge.exact import require
from verge.extremal_prices import LP, LCP, solve_lp, solve_lcp, verify_lp, verify_lcp
from verge.periodic import Bar, Cell, supercell

EXPONENTS = (10, 30, 60, 100, 150)


def matvec(a, x):
    return tuple(sum(v*y for v, y in zip(row, x, strict=True)) for row in a)


def prestress(t):
    """A chain of three guided pins, two stiff rods and three compliant holds."""
    points = tuple((i, 0) for i in range(3)) + tuple((i-1, -1) for i in range(3))
    rods = (Bar(0, 1, (), 0), Bar(1, 2, (), 0))
    holds = tuple(Bar(i, i+3, (), 0, Q(1, 1 << t)) for i in range(3))
    fixed = (1, 3, 5, *range(6, 12))
    stiffness = supercell(Cell(points, (), rods + holds, fixed), ()).at(1)
    strokes = ((2, 13, 7), (7, 3, 4), (6, 17, 1), (3, 5, 4), (8, 12, 2), (3, 16, 8))
    for i, stroke in enumerate(strokes):
        # Three independent positive actuators and a cheaper linked stroke.
        linked = (1 + i % 2, 4 + i % 3, 2)
        a = tuple(row + (v,) for row, v in zip(stiffness, matvec(stiffness, linked)))
        c = (1 + i % 3, 2, 1, 6 + i)
        # K is positive definite, so K P x = K u iff P x = u. With P = [I p]
        # and p positive this is feasible exactly for componentwise u >= 0.
        offset = 1 << t if i >= 3 else 0
        positive = tuple(1024 * (v + offset) for v in stroke)
        reversed_pin = tuple(-1024*v if j == i % 3 else 1024*v for j, v in enumerate(stroke))
        yield (a, matvec(stiffness, positive), c), True
        yield (a, matvec(stiffness, reversed_pin), c), False


def cables(t):
    """Four cable segments between fixed stops with three supported sliding pins."""
    k = 1 << t
    # B maps slider displacements to cable extensions. Ground stiffnesses
    # (1,k,1) give the flexibility B diag(1,1/k,1) B^T in cable space.
    b = ((1, 0, 0), (-1, 1, 0), (0, -1, 1), (0, 0, -1))
    base = tuple(tuple(sum(Q(x*y, d) for x, y, d in zip(row, col, (1, k, 1)))
                       for col in b) for row in b)
    # Elastic cables, followed by inextensible ones spanning the stiff hold.
    for compliance, z, w in (
        ((1, 2, 1, 2), (2, 0, 5, 0), (0, 3, 0, 1)),
        ((2, 1, 3, 1), (0, 7, 0, 3), (2, 0, 5, 0)),
        ((0,)*4, (k, k, 0, 0), (0, 0, 1, 2)),
        ((0,)*4, (0, 0, k, k), (3, 1, 0, 0)),
    ):
        m = tuple(tuple(v + (compliance[i] if i == j else 0) for j, v in enumerate(row))
                  for i, row in enumerate(base))
        q = tuple(s-v for s, v in zip(w, matvec(m, z)))
        yield (m, q), True

    # Total inextensible length falls short. B^T 1 = 0 and sum(q) < 0.
    for i in range(1, 5):
        q = (-i, i - Q(1024*i, k), 5-i, i-5)
        yield (base, q), False


def highs(a, b, c=None):
    if c is not None:
        return linprog(c, A_eq=np.asarray(a, float), b_eq=np.asarray(b, float), method="highs")
    # For these Z-matrices, minimizing sum(z) over z,w >= 0 enforces
    # complementarity. If z_i,w_i > 0, decreasing z_i improves the objective
    # and cannot lower w_j for j != i. This reduction is specific to this family.
    return linprog(np.ones(len(b)), A_ub=-np.asarray(a, float), b_ub=np.asarray(b, float),
                   method="highs")


def replay_highs(data, result):
    """Test the returned binary values exactly, with no basis reconstruction."""
    x = tuple(Q(float(v)) for v in result.x)
    if len(data) == 3:
        y = tuple(Q(float(v)) for v in result.eqlin.marginals)
        return verify_lp(*data, LP(x=x, y=y))
    m, q = data
    w = tuple(v+r for v, r in zip(matvec(m, x), q))
    return verify_lcp(*data, LCP(z=x, w=w))


def main():
    warm, _ = next(prestress(10))
    verify_lp(*warm, solve_lp(*warm), native=True)
    highs(*warm)
    digest = hashlib.sha256()
    records, seen, upper = [], set(), Counter()
    timings = []
    for t in EXPONENTS:
        for name, cases, solve, verify in (("LP", prestress, solve_lp, verify_lp),
                                           ("LCP", cables, solve_lcp, verify_lcp)):
            times = defaultdict(list)
            counts = Counter(cases=0, feasible=0, prices=0, unscaled=0, highs_correct=0,
                             false_feasible=0, false_infeasible=0, false_unbounded=0,
                             errors=0, highs_exact=0)

            def timed(method, fn, *args, **kwargs):
                start = perf_counter_ns()
                result = fn(*args, **kwargs)
                times[method].append(perf_counter_ns() - start)
                return result

            for data, feasible in cases(t):
                require(data not in seen, "duplicate physical problem")
                seen.add(data)
                counts.update(cases=1, feasible=int(feasible))
                for scaled, method in ((True, "prices"), (False, "unscaled")):
                    cert = timed(method, solve, *data, scaled=scaled)
                    require(verify(*data, cert) and verify(*data, cert, native=True),
                            f"{name} {method} replay at exponent {t}")
                    require(bool(cert.u) != feasible and not (name == "LP" and cert.ray),
                            "exact result disagrees with the physical construction")
                    counts[method] += 1
                    if scaled:
                        digest.update(json.dumps([data, vars(cert)], default=str).encode())
                result = timed("highs", highs, *data)
                if result.status == 3:
                    # Every objective is positive on the nonnegative orthant
                    # away from the origin, so these problems cannot be unbounded.
                    counts["false_unbounded"] += 1
                elif result.status not in (0, 2):
                    counts["errors"] += 1
                elif result.success == feasible:
                    counts["highs_correct"] += 1
                else:
                    counts["false_feasible" if result.success else "false_infeasible"] += 1
                if result.success:
                    counts["highs_exact"] += int(replay_highs(data, result))

            require(counts["cases"] == (12 if name == "LP" else 8), "incomplete study")
            records.append(dict(exponent=t, family=name, **counts))
            if t > 53:
                upper.update(counts)
            timings.append(dict(exponent=t, family=name,
                                **{k: median(v)/1_000_000 for k, v in times.items()}))

    require(upper["highs_correct"] < upper["cases"], "no high-scale FP64 failure observed")
    print(json.dumps(dict(results=records, above_2_pow_53=upper,
                          certificates_sha256=digest.hexdigest()),
                     sort_keys=True, indent=2))
    print(json.dumps(dict(median_ms=timings, scipy=scipy.__version__), sort_keys=True),
          file=sys.stderr)


if __name__ == "__main__":
    main()
