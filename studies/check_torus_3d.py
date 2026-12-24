"""Supported trusses on the continuous three-torus, with independent bar checks."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
import json
from math import isqrt, lcm
from pathlib import Path
from statistics import median
import sys
from time import perf_counter, perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verge.exact import require
from verge.gram import _native_gram, first_negative_turn, gram, verify_gram, verify_gram_c
from verge.periodic import Bar, Cell, bloch, quotient, supercell
from verge.stability import UNSTABLE, certify
from verge.symbol import symbol

ZERO = (0, 0, 0)
AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
PINS = tuple(tuple(Q(s*x, 4) for x in e) for e in AXES for s in (-1, 1))
BODY = tuple((1, i, j) for i, j in product((-1, 1), repeat=2))
FACES = tuple(r for r in product((-1, 0, 1), repeat=3) if r > ZERO and r.count(0) == 1)


def supported(anchor, links, tension=Q(0)):
    """Opposed pins, then one representative per ± link with axial tangent k."""
    bars = [Bar(0, j+1, ZERO, tension/2, 8*(anchor[j//2] - tension)) for j in range(6)]
    for r, k, s in links:
        bars.append(Bar(0, 0, r, s, (k-s)/sum(x*x for x in r)))
    return Cell((ZERO, *PINS), AXES, tuple(bars), tuple(range(3, 21)))


def optifab(a, t):
    """Check the original Hookean model and match its tangent with squared-length bars."""
    links = [(r, Q(1, 8), -t/2) for r in FACES if min(r) == 0]
    links.append(((1, 1, 1), Q(1, 8), Q(0)))
    original = supported(a, links, t)
    for bar, d in zip(original.bars, original.directions, strict=True):
        k = bar.stress + bar.weight*sum(x*x for x in d)
        require(k > 0 and 1-bar.stress/k > 0, "invalid Hookean member")
    # Each pin pair contributes a_i along axis i and t on the two transverse axes.
    cell = supported(tuple(x + 2*t for x in a), links)
    require(symbol(original, 1) == symbol(cell, 1), "anchor tangent mismatch")
    return cell


def cases():
    """Four families of 30 distinct supported cells."""
    for i in range(10):
        yield "optifab", optifab((1,)*3, Q(16+i, 128))
        yield "optifab", optifab((1,)*3, Q(140+i, 320))
        a = tuple(Q(x, 12) + Q(i+1, 100000) for x in (65, 65, 25))
        yield "optifab", optifab(a, Q(1))
    for i in range(15):
        links = [(r, Q(64+i, 128), -Q(1, 4)) for r in BODY]
        yield "bcc", supported((5+Q(i, 16),)*3, links)
        yield "bcc", supported((1+Q(i, 32),)*3, links)
        links = [(r, Q(64+i, 128), -Q(1, 4)) for r in FACES]
        yield "octet", supported((8+Q(i, 16),)*3, links)
        yield "octet", supported((1+Q(i+1, 64),)*3, links)

        b = (Q(7, 25), Q(3, 5), Q(20, 29))[i//5]
        links = [(AXES[2], Q(1, 2), Q(1, 8))]
        for e in AXES[:2]:
            links.extend(((e, 3*b+Q(1, 8), b), (tuple(2*x for x in e), Q(1, 4), -Q(1, 4))))
        yield "cubic", supported((5+Q(i, 16),)*3, links)
        yield "cubic", supported((2*(1-b)**2 - Q(4+i%5, 1000),)*3, links)


def screens(cell):
    """Assemble all 64 real blocks straight from bars at fourth roots of unity."""
    members = []
    lower = Q(0)
    for bar, d in zip(cell.bars, cell.directions, strict=True):
        length2 = sum(x*x for x in d)
        require(length2 - 2*bar.stress/bar.weight > 0, "nonpositive squared rest length")
        require(bar.weight*length2 + bar.stress > 0, "nonpositive axial tangent")
        # One endpoint of a pin is fixed. A self-link has squared stretch factor in [0,4].
        lower += 4*min(0, bar.stress)
        h = tuple(bar.weight*x*y + (i == j)*bar.stress
                  for i, x in enumerate(d) for j, y in enumerate(d))
        members.append((bar.shift, h))
    pins = [sum(h[i] for r, h in members if r == ZERO) for i in range(9)]
    require(not any(pins[i] for i in range(9) if i % 4), "expected diagonal pin block")
    lower += min(pins[::4])
    scale = lcm(*(x.denominator for _, h in members for x in h))
    links = [(r, [int(x*scale) for x in h]) for r, h in members if r != ZERO]
    base = [int(x*scale) for x in pins]
    inertia = {n: [0, 0, 0] for n in (1, 2, 4)}
    for point in product(range(4), repeat=3):
        row = base.copy()
        for r, h in links:
            weight = (0, 2, 4, 2)[sum(x*y for x, y in zip(point, r)) % 4]
            if weight:
                for j, x in enumerate(h):
                    row[j] += weight*x
        signs = certify((row[:3], row[3:6], row[6:])).inertia
        for n, counts in inertia.items():
            if all((n*i) % 4 == 0 for i in point):
                for j, count in enumerate(signs):
                    counts[j] += count
    return {n: tuple(row) for n, row in inertia.items()}, lower


def check_trap(cell, inertia):
    require(inertia == {1: (3, 0, 0), 2: (24, 0, 0), 4: (188, 0, 4)}, "trap inertia")
    require(supercell(cell, (2,)*3).certify(1).inertia == inertia[2], "doubled cell")
    quarter = bloch(cell, (Q(1, 4),)*3).at(1)
    v = (1, -1, 0, 0, 0, 0)
    require(tuple(row[0]-row[1] for row in quarter) == tuple(-Q(x, 16) for x in v),
            "wrong quarter-turn eigenpair")


def check_hidden(cell, coeffs):
    """Replay incommensurate probes and, when present, a higher-period cyclic trial."""
    # Probe the body diagonal on rational unit circles close to the quarter turn.
    for p in range(3, 10):
        x = 1 + Q(1, 2**p)
        unit = ((1-x*x)/(1+x*x), 2*x/(1+x*x))
        require((2*unit[0]).denominator > 1, "expected irrational turn")
        if bloch(cell, (unit,)*3).certify(1).verdict == UNSTABLE:
            return None
    # Restrict the third polarization to (k,k,0), and find the quadratic's vertex.
    line = defaultdict(Q)
    for r, h in coeffs.items():
        line[r[0]+r[1]] += h[2][2]
    b = -line[1]/(4*line[2])
    sine = Q(isqrt(b.denominator**2 - b.numerator**2), b.denominator)
    require((2*b).denominator > 1 and b*b + sine*sine == 1, "expected irrational turn")
    require(bloch(cell, ((b, sine), (b, sine), (1, 0))).certify(1).verdict == UNSTABLE,
            "missing irrational-turn witness")
    turn = first_negative_turn({(j,): ((h,),) for j, h in line.items()}, limit=12)
    require(turn is not None and turn.denominator > 4, "missing higher-period witness")
    n = turn.denominator
    require(quotient(cell, (n,), ((1, 1, 0),)).certify(1).verdict == UNSTABLE,
            "cyclic quotient replay failed")
    return n


def replay_times(proofs):
    """Compare warm full-cohort calls, including packing and any exact fallback."""
    times = defaultdict(list)
    for _ in range(5):
        for name, verify in (("python", verify_gram), ("c", verify_gram_c)):
            start = perf_counter_ns()
            for coeffs, cert in proofs:
                require(verify(coeffs, cert), "timed replay failed")
            times[name].append(perf_counter_ns() - start)
    elapsed = {k: median(v)/1e6 for k, v in times.items()}
    ratio = elapsed["python"]/elapsed["c"]
    print(json.dumps(dict(replay_ms=elapsed, speedup=ratio), sort_keys=True), file=sys.stderr)


def main():
    start = perf_counter()
    counts = defaultdict(Counter)
    periods = Counter()
    proofs = []
    seen = set()
    trap = optifab((1,)*3, Q(7, 16))
    for family, cell in cases():
        require(cell not in seen, "duplicate truss")
        seen.add(cell)
        row = counts[family]
        coeffs = symbol(cell, 1)
        degree = 2 if family == "cubic" else 1
        cert = gram(coeffs, degree, epsilon=Q(1, 64))
        if cert is not None:
            require(verify_gram(coeffs, cert) and verify_gram_c(coeffs, cert), "Gram replay")
            proofs.append((coeffs, cert))
            expected = {"optifab": [8], "bcc": [2]*4, "octet": [4]*2, "cubic": [7]}
            require(sorted(map(len, cert.blocks)) == expected[family], "unexpected tap counts")
        if family == "bcc" and not row["cases"]:
            for prune, sizes in ((False, [6, 6, 6, 9]), (True, [9])):
                proof = gram(coeffs, 2, epsilon=Q(1, 64), prune=prune)
                require(verify_gram(coeffs, proof) and verify_gram_c(coeffs, proof)
                        and sorted(map(len, proof.blocks)) == sizes, "body-diagonal cosets")

        inertia, lower = screens(cell)
        if cell == trap:
            check_trap(cell, inertia)
        stable = lower > 0
        if not stable and not inertia[4][2]:
            period = check_hidden(cell, coeffs)
            if period:
                periods[period] += 1
        row["cases"] += 1
        row["stable"] += int(cert is not None)
        row["false_stable"] += int(not stable and cert is not None)
        require((cert is not None) == stable, f"Gram coverage {family} {row['cases']}")
        for n, signs in inertia.items():
            passed = signs == (3*n**3, 0, 0)
            require(passed or (not stable and signs[2]), "unexplained screen failure")
            row[f"miss_{n}"] += int(passed and not stable)
    require(trap in seen and len(seen) == 120, "cohort")
    require(sum(r["stable"] for r in counts.values()) == 55, "continuous release count")
    require([sum(r[f"miss_{n}"] for r in counts.values()) for n in (1, 2, 4)] == [65, 65, 25],
            "finite screen regression")
    require(periods == {5: 5, 7: 5, 8: 5}, "higher-period regression")
    native = sum(_native_gram(coeffs, cert) == 1 for coeffs, cert in proofs)
    replay_times(proofs)
    print(json.dumps(dict(families=counts, cubic_periods=periods,
                          native=native, fallback=len(proofs)-native), sort_keys=True))
    print(f"3D trusses {perf_counter()-start:.3f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
