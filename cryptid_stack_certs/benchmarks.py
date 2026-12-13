"""Emit matched controls and corruptions. Only the rounding experiment uses floats."""

import json
from pathlib import Path
import sys

# Isolated Python omits the script directory. Only add the directory of this file.
sys.path.insert(0, str(Path(__file__).resolve().parent))

from certificates import Edge, Ray, Trace, compile_cover, replay, step, verify, words
from stacks import Branch, HALVE_RESET, Rule, State, Sweep, encode, lower, macro, project, self_check

HALT = (0, 0)
ODD_SWEEP = Sweep(HALT, (Branch(0, 0, 0), Branch(2, 2, 3)))


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def countdown(zero):
    return Sweep(zero, (Branch(1, 1, 0),)), ODD_SWEEP


def horizons():
    # Three tables share a prefix of configurations, including the zero counter.
    for h in (4096, 65536):
        tables = tuple(countdown(z) for z in (HALT, (1, h), (2, 1)))
        stop, cycle, escape = map(lower, tables)
        start = (1, h)
        paths = [start] * 3
        for _ in range(h):
            paths = [step(p, c) for p, c in zip((stop, cycle, escape), paths)]
            require(paths[0] == paths[1] == paths[2] and paths[0][0], "prefix mismatch")
        require(paths[0] == (1, 0), "early boundary")
        for p, endpoint in ((stop, HALT), (cycle, start), (escape, (2, 1))):
            require(step(p, paths[0]) == endpoint, "wrong boundary")
        rank = compile_cover(stop, start, (Ray(1, 0, second_step=1),), ranked=True)
        yield "countdown", stop, start, rank, True
        yield "cycle", cycle, start, compile_cover(cycle, start, (Ray(1, 0),)), True
        rays = (Ray(1, 0), Ray(2, 1, 2))
        yield "escape", escape, start, compile_cover(escape, start, rays), True
        if h == 4096:
            # The projected cycle has odd length, so the full stacks
            # recover their original orientation on the second lap.
            full = encode(*start)
            for lap in range(2):
                for _ in range(h + 1):
                    full = macro(tables[1], full)
                require(full == encode(*start, from_right=(lap == 0)), "stack cycle")
            trace = replay(stop, start, h + 1)
            yield "delayed halt", stop, start, trace, True
            yield "truncated", stop, start, Trace(trace.points[:-1]), False


def precision():
    # The rounded machine is simulated only through the first wrong guard.
    require(sys.float_info.radix == 2 and sys.float_info.mant_dig == 53, "need binary64")
    probes = (
        ("binary64", 2, 2**52, int(float(2**52) * 2 + 1), 2, 1),
        ("uint64", 4, 2**62, (4 * 2**62 + 1) & (2**64 - 1), 3, 2),
    )
    for label, scale, seed, lost, d, r in probes:
        gate = tuple(Rule(2, d, d * d) if j == r else Rule(0, 0, 0) for j in range(d))
        program = (State((2, 1), (Rule(2, scale, 1),)), State(HALT, gate))
        start = (1, seed)
        exact = step(program, start)
        wrong = (2, lost)
        require(lost == (2**53 if d == 2 else 1), "unexpected rounded counter")
        require(exact[1] % d == r and lost % d != r, "no residue flip")
        require(step(program, wrong) == HALT and step(program, exact)[0] == 2, "bad gate")
        proof = compile_cover(program, start, (Ray(1, seed, 0), Ray(2, r, d)))
        yield label, program, start, proof, True
        yield "rounded suffix", program, wrong, replay(program, wrong, 1), True
        yield "spurious halt", program, start, Trace((start, wrong, HALT)), False


def collatz(m, r, high=0):
    # On n = m*k+r (m odd, r even), parity splits k. The second state
    # returns only on residue r. Each other residue is a genuine exit.
    shift = State(HALT, (Rule(2, 1, r + 2*m*high), Rule(2, 3, m-r)))
    guard = State(HALT, tuple(Rule(1, m, 0) if j == r else Rule(0, 0, 0)
                              for j in range(m)))
    return shift, guard


def matched():
    for i in range(24):
        m = 3 + 2 * (i % 15)
        r = 2 if i < 15 else m - 1
        start = (1, r + m * (i + 1))
        rows = (Ray(1, r, m), Ray(2, r, m))
        p = collatz(m, r)
        proof = compile_cover(p, start, rows)
        yield "modular", p, start, proof, True
        wrong = (rows[0], rows[1]._replace(base=r + 1))
        yield "residue", p, start, proof._replace(rays=wrong), False
        edges = proof.edges
        yield "missing branch", p, start, proof._replace(edges=edges[:1] + edges[2:]), False

        # Truncating the even rule's offset to 64 bits gives the original
        # table. Its old certificate now lies about the image intercept.
        large = collatz(m, r, 2**64)
        yield "wide rule", large, start, compile_cover(large, start, rows), True
        yield "wrapped rule", large, start, proof, False

        sweeps = (HALVE_RESET[0]._replace(zero=(2, 7+i)), HALVE_RESET[1])
        p = lower(sweeps)
        rows = (Ray(1, 0, first=1, second_step=1), Ray(2, 0, second_step=1))
        proof = compile_cover(p, start, rows, ranked=True)
        yield "phase rank", p, start, proof, True
        yield "missing zero", p, start, proof._replace(edges=proof.edges[1:]), False
        bad = (Edge(-1, 0, 0),) + proof.edges[1:]
        yield "false zero halt", p, start, proof._replace(edges=bad), False
        wrong = (rows[0]._replace(first=0), rows[1])
        yield "reset tie", p, start, proof._replace(rays=wrong), False
        trace = replay(p, start, 64)
        yield "stack trace", p, start, trace, True
        c = encode(*start)
        for expected in trace.points[1:]:
            c = macro(sweeps, c)
            require(project(c) == expected, "stack trace disagrees with shift trace")
        q, n = trace.points[1]
        bad = (start, (q, n ^ 1)) + trace.points[2:]
        yield "trace bit", p, start, Trace(bad), False

        # Flattening the source slope still passes the first i+1 points.
        p = (State((2, 0), (Rule(2, 1, 0),)), p[1])
        rows = (Ray(1, 0, second=i+1, second_step=1), rows[1])
        proof = compile_cover(p, start, rows, ranked=True)
        yield "slope", p, start, proof, True
        wrong = (rows[0]._replace(second_step=0), rows[1])
        yield "eventual increase", p, start, proof._replace(rays=wrong), False


def boundaries():
    # A tie of first components at k=0 requires a strict second component
    # there. For k>0 the second component may grow without bound.
    p = (State((2, 0), (Rule(2, 1, 0),)), lower(HALVE_RESET)[1])
    rows = (Ray(1, 1, first_step=1, second=2), Ray(2, 0, second_step=1))
    start = (1, 10)
    proof = compile_cover(p, start, rows, ranked=True)
    yield "initial tie", p, start, proof, True
    wrong = (rows[0]._replace(second=1), rows[1])
    yield "initial equality", p, start, proof._replace(rays=wrong), False
    yield "extra edge", p, start, proof._replace(edges=proof.edges * 2), False
    yield "start outside", p, (1, 0), proof, False
    yield "early halt", p, HALT, Trace((HALT, HALT)), False
    yield "empty run", p, HALT, Trace((HALT,)), True
    for b in (1, -2**127):
        bad = (State(HALT, (Rule(0, 0, b), Rule(0, 0, 0))),)
        yield "invalid unused rule", bad, (1, 0), Trace(((1, 0), HALT)), False
    limit = 2**127 - 1
    for a, b in ((1, 0), (1, 1), (2, 0)):
        p = (State(HALT, (Rule(0, a, b),)),)
        start = (1, limit)
        ok = (a, b) == (1, 0)
        end = (0, limit) if ok else HALT
        yield "checked arithmetic", p, start, Trace((start, end)), ok


def workloads():
    # Strip the last 1..32 symbols. The 17 disjoint rays and 32 guards
    # are coprime, so every ray visits every positive branch.
    start = (1, 65536)
    for ranked in (False, True):
        sweep = Sweep(HALT if ranked else start, (Branch(1, 32, 0),) * 32)
        p = lower((sweep,))
        rows = tuple(Ray(1, r, 17, second=r, second_step=17) if ranked else Ray(1, r, 17)
                     for r in range(17))
        yield "strip", p, start, compile_cover(p, start, rows, ranked=ranked), True

    # n -> 2n-1 -> floor((2n-1)/2) = n-1. Count complete pairs in
    # the first component. The second component orders the odd half-step.
    p = lower((Sweep(HALT, (Branch(2, 2, 1),)),
               Sweep(HALT, (Branch(1, 1, 1), Branch(1, 1, 0)))))
    start = (1, 32768)
    rows = (Ray(1, 0, first_step=1), Ray(2, 1, 2, first_step=1, second=1))
    yield "paired rank", p, start, compile_cover(p, start, rows, ranked=True), True
    trace = replay(p, start, 65537)
    require(len(trace.points) == 65538, "unexpected replay length")
    yield "paired replay", p, start, trace, True


def main():
    self_check()
    # The Python checker also works outside the bounded interchange format.
    p = lower(HALVE_RESET)
    start = (1, 2**521 + 1)
    require(verify(p, start, replay(p, start, 600)), "large counter failed")
    bits, records = [], []
    corruptions = set()
    for family in (horizons, precision, matched, boundaries, workloads):
        for label, p, start, proof, expected in family():
            ok = verify(p, start, proof)
            require(ok == expected, f"unexpected verdict for {label} at {start}")
            bits.append("1" if ok else "0")
            row = words(p, start, proof)
            records.append(row)
            if family is matched and not expected:
                corruptions.add(tuple(row))
    require(len(corruptions) == 192, "missing or repeated matched corruption")
    if len(sys.argv) == 2:
        with Path(sys.argv[1]).open("w", encoding="ascii") as out:
            print(len(records), file=out)
            for row in records:
                print(len(row), *row, file=out)
    elif len(sys.argv) != 1:
        raise SystemExit("usage: benchmarks.py [corpus-file]")
    print(json.dumps(dict(accepted=bits.count("1"), rejected=bits.count("0"),
                          verdicts="".join(bits)), separators=(",", ":")))


if __name__ == "__main__":
    main()
