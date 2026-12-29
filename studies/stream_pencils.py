"""Deterministic discrete-event search with real exact-Q oracle calls (#38)."""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import chain
from math import ceil, log2
from pathlib import Path
import sys
from time import perf_counter_ns, process_time_ns

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verge.exact import require
from verge.lakatos import exact_psd_or_refute_all
from verge.stability import Pencil
from verge.stream_bounds import Bracket, Problem, Verifier, encode, event, replay

PERIOD = {"refuter": 2, "prover": 3}
HORIZON = 24
HANDOFF = {"stream": 1, "batch": 6, "terminal": HORIZON}
INITIAL = Bracket(0, 8)
EPS = Q(1, 100)


def controls():
    # Only the problem matrices from Suite A. Calling build_suite_a would
    # already run the answer-bearing benchmarks.
    yield "Q_Schur", Pencil([[1, 0, 0], [0, 0, 0], [0, 0, 0]],
                            [[0, -1, -1], [-1, 2, -2], [-1, -2, 3]])
    yield "phi", Pencil([[1, 0], [0, 1]], [[0, -1], [-1, -1]])
    yield "Q_WCS", Pencil([[w if i == j else 0 for j in range(4)]
                           for i, w in enumerate((2, 3, 5, 7))], [[-1] * 4] * 4)
    modes = [(Q(-1, 3), [1, 1, 1, 1]), (Q(-1, 5), [1, -1, 1, -1]),
             (Q(-7, 12), [1, 1, -1, -1])]
    yield "Q_MM", Pencil([[int(i == j) for j in range(4)] for i in range(4)],
                         [[sum(w * v[i] * v[j] for w, v in modes) for j in range(4)]
                          for i in range(4)])


def holdouts():
    """Mix a shifted two-coordinate block with up to two slack coordinates."""
    for i in range(6):
        indices = range(2 + i % 3)
        shift = Q(7 * i + 3, 6)
        b = [[int(j == k) for k in indices] for j in indices]
        a = [row[:] for row in b]
        a[1][1] = i % 2
        b[0][0], b[1][1] = 0, i + 1
        b[0][1] = b[1][0] = -1
        c = [[b[j][k] - shift * a[j][k] for k in indices] for j in indices]
        # Congruence by an invertible unit lower triangular matrix.
        p = [[int(j == k) + (-1)**(j + i) * int(k < j) for k in indices] for j in indices]

        def mix(matrix):
            return [[sum(p[r][j] * matrix[r][s] * p[s][k] for r in indices for s in indices)
                     for k in indices] for j in indices]

        yield f"held_{i}", Pencil(mix(a), mix(c))


def choose(role: str, b: Bracket, policy: str) -> Q:
    if policy == "dyadic":
        return b.lo + b.width / (4 if role == "refuter" else 2)
    # Largest unit dyadic step <= width/4. The low-side worker can test
    # a simple Rayleigh endpoint for equality.
    step = Q(1, 1 << (ceil(4 / b.width) - 1).bit_length())
    if role == "refuter":
        return ceil(b.lo / step) * step
    return ((b.lo + b.hi) // (2 * step)) * step


def probe(pencil: Pencil, alpha: Q) -> tuple[str, dict]:
    status, payload = exact_psd_or_refute_all(pencil.at(alpha))
    if status == "REFUTED":
        return "lower", {"vector": list(map(str, payload[0]))}
    return "upper", {"sos": [[str(d), list(map(str, v))] for d, v in payload]}


class View:
    """The only search inputs besides the problem and the fixed policy."""

    def __init__(self, initial: Bracket):
        self.bounds = initial
        self.sources = {}

    def learn(self, kind: str, cut: Q, source: str):
        new = self.bounds.tighten(kind, cut)
        if new != self.bounds:
            self.sources[kind] = source
            self.bounds = new


def search(pencil: Pencil, handoff: str, policy: str, log) -> dict:
    """Run to the same tick horizon. Only local exact closure retires a lane."""
    start, cpu = perf_counter_ns(), process_time_ns()
    problem = Problem(pencil, INITIAL, EPS)
    verifier = Verifier(problem)
    setup_ns = perf_counter_ns() - start
    if policy not in ("ray", "dyadic"):
        raise ValueError("unknown policy")
    interval = HANDOFF[handoff]
    views = {lane: View(INITIAL) for lane in PERIOD}
    published = View(INITIAL)
    pending, releases = {}, defaultdict(list)
    sequences, sizes = Counter(), Counter()
    queries = []
    first = {}
    checks = verify_ns = non_tightening = 0

    def emit(role, kind, parents, **data):
        sequences[role] += 1
        record = event(verifier.pin, role, sequences[role], tick, parents, kind, **data)
        line = encode(record) + "\n"
        log.write(line)
        sizes[kind] += len(line.encode())
        return record["id"], record

    def progress(prefix, bounds):
        if bounds != INITIAL:
            first.setdefault(prefix + "_improvement", tick)
        if bounds.width <= EPS:
            first.setdefault(prefix + "_target", tick)

    for tick in range(HORIZON + 1):
        # Complete all in-flight probes before dispatching either lane.
        for role, period in PERIOD.items():
            if tick % period or role not in pending:
                continue
            alpha, parent = pending.pop(role)
            kind, data = probe(pencil, alpha)
            evidence, packet = emit(role, kind, [parent], alpha=str(alpha), **data)
            previous = verifier.bounds
            before = perf_counter_ns()
            cut = verifier.accept(packet)
            verify_ns += perf_counter_ns() - before
            require(cut is not None, "expected fresh evidence")
            checks += 1
            non_tightening += int(previous == verifier.bounds)
            release = ((tick + interval - 1) // interval) * interval
            receipt, _ = emit("verifier", "receipt", [evidence], result="accepted",
                              bound=str(cut), checks=checks, release=release)
            # Dyadic control schedules from failed probes alone. Its audit
            # still gets exactly the same full Rayleigh/SOS verification.
            value = alpha if policy == "dyadic" else cut
            views[role].learn(kind, value, receipt)
            releases[release].append((role, kind, value, cut, receipt))
            progress("verified", verifier.bounds)

        for owner, kind, value, cut, receipt in releases.pop(tick, []):
            published.learn(kind, cut, receipt)
            for lane, view in views.items():
                if owner != lane:
                    view.learn(kind, value, receipt)
            progress("shared", published.bounds)

        for role, period in PERIOD.items():
            view = views[role]
            if tick % period or tick + period > HORIZON or not view.bounds.width:
                continue
            alpha = choose(role, view.bounds, policy)
            queries.append(alpha)
            candidate, _ = emit(role, "candidate", list(view.sources.values()),
                                alpha=str(alpha), queries=len(queries))
            waiting, _ = emit(role, "waiting", [candidate], until=tick + period)
            pending[role] = (alpha, waiting)

    b = verifier.bounds
    require(not pending and not releases and b == published.bounds, "incomplete delivery")
    result = dict(lo=str(b.lo), hi=str(b.hi), status=b.status(EPS),
                  queries=len(queries), checks=checks, non_tightening=non_tightening,
                  repeated=len(queries) - len(set(queries)))
    emit("verifier", "terminated", list(published.sources.values()), **result)
    log.flush()
    # Reporting only. Never use a logarithm to certify a bound or score zero width.
    rate = None
    if b.width:
        ratio = INITIAL.width / b.width
        bits = log2(ratio.numerator) - log2(ratio.denominator)
        rate = format(bits / checks, ".6f")
    return dict(result, first_ticks=first, bits_per_query=rate,
                budget=sum(HORIZON // t for t in PERIOD.values()),
                context_bytes=len(encode(problem.context()).encode()),
                evidence_bytes=sizes["lower"] + sizes["upper"], log_bytes=sum(sizes.values()),
                tokens=0, setup_ns=setup_ns, verify_ns=verify_ns,
                cpu_ns=process_time_ns() - cpu, wall_ns=perf_counter_ns() - start)


def lane(record, cut, bounds):
    data = record["data"]
    detail = data.get("alpha", "")
    if record["kind"] == "waiting":
        detail = f"until {data.get('until')}"
    elif record["kind"] == "receipt":
        detail = f"share {data.get('release')}"
    if cut is not None:
        detail += f" -> {cut}"
    print(f'{record["tick"]:2} {record["role"]:8} {record["kind"]:10} '
          f'{detail:16} [{bounds.lo}, {bounds.hi}]')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path, help="new log directory, or a JSONL file for replay")
    parser.add_argument("--replay", metavar="CASE", help="recheck evidence against a named pencil")
    args = parser.parse_args()
    cases = chain(controls(), holdouts())
    if args.replay:
        pencil = dict(cases).get(args.replay)
        if pencil is None:
            parser.error("unknown case")
        with args.path.open(encoding="utf-8") as log:
            b = replay(Problem(pencil, INITIAL, EPS), log, observe=lane)
        print(b.status(EPS), b.lo, b.hi)
        return

    args.path.mkdir()
    for name, pencil in cases:
        problem = Problem(pencil, INITIAL, EPS)
        (args.path / f"{name}.json").write_text(encode(problem.context()) + "\n")
        for policy in ("ray", "dyadic"):
            for handoff in HANDOFF:
                path = args.path / f"{name}-{policy}-{handoff}.jsonl"
                with path.open("x", encoding="utf-8", buffering=1) as log:
                    report = search(pencil, handoff, policy, log)
                with path.open(encoding="utf-8") as log:
                    b = replay(problem, log)
                require((str(b.lo), str(b.hi)) == (report["lo"], report["hi"]), "replay")
                print(encode(dict(case=name, policy=policy, handoff=handoff, **report)))


if __name__ == "__main__":
    main()
