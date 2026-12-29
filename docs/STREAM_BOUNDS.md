# Streaming certified pencil bounds

[Issue #38](https://github.com/Foundation-0/verge/issues/38) asks whether sharing
verified progress changes subsequent work. In the six generated cases, immediate
Rayleigh handoff reached a verified width of 1/100 earlier than terminal handoff
three times and tied three times. Repeated probes fell from 18 to 5, while
evidence grew from 47,439 to 52,736 bytes. These are local simulation results.

## Reproduce

Run from the repository root with Python 3.12 and a fresh output directory.
The [study](../studies/stream_pencils.py) uses only the standard library and Verge.

```sh
python3 -I -B -W error tests/test_stream_bounds.py
python3 -I -B studies/stream_pencils.py run38 > report38.jsonl
python3 -I -B studies/stream_pencils.py --replay Q_Schur run38/Q_Schur-ray-stream.jsonl
python3 -I -B studies/stream_pencils.py --replay phi run38/phi-ray-terminal.jsonl
```

To reproduce the table below from the report, run

```sh
python3 -I -B - <<'PY'
import json
from itertools import groupby
with open("report38.jsonl") as report:
    rows = [r for r in map(json.loads, report) if r["case"].startswith("held_")]
key = lambda r: (r["policy"], r["handoff"])
for pair, group in groupby(sorted(rows, key=key), key):
    cases = list(group)
    print(*pair, [r["first_ticks"]["verified_target"] for r in cases],
          *(sum(r[k] for r in cases) for k in
            ("repeated", "non_tightening", "evidence_bytes", "log_bytes")))
PY
```

The directory contains ten contexts and sixty append-only JSONL traces. The
replay view shows logical tick, sender, event, probe or release detail, and
the verifier's running bracket. The named case pins the matrices, coordinate
order, initial bracket, tolerance and format version independently of the log.
Changing the order of deliveries tests replay only.

## Evidence boundary

The [verifier](../verge/stream_bounds.py) checks symmetry and exact input types
through `Pencil`. A separate inertia calculation checks that A is PSD,
M(0) fails and M(8) is PSD. Workers never see these setup witnesses or target
values. For M(α) = αA + C each update requires one of two checks.

- A lower witness v must satisfy vᵀAv > 0 and vᵀM(α)v < 0 at its original
  probe. The new lower bound is max(L, −vᵀCv/vᵀAv), even after later probes.
- An upper packet must reconstruct M(α) exactly with positive weighted squares
  via `verify_sos_exact`. The new upper bound is min(U, α).

A crossed bracket fails. Only equality certifies an exact minimum. Positive
width at most 1/100 certifies tolerance. Candidates, receipts and claimed
termination never certify anything. Event identity covers the full canonical
record including parent IDs. Exact redelivery has no effect. Stale scope,
different contents under a reused sender sequence and bad evidence fail.
This checks the supplied mathematical evidence. Hashes cannot authenticate
senders, prove completeness or establish scheduling history.

The [tests](../tests/test_stream_bounds.py) separately reconstruct the
quadratic evaluations and SOS residuals with fractions. Schur's hand packets
close at 9/2. For the golden-ratio control, (2,3) at 8/5 improves a newer
119/74 cut to 21/13. With the 13/8 upper packet, the width is 1/104. No
damaged control packet was accepted.

## Matched search

Each run starts at [0,8]. A refuter and a prover issue real exact LDLᵀ
queries with simulated latencies of two and three ticks respectively. Either
can return a negative vector or an SOS. Both completions at a tick precede
new requests. Each lane sees its own checked results immediately. Within
each policy only the peer release schedule changes, from immediate to every
six ticks to a final flush at tick 24. The same 20 calls are available.
A lane retires on local exact closure. Otherwise it runs the full budget,
including repeated and already in-flight work.

The Rayleigh policy uses the first negative vector and a dyadic grid with
the largest step 1/2ᵏ no greater than a quarter of the visible width (k ≥ 0).
The refuter rounds L up and the prover rounds the midpoint down. The dyadic
control schedules from the failed probe itself, at the quarter and midpoint
of its own bracket. Both policies submit all evidence to the same verifier.
On φ the first three Rayleigh probes are 0, 4 and 1. At tick 3 the streaming
prover asks for 5/2 and the terminal prover asks for 2.

The [policy on the controls](https://github.com/Foundation-0/verge/commit/3e3f234c837625ac884181305053eeb5099a6aed)
preceded disclosure of six generated cases. Before invertible congruence,
case i has block [[t, −1], [−1, i+1+(i mod 2)t]] with t = α − (7i+3)/6 and
optional diagonal entries t+1. For t ≥ 0 the determinant increases strictly.
Its sign gives an independent endpoint check. The odd cases have irrational
thresholds. The set is small and structured, with no statistical claim.

## Results

Each row covers cases 0 through 5 in order, 120 calls and 120 checks.
All 36 holdout runs achieved positive-width tolerance. The tick column uses
the first target in the union of verified evidence, before any peer delay.
Every first verified improvement came at tick 2. First shared improvements
occurred at ticks 2, 6 and 24 by construction.

| Policy | Handoff | Verified target ticks | Repeated probes | No change to bounds | Evidence bytes | Full log bytes |
|---|---|---|---:|---:|---:|---:|
| Rayleigh | Stream | 8, 14, 16, 12, 14, 10 | 5 | 34 | 52,736 | 188,951 |
| Rayleigh | Batch | 10, 14, 16, 12, 16, 10 | 5 | 39 | 49,916 | 180,572 |
| Rayleigh | Terminal | 10, 14, 16, 12, 18, 14 | 18 | 44 | 47,439 | 176,257 |
| Dyadic | Stream | 10, 18, 15, 24, 12, 15 | 0 | 29 | 43,788 | 170,338 |
| Dyadic | Batch | 18, 20, 18, 18, 18, 18 | 8 | 38 | 44,497 | 171,659 |
| Dyadic | Terminal | 12, 22, 22, 24, 20, 18 | 5 | 42 | 44,316 | 170,878 |

Each row additionally needs 1,083 bytes of canonical problem context, counted
once per case. Evidence bytes count lower and upper JSONL lines inside the
full log. Repeats count subsequent calls to an identical α. No change counts
accepted packets leaving both endpoints unchanged in completion order.

One Python 3.12.14 run used 32.76 ms wall / 32.74 ms CPU for Rayleigh streaming
and 30.83 / 30.81 ms for terminal. The report measures setup, verification,
and total search including log writes, excluding the subsequent offline replay.
Host times vary. The interval refinement rate uses log₂(initial width / final
width) per query, reported only for positive final widths. Case 0 produced a
very narrow interval and large rational witnesses. The reporting code takes
logs of the integer numerator and denominator separately to avoid overflow.

Across all 60 runs the verifier checked 648 lower witnesses and 510 SOS
packets. Three Schur runs closed exactly and 57 runs reached tolerance.
The event logs reproduced byte for byte under normal Python, `-O` and
`-W error`. These are local checks with zero model tokens. Network transport,
ABIOS encoding, real-agent costs and external acceptance remain untested.
