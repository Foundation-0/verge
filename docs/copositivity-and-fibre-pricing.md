# Copositivity adapter and exact fibre pricing

Two problem adapters for the search and firewall primitives. Neither changes `verge.meta_search` or `verge.meta_firewall`. This branch depends on the regime-gated search branch, which provides both modules.

## Copositivity adapter (`verge/copositivity.py`)

For integer directions x_i and a graph G with clique number at most omega, put K_ij = <x_i,x_j>^2, K+_ij = max(<x_i,x_j>,0)^2 and M = (1 - 1/omega) K - A_G o K+. A weight vector p >= 0 with p^T M p < 0 violates the weighted spectral Turan inequality exactly. Replay recomputes the numerator and denominator from the payload, checks the graph is symmetric with no clique of size omega + 1, and requires `omega * num > (omega - 1) * den`.

Controls in `tests/test_copositivity_adapter.py`:

- omega = 3 on ten vertices is admitted by the product search, with an exact ratio above 2/3.
- omega = 4 on fourteen vertices is admitted by the support sweep, with an exact ratio above 3/4.
- Three cloned vertices give an exact orbit quotient (8192 supports, 3456 orbits). `twin_classes` checks the clone swaps are automorphisms of M before the key is used.
- Rank 2 with omega = 2 on the five-cycle: 1458 exact evaluations on six planar fans, nothing admitted, maximum ratio exactly 1/2.
- A copositive matrix that is not PSD shows why a PSD relaxation is the wrong test.
- Six tampers are rejected: a K4 payload, an added edge that creates a K4, a numerator off by one, a negative weight, a float weight and an undeclared rule.
- Gate 0 runs on a native pencil through `run_lakatos_loop`. Copositivity problems are routed to the other gates, so Gate 0 is exercised on the pencil and not on the copositivity witness.
- The live M9 run binds the omega = 3 witness to `VergeCore.ef_delta_k_pos_iff`. This audits the Lean library and the firewall, not a copositivity theorem. No Lean statement about copositivity exists here.

## Fibre pricing (`verge/fibre_pricing.py`)

For a system L of sets, a fibre is a nonempty union-closed family G of subsets with G + L inside G. The value is the maximum over weights w >= 0 of total weight 1 of the minimum over fibres G of the average weight in G. Column generation has two separate parts.

- Oracle. For weights w and target v, find the fibre minimising the sum of w(A) - v exactly. Branch and bound with an integer min-cut relaxation, symmetry-reduced.
- Retention. After a strict drop of v, `retain="tight"` keeps only tight fibres in the master pool. `retain="all"` keeps everything.

`tests/bench_fibre_pricing.py` prints both tables. All arithmetic is `int` and `Fraction`.

| System | Value | All fibres | Generated | Reduction | Oracle nodes |
|---|---:|---:|---:|---:|---:|
| 123,124 | 27/55 | 2,216 | 3 | 739x | 13 |
| 123,145 | 23/47 | 808,154 | 3 | 269,385x | 23 |

Generated counts include the starting full cube. The reduction is the oracle's: it comes from pricing, not from retention.

| System | Generated | Nodes | Master pool, all | Master pool, tight |
|---|---:|---:|---:|---:|
| 123,124 | 3 | 13 | 3 | 2 |
| 123,145 | 3 | 23 | 3 | 2 |
| 123,124,456 | 7 | 185 | 7 | 4 |
| 123,456,367 | 7 | 533 | 7 | 5 |

Retention changes neither the value, the generated fibres, the rounds nor the nodes. It only compacts the master pool. Timings vary by machine. On 123,145 pricing took milliseconds against several seconds for enumeration, and on 123,124 the two are within a small factor.

Replay uses the definition of a fibre (`is_fibre`) and never the oracle's propagation. Each dual fibre must be a fibre and tight for the optimal weights, and a target raised by 1/10000 must be refuted by an explicit fibre. Exhaustive counts above 5 base points are not attempted.

## Running the checks

```sh
python3 -I -B tests/test_copositivity_adapter.py
python3 -I -B tests/test_fibre_pricing.py
python3 -I -B tests/bench_fibre_pricing.py
```

The first needs `lake` and `leanchecker` for the live M9 step (`LEAN_NUM_THREADS=1`). Each also runs with `-I -O -B` and `-I -B -W error`.
