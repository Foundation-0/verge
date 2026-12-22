# Search with exact replay

A failed representative can rule out a whole class of candidates only if every member has the same verdict. Grouping by an unreliable key can still help choose where to start. On 80 scrambled problems the search tried one candidate per key, then checked the remaining candidates without repeats. It solved all 80. The ant colony control solved 48.

## Running the checks

```sh
python3 -B -m verge --suite-d --out /tmp/verge.json
LEAN_NUM_THREADS=1 python3 -B -m verge --live-m9
python3 -I -B tests/test_meta_search_independent.py
python3 -I -B tests/bench_meta_obstructions.py
python3 -I -B benchmarks/confirm.py
python3 -I -B tests/test_copositivity_adapter.py
python3 -I -B tests/test_fibre_pricing.py
```

The last two run the copositivity adapter and the fibre-pricing oracle, see `docs/copositivity-and-fibre-pricing.md`. The command line runs the native pencils and definition search. The separate benchmark exercises all search domains. Its lettered problems differ from the command line suites.

## Choosing a search

1. For a monotone pencil, try the largest available Rayleigh quotient. If needed, combine refuting directions by row reduction to tighten the threshold. Replay checks every entry of the sum of squares and a direction that rules out a smaller threshold.

2. For a finite layer, shuffle candidates and take the first member of each certified class. An expensive key disables grouping. An uncertified key with at most half as many classes as the budget gets the two-stage orbit quotient described above.

3. With more uncertified classes, a refutation reduces the sampling weight of that key. Electrical routing is optional. It requires an unquotiented layer, one key per port, multiplicity at most the ratio of high to low weights and an explicit indication that the hub favours failures.

4. Partial-restart Bees maintains three sites and gives the best site more trials. It changes coordinates implicated in a defect, tries unused single changes near a solution and shrinks the search radius only after a failure to improve. A restart preserves verified blocks locally. Sharing them across sites requires a proof of independence.

5. Every proposed solution goes through `verify_terminal`. The checker derives the rules from the proof steps and replays the claim without access to the search history. A failed attempt earns no positive credit.

The problem adapter supplies the checker, the symmetry argument and any proof of separability. These are trusted inputs. A bad search hint can waste the budget. The Lean results prove properties of the abstract rules under their stated hypotheses. They do not verify the Python interpreter or every adapter.

The live check builds `VergeCore`, runs `leanchecker --fresh` and audits the named structural theorems together. It checks exact names, binder counts, unused hypotheses and axiom sets. The polynomial and matrix certificates still rely on rational replay in Python.

## Paired comparison

Each row uses the same 20 instances for every method, with seeds 20271222 through 20271241. Counts are complete problems solved. The first five rows sum evaluations across each seed's instances before taking the median. Each instance gets as many evaluations as it has candidates across all layers.

| Problem | Solved | Control solved | Median score | Control score |
|---|---:|---:|---:|---:|
| Polynomial recipes, sizes 4, 6 and 8 | 60/60 | 60 | 44.5 | 52.5 |
| Pencils | 20/20 | 20 | 4 | 129.5 |
| Column relations | 20/20 | 20 | 36.5 | 51.5 |
| Scrambled keys | 80/80 | 48 | 458.5 | 647.5 |
| Successful hub | 60/60 | 60 | 19 | 23 |
| Gram rounding | 13/20 | 12 | 2892.5 | 2395.5 |
| Decoy column relations | 20/20 | 4 | 382 | 4500 |
| Schur colouring | 18/20 | 16 | 1053 | 923.5 |
| Scrambled colouring | 0/20 | 0 | 5473 | 5333 |
| One 24-bit block | 20/20 | 20 | 274 | 225 |
| Sixteen 8-bit blocks | 20/20 | 11 | 527.5 | 4830 |

The finite control uses ant colony search. The product control combines Bees and ant colony search. For the six product rows the script also compares canonical Bees and greedy local search. Greedy tied on colouring with 18 solutions. Canonical Bees solved 6 rounding and 8 decoy problems.

Product searches get 4,000 evaluations, or 6,000 for the block tests. A hit scores its evaluation count. A miss adds a penalty to the budget B using the best defect d and the upper median r of 200 uniform probes. The penalty is `max(1, B * min(d, r) // r)`. Smaller scores are better. The scrambled colouring control cannot issue certificates.

The script reruns the new policy and reads frozen control scores and hit counts from `benchmarks/controls.json`. It counts all 1,048,576 paired sign assignments per comparison and applies Holm correction across 23 two-sided tests. At 5%, no comparison showed a significant regression. None of the three scrambled colouring comparisons was significant.

For scrambled keys the raw p-value was 41/262144 and the adjusted value was 287/131072.

An earlier run on seeds 20261222 through 20261241 missed three targets. Decoy relations solved 6/20, colouring solved 17/20 and the median with analytical tightening disabled was 87.5.

The revised search accepts the first strict improvement on a quotient and checks whether all possible short column relations split into independent components. The latter check takes cubic time in the number of columns for fixed dimension.

On the fresh seeds, grouping equal Rayleigh quotients without sorting them gave a median of 72.5 with the analytical route disabled. With it enabled, all 80 individual layers took one evaluation each. These counts exclude key construction, structural checks and terminal replay. They measure sample efficiency. Elapsed time can increase even when the evaluation count falls.

## Small exact targets

The obstruction script rounds two small Gram blocks with separate slack constraints over 127 five-point patterns for odd girth at least seven. It checks frequencies in cyclic union-closed families and searches for equality in the square energy bound on complete bipartite graphs using the two nonzero roots of the characteristic polynomial.

The tensor test fixes the input factors of Strassen's seven products and searches for the output coefficients over the field of two elements. It also checks four products for matrix-vector multiplication. Both tests contract every entry. These are bounded subproblems. They establish neither a new rank bound nor a general graph theorem.
