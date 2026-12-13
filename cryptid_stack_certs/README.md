# Exact certificates for stack reductions

Three machines make the same first 4,096 moves. Each starts with a run of
4,096 ones and removes one per sweep. After 4,096 sweeps the run is empty
and the control is still live. On move 4,097 one machine halts, one restores
the run, and one enters a loop with a run of length one. The loop adds two
to every odd run. An even run would halt.

A simulator which calls every surviving prefix immortal gets the first
machine wrong. Extending the horizon just moves the example. The same
construction works at 65,536. For a start of length `h`, the first machine
halts **if and only if** the elapsed time is `h + 1`. The second returns to
the same control and length after `h + 1` moves. At `h = 4096` it takes
8,194 moves to restore the orientation of the stacks as well.

Precision can change the answer even with only two moves to inspect.

| First move | Exact continuation | Approximate continuation |
| --- | --- | --- |
| `2 × 2^52 + 1` | `2^53 + 1` is odd, so adding two preserves the guard forever | Binary64 rounds the midpoint to `2^53`. The even branch halts. |
| `4 × 2^62 + 1` | `2^64 + 1` is 2 modulo 3, so adding three preserves the guard forever | Unsigned 64-bit wrap gives 1. The residue-1 branch halts. |

Wrap modulo a power of two preserves parity, hence the choice of three for
the second example. Only the rounding experiment uses floating point.

## Reproduce the checks

From the checkout root run `bash cryptid_stack_certs/check.sh` on Linux with
Python 3.10 or later, GCC or Clang with signed `__int128` and checked
arithmetic builtins, and Lean 4.36.0 with `leanchecker`. Builds and traces
go into a temporary directory. The script compares the generated cases
across three isolated Python modes, then compares the complete verdict JSON
with both C11 builds, one optimised and one with ASan and UBSan.

The checkers accept all 138 valid cases and reject all 203 invalid ones. For
each of 24 parameter choices we change the target residue, drop a branch,
truncate a rule offset, omit the zero case, claim a false halt at zero, lose
a rank decrease at reset, flip a trace bit or flatten a rank slope. All 192
distinct corruptions are rejected. The other 11 negatives cover truncated
and rounded traces, invalid tables, bounds and proof structure. Five further
malformed input streams must fail before a verdict is printed.

The optimised build times the largest accepted proof of each kind for at
least 30 million checks, including table validation and excluding text
parsing. Each timed symbolic proof has 545 obligations across 17 rays and 32
residues. The trace takes 65,537 moves, alternating `2n − 1` and halving
with a final zero transition. A local GCC 16.2 run measured 53.4 million
closed obligations, 37.4 million ranked obligations and 99.2 million trace
transitions per second. The script checks a floor of 20 million per second
in each category. Rates depend on the machine and load.

## From stacks to shifts

[stacks.py](stacks.py) keeps two head-first run-length stacks. The finite
control records which side to read. A sweep consumes the ones above a
marker, writes above the opposite marker and reverses direction. Neither
tail below a marker can affect a future sweep. Dropping orientation and
tails therefore preserves the control and active length at each boundary.

Control 0 halts. Every other control has a separate zero edge and a table of
width `D`. For positive `n`, the row indexed by `n % D` leaves a final block
of length `r` between 1 and `D`, including a full block for residue zero.
Write `a` ones per earlier block and `c` for the last block. Then

```text
n = D t + r
output = a t + c = (a n + b) / D       where b = D c − a r
```

The verifier checks exact divisibility and non-negativity at the least
positive representative of every row. Each further block adds `a ≥ 0` to the
quotient. A small expanded interpreter checks the block rewrites against the
bulk sweep, including the protected tails.

## Compiling a proof

[certificates.py](certificates.py) takes proposed rays and optional ranks.
It partitions them by guard and finds a target for each image. If a template
fails, the outcome is unknown. Here the two positive branches are
`(n + 2) / 2` and `(3n + 1) / 2`. On `n = 3k + 2`, they yield `3t + 2` for `k = 2t` and
`9t + 8` for `k = 2t + 1`. Both pass the second control's residue test. Run
this from the checkout root.

```python
from cryptid_stack_certs.stacks import Rule, State
from cryptid_stack_certs.certificates import Ray, compile_cover, verify

stop = Rule(0, 0, 0)
table = (State((0, 0), (Rule(2, 1, 2), Rule(2, 3, 1))),
         State((0, 0), (stop, stop, Rule(1, 3, 0))))
start = (1, 5)
proof = compile_cover(table, start, (Ray(1, 2, 3), Ray(2, 2, 3)))
print(verify(table, start, proof))  # True
```

A ray is `(state, B + M k)` for all natural `k`. Check a singleton (`M = 0`)
once. Otherwise separate `k = 0` when `B = 0`, then use all `D` slices
`k = k₀ + j + D t`, with `k₀ = 1` if zero was separated and 0 otherwise. For each
slice the row stays fixed and the output stride is `a M`. Checking the
intercept and stride establishes containment for every `t ≥ 0`. A closed
cover must include the start and exclude halts.

For termination, pass `ranked=True`. Each ray carries two affine natural
ranks in `k`. An edge either halts or identifies a target ray with strictly
smaller lexicographic rank. Overlapping rays are allowed because the witness
tracks the ray index and its parameter. After substitution the first source
intercept and slope must each be at least the corresponding target value. If
the intercepts tie, the second intercept must strictly decrease. If the
first slopes also tie, the second source slope must be at least the target
slope. This permits a reset from `(1, 0)` to `(0, 7)` in the halving example
in [benchmarks.py](benchmarks.py). For a finite witness, `replay` returns
the whole path through the first halt and fails on an exhausted budget.

## Interchange and proof boundary

`python3 -I -B cryptid_stack_certs/benchmarks.py cases.txt` writes the
corpus read on standard input by [verify.c](verify.c). The first integer
counts cases. Each case has a word count followed by that many decimal
integers from `words(table, start, proof)`. Fields follow this order.

| Section | Words |
| --- | --- |
| Header | `mode number_of_states start_state start_length` |
| Each control from 1 upwards | `zero_destination zero_length D`, then `destination a b` for residues 0 through `D−1` |
| Mode 3, trace | Point count, then `state length` pairs including the start and halt |
| Modes 1 and 2, closed and ranked | Ray count, then `state B M first first_step second second_step` per ray. Closed ranks are zero. |
| Each obligation in ray order, point first, then increasing `j` | `target_index image_base image_stride`. Indices start at 0. Only ranked halts use −1. |

The table and start specify the claim. Fix these independently when checking
a supplied proof. Python uses unbounded integers and exact fractions. C
accepts up to 100,000 cases, 262,144 words per case, 32 controls, width 32
and 512 rays. An unrepresentable input word or invalid framing fails the
stream. A signed 128-bit intermediate outside range rejects the case, even
when the final quotient would fit. This bound applies to the coefficients
checked in C. The symbolic parameter still ranges over all natural numbers.

[StackCert.lean](StackCert.lean) uses only `Init`. It proves the sweep
identity, slice coverage, invariant preservation and lexicographic descent.
A macro path expands to a finite path. Transferring immortality back to
elementary steps also requires determinism, terminal halts and a positive
block from each live boundary. The concrete proofs cover the countdown,
cycle, delayed escape and both residue flips. Binary64 is modelled by
nearest-even rounding in the relevant binade. The script checks all 33
source theorems for empty axiom sets and runs
`leanchecker --fresh StackCert`. The parser and executable implementations are tested separately.

The stack reductions in [Cryptids](https://arxiv.org/abs/2610.22603)
motivated these self-contained examples. The results apply to the finite
benchmark families here. They leave BB6 and Antihydra open.
