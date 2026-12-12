# Verge-Phys v2

A CPU-only compiler for rational constant-field relativistic motion and a
guarded subset of the v1 mechanical models. The compiler fits observations,
checks exact polynomial identities, and writes a standalone C11 controller
and a separate integer replay program. Python uses only the standard
library. No Lean or Lake job is part of this workflow.

## Results

* **Coefficient integrity.** All 19 identities replayed with zero polynomial
  residual in Python and GCC `__int128`. The alternate coefficients
  3/2, 7/2 and 7/4 clear to 6, 14 and 7 at scale 4. The v1 integer
  interpretation gave 1, 3 and 1. Both emitted formats are parsed back
  into rational polynomials. The [Lean source](evidence/GeneratedCert.lean)
  was never built or kernel-checked.
* **Root selection.** The two legacy Newton corrections reproduced a
  4.106240948313 state error with zero energy drift. The new top and
  orbit controllers each rejected all five requested steps from the
  witness. No endpoint was committed. For accepted steps at 2⁻¹⁸ and
  2⁻²¹ respectively, certified local flow errors were below 3.54×10⁻¹³.
  Separate 256- and 512-step runs showed second-order convergence.
* **Discovery.** All 32 traces at σ = 10⁻² abstained, with zero false
  snaps. All 32 recovered at σ = 0 and 10⁻⁶. The first three requested
  inertia gaps recovered. At 1/24 the condition bound exceeded 48 and
  the gate abstained. At σ = 10⁻⁴, extending from 1,601 to 32,001 samples
  when needed detected damping down to 10⁻⁷ and sextic perturbations
  down to 10⁻⁵ on the tested grid. Smaller probes at 10⁻⁸ and 10⁻⁶
  respectively passed undetected. A statistical acceptance has finite
  resolution.

### Relativistic motion over 100,000 steps

Maximum absolute deviations over the entire trajectory. The charge column
uses the worst component of K = u − Fx. The cyclic column covers canonical
momenta p₀, p₁ and p₃ in the specified gauge. Timings are medians of five
CPU-clock measurements including monitoring.

| Proper step | Method | Mass shell | Charge | Cyclic | ns/step |
| --- | --- | ---: | ---: | ---: | ---: |
| 2 | Cayley with integer replay | 0 | 0 | 0 | 1335.89 |
| 2 | RK4 | 0.25 | 1.42e−14 | 6.77e−16 | 208.31 |
| 1/8 | Cayley, extended precision | 2.62e−16 | 9.80e−14 | 6.51e−17 | 306.33 |
| 1/8 | RK4 | 1.32e−3 | 1.81e−13 | 2.65e−17 | 252.81 |

Minimum u⁰ was 1.5 throughout. Both field Casimirs were constant, as
expected for an imposed field. The particle-dependent Q(Fu) had zero drift
on the exact run and 3.90e−17 on the smaller Cayley step. At h = 2 the
velocity has an exact four-step cycle on a dyadic grid. A rational
induction checks the full spatial and time displacement. This special
step makes bit-exact replay possible. It has significant phase error.
The second trajectory exercises coefficients with a factor of 257 in
their denominator and measures roundoff.

## Run

Use Linux with procfs, Python 3.11+, GCC with ASan and UBSan, and binary
extended `long double` with 64 significand bits as on the tested x86-64
host. Use ordinary rounding, gradual underflow and no fast-math. Supply
fresh output directories.

```sh
export CUDA_VISIBLE_DEVICES=""
sha256sum -c SHA256SUMS
python3 -I -B reproduce.py build/reproduction
```

The runner serializes builds and runs. It compares all bytes of
`suite.py` stdout under `-I -B`, `-I -O -B` and `-I -B -W error`.
Each includes discovery, polynomial checks, the compiler, C tests,
benchmarks and all 48 single-site mutations. Every mutant must pass
syntax or compilation and fail a behavioral check. The C programs use
`gcc -std=c11 -O3 -Wall -Wextra -Werror`. A separate ASan+UBSan run must
agree with the ordinary C results. Timing and RSS go into a separate file.
The process-tree RSS sampler checks every 10 ms and stops at 250 MiB.
It reads `/proc/<pid>/task/*/children` when exposed by the kernel, falls back
to a `/proc/*/status` `PPid` scan when `task/*/children` is absent, and fails
closed rather than reporting a zero peak if live process-tree enumeration is
unavailable (pass `--allow-unverified-rss` to replay algebraic and C checks
with `process_tree_rss_verified: false` and `linux_sampled_tree_peak_KiB: null`).
The Linux child high-water mark is tracked separately.

See the [full parity output](evidence/parity.json) for individual mutants,
sweeps and trajectories. [Verification](evidence/verification.json)
records interpreter flags, parity hashes, host versions, RSS and timings.
The two checked-in model headers share one [C proof replay](evidence/replay.c).
To rebuild the benchmark directly, select either evidence directory.

```sh
mkdir -p build
gcc -std=c11 -O3 -Wall -Wextra -Werror evidence/replay.c -o build/replay
build/replay
gcc -std=c11 -O3 -Wall -Wextra -Werror -Ievidence/exact benchmark.c -lm -o build/bench
build/bench --timing
```

## Compile new data

```sh
python3 -I -B compiler.py examples/pairs.csv --step 1/8 --out build/em
gcc -std=c11 -O3 -Wall -Wextra -Werror build/em/replay.c -o build/em/replay
build/em/replay
```

* **EM.** Use [the example header](examples/pairs.csv) and up to 4,096
  independent midpoint pairs with exact integer or fraction entries,
  four-velocities in units c = 1 and proper-time intervals. The generator
  is unknown. The compiler requires full rank and zero fit residual.
  `--step` specifies the deployment step independently of the observations.
  Include the generated `control.h` in a C program and link with `-lm`.
  For `vg_state` use `vg_step(&state, &state)`. For integer `vg_ticks`
  use `vg_exact_step(&ticks, &ticks, scale)`. State fields are `x[4]`
  and `u[4]`, time first. Only `VG_OK` commits an update. The exact
  path can fail when the requested grid does not contain the next state.
* **Top and orbit.** Use `--sigma 0` or a declared noise level in place
  of `--step` and a headerless CSV of three or six integer ticks per
  sample at 50 Hz. One tick is 10⁻¹⁰ physical units. Example traces are
  produced under `build/reproduction/mode0/`. The compiler specializes
  `top_step` or `orbit_step` for the nominal and alternate coefficients
  listed in [certificates.md](certificates.md). Discovery can report
  other ratios. Compilation rejects them when no matching branch proof is
  installed. The top runtime requires a right-handed principal frame.
  The fit recovers principal values from rotated data without exporting
  a sensor-to-principal rotation. The v1 joint is covered by algebraic
  balance certificates only.

The compiler stages files next to the destination. Rejected inputs leave
no published controller. See [integer proofs](certificates.md),
[branch bounds](branch.md), [discovery assumptions](discovery.md) and
[relativistic derivation and limits](relativistic.md). Exact claims concern
the stated equations and replayed endpoints. The noise experiments use
floating-point synthesis followed by integer observations. No finite
sensor test certifies all possible underlying dynamics.

## Reference points

The regression targets are Verge-Phys v1 commit
`8d015c8e4a071aabd3c4ffd2db4d57fc18f04459` and prior adversarial
cross-review findings. The convention translation and signature tests
follow `CausalGram/RelativisticVerge.lean` (SHA-256
`b6b1bd1af235f7c0841ba64a0f5034f21f01731958b2e8a7819f69deb714da1a`).
These sources were inspected read-only. A fresh run has no dependency on
their locations.
