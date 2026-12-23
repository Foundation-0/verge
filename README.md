# Verge

Verge searches for mathematical certificates and checks them with exact arithmetic. It also audits Lean 4 proofs so you can see which axioms each theorem uses.

```mermaid
flowchart LR
    C["Conjecture M(alpha) >= 0"] --> P["Exact LDL^T Prover / Refuter"]
    P -->|"SOS residual = 0"| S["Certified Boundary alpha*"]
    P -->|"Primitive v with v^T M v < 0"| L["RREF Subspace Tightening (M13)"]
    L --> C
    S --> Q["Symmetry Quotient & EF DAG (M2 + M3)"]
    Q --> G["Full-Declaration DI-1 & Signature Guard"]
    G --> K["Module-Indexed M9 Auditor + leanchecker --fresh"]
    K -->|"0 dead hyps, [] axioms"| V["Verified Constructive Core"]
```

## What Is Verified

The core results in the table below are backed by either a zero-axiom Lean `4.36.0` proof (`leanchecker --fresh` clean) or a deterministic exact-$\mathbb{Q}$ Python oracle verified with zero floats, zero bare `assert`s, and bit-exact `3x` interpreter parity (`-I -B`, `-I -O -B`, `-I -B -W error`).

| Pillar | What It Checks | Verified Result | Scope & Attribution |
|---|---|---|---|
| **VergeCore (Lean `4.36.0`)** | Pure-`Init` formalisation of `M13` Schur dichotomy (`9/2`) & cross-multiplied rational Rayleigh cut strict progress, `M3` arithmetic `efDeltaK` cost model, `M9` axiom-list inclusion + inductive Birkhoff equational derivability (`EqDerivable`) & countermodel soundness, and `M14` zero-distortion ordering | `87/87` public + `41/41` private = `128/128` literal `[]` axioms, `0` warnings, `leanchecker --fresh` exit `0` | Exact constructive kernel proof (zero `Mathlib`/`Std`) |
| **Suite A (`M13` Lakatos)** | Rational quadratic pencils `Q_Schur` ($\alpha^* = 9/2$), `Q_WCS` ($\alpha^* = 247/210$), `Q_MM` ($\alpha^* = 7/3$) from configured initial brackets with exact SOS residuals, $\alpha^* \pm \varepsilon$ sharpness, single-pivot ablation, and 24-step dyadic bisection | `1`-step exact convergence via multi-mode RREF on all `3/3` configured pencils; `0/1` SOS residual; single-pivot ablation stalls at `>2000`-bit swell; 24-step dyadic misses exact $\alpha^*$ on `3/3` | Exact-$\mathbb{Q}$ rational pencil oracle & independent SOS/Rayleigh recomputation |
| **Suite B (`M3+M2+M16`)** | 6-theorem $N$-variable symmetric polynomial family ($N \in \{3,4,5,6,8,10,12\}$) in $\mathbb{Q}[x_0,\dots,x_{N-1}]$ under $S_N$ quotient bank $\{p_1, p_2, e_2, \Delta_2\}$ vs unfactored per-theorem AST baseline + matched nulls | `10241/64` (`160.0x`) at $N=10$ and `8527/36` (`236.9x`) at $N=12$; `20/20` random non-invariant definition banks and asymmetric target yield $\Delta K < 0$ implements the exact multivariate ring identity oracle + matched nulls |
| **Suite C (`M9+DI-1`)** | Equational rewrite-chain verifier, minimal footprint extraction $T_{\min}(t)$, $(\mathbb{N},+,\cdot)$ & $(\mathbb{Z},+,\cdot)$ countermodels, tight-context control, and `DI-1` axiom-inflation gate | `4/4` terms verified against countermodels, `0` false drops on tight control, `2/2` planted inflations rejected (`1/1` clean constructive admitted) | Finite equational proof-chain checker + `VergeCore.EqDerivable` soundness |
| **Live Lean 4 `M9` Auditor & External Benchmark Harness** provides the module-indexed (`env.header.moduleData`) Lean 4 metaprogram auditing all eight `ConstantInfo` constructors, axiom type signatures, `sorryAx`-aware public+private dead binders, call-site recurrence vs built `Expr.beta` hash-consed DAG reuse, and cold `leanchecker` / `leanchecker --fresh` replay | `VergeCore` (`128/128 []`), `CoreInit` (`234/234 []` theorems, `propext` on derived non-theorem helpers), `BraidCore` (`111/111 []`), `IncentreElasticAllN` (`84/84 []`), `GF7DelsarteSharpness` (`57/57 []`), plus 4-archetype suite catching `debug.skipKernelTC true`, `def`/`axiom` smuggling, signature swaps, vacuous modules, and stale `.olean`s with `0` false positives | Zero-lock-in external Lean `4.x` / Mathlib-compatible verification tool |

## Search with exact replay

`python3 -B -m verge` still runs Suites A, B and C. Add `--suite-d` or `--with-meta-search` to recover three sharp thresholds and search 81 possible combinations of polynomial definitions. The accepted definitions save 1,512 proof nodes at five variables. From a checkout, `--live-m9` also builds Lean and checks each named theorem against its own axiom allowance.

Search can improve sample efficiency on structured proof problems. A candidate still has to pass an independent mathematical check. Running out of evaluations leaves the result inconclusive.

[Search rules, benchmark results and reproduction commands](docs/meta-search.md)

## Periodic prestress stability

A balanced F3 lattice passes the single-cell test at $k=39/4$. Doubling
the period exposes three negative directions, including a displacement
with energy $-1784/15$. The exact transition is the positive root of
$696k^2-6325k-5625$. The [derivation](docs/F3.md) shows why this phase
controls the threshold even when arbitrary wavelengths are permitted.

Run `python3 -I -B tests/test_stability.py` for exact certificates.
The [stability guide](docs/STABILITY.md) covers the tangent matrix,
witness replay, critical stiffness and finite Bloch scans. In a study
of 500 adversarial lattices, 131 of 468 single-cell releases buckled
on a doubled period. An independent NumPy eigensolver agreed with all
9,000 exact inertia checks on the tested sectors.

### Continuous Bloch stability

A guided chain with $K(q)=(\cos q-3/5)^2-1/50$ passes all periods
through five. A six-cell trial has energy $-3/25$, and the minimum
occurs at an irrational number of turns. In a separate study, 139 of
500 chains passed all four short-period screens and still buckled.

Two independent proofs released the same 200 stable cases. One replays
a C11 subdivision with rational spectral bounds. The other checks a
single rational Gram matrix for all wavevectors.

Run `bash tests/check_torus.sh` with NumPy 2 and a C11 compiler.
The [continuous guide](docs/TORUS.md) gives the proof formats, timing,
failure periods and search limits. See also the [Gram degree gap](docs/GRAM.md)
and [which geometries admit finite tests](docs/ZONE.md).

## Auditing external Lean libraries

External libraries can keep their own Lake configuration, toolchain and imports. The auditor runs a temporary Lean script and reads declarations by module index. It inspects the target modules without scanning every constant in imported libraries.

The audit checks all eight declaration kinds, reports user axioms and unsafe declarations, and compares axiom signatures. It keeps proofs that depend on `sorryAx` out of verified counts of unused hypotheses. Use `--replay-kernel` for target modules or `--replay-fresh` to include the prelude.

The compression report measures reuse at call sites and in a graph built after beta reduction. The denominator includes both public and private proofs.

## Repository Layout

- `lean/VergeCore/` contains the modular Pure-`Init` Lean `4.36.0` formal core (`SignedArith.lean`, `Lakatos.lean`, `EFCompression.lean`, `ReverseMath.lean`, `ZeroDistortion.lean`, `MetaSearch.lean`), umbrella `VergeCore.lean`, and `VerifyAxioms.lean`.

- `verge/` contains the standard library exact rational checks.

  - `verge/lakatos.py` runs the Lakatos loop (`exact_psd_or_refute_all`, `run_lakatos_loop`, dyadic baseline, Suite A).

  - `verge/stability.py`, `verge/periodic.py`, `verge/lattices.py` and `verge/f3.py` cover exact inertia, restrained joints, Bloch phases and lattice examples.

  - `verge/ef_compression.py` implements the exact multivariate polynomial ring $\mathbb{Q}[x_0,\dots,x_{N-1}]$, typed `ProofDAG`, $S_N$ quotient compression, matched nulls (Suite B).

  - `verge/reverse_math.py` covers proof-term minimisation, countermodel verification, `DI-1` guard (Suite C).

  - `verge/lean_axiom_auditor.py` provides the module-indexed live Lean 4 auditor, `Expr.beta` DAG inliner, and hardened `DI-1` comparison gate.

  - `verge/benchmark.py` runs the reproducible external-library verification benchmark harness (`--target Label=ProjectDir:RootModule` + 4 self-contained external archetypes).

- `tests/` contains the independent exact-$\mathbb{Q}$ verifier (`test_verge_independent.py`) and live Lean `M9` + soundness/robustness regression suite (`test_lean_axiom_auditor.py`).

- `docs/ARCHITECTURE.md` covers the constructive kernel boundary, operator contracts, and external adoption architecture.

- `docs/PREREGISTRATION.md` describes the five-layer architecture (`M1 to M16`), stop-sign bounds, and destructive-interference gates (`DI-1..DI-4`).

## Reproducing Every Result

```bash
# 1. Build VergeCore sequentially, check 87/87 literal [] axioms, and run fresh kernel verification
cd lean
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh VergeCore
cd ..

# 2. Run exact-Q Suite A/B/C certificate generation
python3 -B -m verge

# 3. Run zero-shared-code independent verifier under 3x interpreter parity
python3 -I -B tests/test_verge_independent.py
python3 -I -O -B tests/test_verge_independent.py
python3 -I -B -W error tests/test_verge_independent.py

# 4. Run live Lean 4 M9 auditor, soundness/robustness regressions, and RSS cap checks
LEAN_NUM_THREADS=1 python3 -I -B tests/test_lean_axiom_auditor.py

# 5. Run reproducible external-library verification benchmark harness
LEAN_NUM_THREADS=1 python3 -I -B verge/benchmark.py --target VergeCore=lean:VergeCore

# 6. Audit any external Lean 4 Lake library with cold kernel replay (--replay-fresh for full prelude replay)
LEAN_NUM_THREADS=1 python3 -B -m verge.lean_axiom_auditor --project /path/to/lake-repo --module MyLib --replay-kernel
```

## Honest Boundaries

The examples cover rational pencils, symmetric polynomial identities and finite rewrite chains. Search leaves decidability, proof strength and worst-case complexity unchanged. The limits studied by Cook and Reckhow, Gödel and Rice still apply, as do the limits on description length and erasure cost associated with Kolmogorov and Landauer.

## Licence

Apache-2.0. See [LICENSE](LICENSE).
