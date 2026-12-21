# Verge

Verge is a research tool for finding sharp mathematical bounds through proof and counterexample. It tightens hypotheses in exact rational arithmetic, measures proof compression through shared definitions, and audits and replays Lean 4 proofs.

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
| **VergeCore (Lean `4.36.0`)** | Pure-`Init` formalisation of `M13` Schur dichotomy (`9/2`) & cross-multiplied rational Rayleigh cut strict progress, `M3` arithmetic `efDeltaK` cost model, `M9` axiom-list inclusion + inductive Birkhoff equational derivability (`EqDerivable`) & countermodel soundness, and `M14` zero-distortion ordering | `78/78` public + `25/25` private = `103/103` literal `[]` axioms, `0` warnings, `leanchecker --fresh` exit `0` | Exact constructive kernel proof (zero `Mathlib`/`Std`) |
| **Suite A (`M13` Lakatos)** | Rational quadratic pencils `Q_Schur` ($\alpha^* = 9/2$), `Q_WCS` ($\alpha^* = 247/210$), `Q_MM` ($\alpha^* = 7/3$) from configured initial brackets with exact SOS residuals, $\alpha^* \pm \varepsilon$ sharpness, single-pivot ablation, and 24-step dyadic bisection | `1`-step exact convergence via multi-mode RREF on all `3/3` configured pencils; `0/1` SOS residual; single-pivot ablation stalls at `>2000`-bit swell; 24-step dyadic misses exact $\alpha^*$ on `3/3` | Exact-$\mathbb{Q}$ rational pencil oracle & independent SOS/Rayleigh recomputation |
| **Suite B (`M3+M2+M16`)** | 6-theorem $N$-variable symmetric polynomial family ($N \in \{3,4,5,6,8,10,12\}$) in $\mathbb{Q}[x_0,\dots,x_{N-1}]$ under $S_N$ quotient bank $\{p_1, p_2, e_2, \Delta_2\}$ against a hash-consed unfactored baseline + matched nulls | `1495/28` (`53.4x`) at $N=10$ and `4873/64` (`76.1x`) at $N=12$; `20/20` random non-invariant definition banks and asymmetric target yield $\Delta K < 0$ | Exact multivariate ring identity oracle + matched nulls |
| **Suite C (`M9+DI-1`)** | Equational rewrite-chain verifier, minimal footprint extraction $T_{\min}(t)$, $(\mathbb{N},+,\cdot)$ & $(\mathbb{Z},+,\cdot)$ countermodels, tight-context control, and `DI-1` axiom-inflation gate | `4/4` terms verified against countermodels, `0` false drops on tight control, `2/2` planted inflations rejected (`1/1` clean constructive admitted) | Finite equational proof-chain checker + `VergeCore.EqDerivable` soundness |
| **Live Lean 4 `M9` Auditor & External Benchmark Harness** | Module-indexed (`env.header.moduleData`) Lean 4 metaprogram auditing all eight `ConstantInfo` constructors, axiom type signatures, `sorryAx`-aware public+private dead binders, call-site recurrence vs built `Expr.beta` hash-consed DAG reuse, and cold `leanchecker` / `leanchecker --fresh` replay | `VergeCore` (`103/103 []`), `CoreInit` (`234/234 []` theorems, `propext` on derived non-theorem helpers), `BraidCore` (`111/111 []`), `IncentreElasticAllN` (`84/84 []`), `GF7DelsarteSharpness` (`57/57 []`), plus 4-archetype suite catching `debug.skipKernelTC true`, `def`/`axiom` smuggling, signature swaps, vacuous modules, and stale `.olean`s with `0` false positives | Zero-lock-in external Lean `4.x` / Mathlib-compatible verification tool |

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

## Zero-Lock-In External Lean `4.x` & Mathlib Boundary

Dropping Verge onto a third-party Lean 4 library requires **zero edits** to the target repository's `lakefile.toml`, `lean-toolchain`, or proof source:

1. External libraries keep their own dependencies and types. The auditor creates a temporary runner and uses the library's native build environment.

2. Module indexing uses `env.header.moduleNames` and `env.header.moduleData[i]!.constNames` to inspect declarations in the target modules without scanning every imported constant.

3. The auditor walks all eight declaration constructors and collects their transitive axioms. It compares axiom type signatures, identifies user-authored unsafe definitions, and excludes proofs containing `sorryAx` from verified dead-hypothesis counts. Kernel replay checks compiled declarations independently of the original elaboration.

4. The auditor measures proof sharing within each theorem, across the library and through local theorem dependencies. It also reports the size of inlined, universe-instantiated and beta-reduced proof graphs when the expansion stays within its resource limits.

## Proof compression and factoring

`ProofDAG` stores repeated operations with identical arguments as one node (hash-consing). Both the unfactored and quotient proofs use this representation, so their compression ratio measures the gain beyond ordinary graph sharing. Every polynomial identity is checked in exact rational arithmetic.

The bit-cost model counts fixed-width opcodes, node pointers and variable indices, plus signed rational literals encoded with Elias gamma codes. It adds the exact numerator and denominator bit lengths of coefficients at each checked node, charging a definition reference as a pointer without repeating its coefficients. The resulting costs are exact under this explicit accounting model.

The Lean auditor interns proof terms across public and private theorems and counts shared type and value nodes across target declarations. Metadata (`MData`) is stripped recursively, including inside applications and binders.

The shared-closure ratio sums the proof sizes of each public theorem and its distinct reachable local lemmas, divided by the sum of all local proof DAG sizes. The call-site recurrence counts one lemma copy per reference edge. The beta-inlining metric counts the actual reduced graph when uncapped.

`verge/subterm_factoring.py` searches for repeated closed subterms (terms without loose bound variables) in supported theorem bodies within each module. It ranks possible private definitions by an upper bound on node savings, measures the actual gain and repeats while a positive gain remains.

The search is greedy and has source printing limits. A candidate is verified only after rebuilding the generated project, checking unchanged statement digests and axiom constraints, confirming that the observed node count matches the plan and replaying the kernel. Global optimality of the factoring remains open.

## Repository Layout

- `lean/VergeCore/`. Modular Pure-`Init` Lean `4.36.0` formal core (`SignedArith.lean`, `Lakatos.lean`, `EFCompression.lean`, `ReverseMath.lean`, `ZeroDistortion.lean`), umbrella `VergeCore.lean`, and `VerifyAxioms.lean`.

- `verge/`. Stdlib-only exact-$\mathbb{Q}$ Python package:

  - `verge/lakatos.py`. Executable Lakatos loop (`exact_psd_or_refute_all`, `run_lakatos_loop`, dyadic baseline, Suite A).

  - `verge/stability.py`, `verge/periodic.py`, `verge/lattices.py` and `verge/f3.py`. Exact inertia, restrained joints, Bloch phases and lattice examples.

  - `verge/ef_compression.py`. Exact multivariate polynomial ring $\mathbb{Q}[x_0,\dots,x_{N-1}]$, hash-consed `ProofDAG`, exact bit costs, $S_N$ quotient compression and matched nulls (Suite B).

  - `verge/reverse_math.py`. Proof-term minimisation, countermodel verification, `DI-1` guard (Suite C).

  - `verge/lean_axiom_auditor.py`. Module-indexed Lean 4 auditor, library interner, shared closure, beta inlining and axiom comparison gate.

  - `verge/subterm_factoring.py`. Greedy factoring of closed subterms with rebuilt-project verification.

  - `verge/benchmark.py`. Reproducible external-library verification benchmark harness (`--target Label=ProjectDir:RootModule` + 4 self-contained external archetypes).

- `tests/`. Zero-shared-code independent exact-$\mathbb{Q}$ verifier (`test_verge_independent.py`) and live Lean `M9` + soundness/robustness regression suite (`test_lean_axiom_auditor.py`).

- `docs/ARCHITECTURE.md`. Constructive kernel boundary, operator contracts, and external adoption architecture.

- `docs/PREREGISTRATION.md`. Five-layer architecture (`M1-M16`), stop-sign bounds, and destructive-interference gates (`DI-1..DI-4`).

## Reproducing Every Result

```bash
# 1. Build VergeCore sequentially, check 78/78 literal [] axioms, and run fresh kernel verification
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

# 5. Verify library interning and factoring
LEAN_NUM_THREADS=1 python3 -I -B tests/test_library_interning.py

# Factor a copy of VergeCore and verify the resulting project
LEAN_NUM_THREADS=1 python3 -B -m verge.subterm_factoring --project lean --module VergeCore --out /tmp/vergecore-factored

# 6. Run reproducible external-library verification benchmark harness
LEAN_NUM_THREADS=1 python3 -I -B verge/benchmark.py --target VergeCore=lean:VergeCore

# 7. Audit any external Lean 4 Lake library with cold kernel replay (--replay-fresh for full prelude replay)
LEAN_NUM_THREADS=1 python3 -B -m verge.lean_axiom_auditor --project /path/to/lake-repo --module MyLib --replay-kernel
```

## Honest Boundaries

The Stage-1 suites establish exact witnesses on rational quadratic pencils, symmetric polynomial families and finite equational rewrite chains. Their scope is these configured families.

The Lean auditor detects unused top-level binders on proofs free of `sorryAx`, audits axiom footprints and signatures, and verifies kernel integrity. Automated tactic synthesis to eliminate deep classical helper dependencies remains an open research direction.

## Licence

Apache-2.0. See [LICENSE](LICENSE).
