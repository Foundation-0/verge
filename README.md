# Verge

Formal proof systems treat refutation as an error path and definition invention as an undocumented human art, even though every sharp mathematical boundary lives precisely where proof and counterexample meet. Verge formalises and executes that boundary: counterexample-guided hypothesis tightening in exact rational arithmetic, canonical symmetry-quotient Extended-Frege compression, and module-indexed kernel auditing plus cold kernel replay over Lean 4 proof terms.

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
| **Suite A (`M13` Lakatos)** | Exact Lakatos loop on symmetric pencils $\alpha A + C$ with $A$ checked PSD: `Q_Schur` ($\alpha^* = 9/2$), `Q_WCS` ($247/210$), `Q_MM` ($7/3$), `Q_Cong5` ($2$); three witness strategies run from $\alpha_0 = 0$ and from the 40 starts $\alpha_0 = (k/40)\,\alpha^*$; single-witness runs over the 24 coordinate orders of `Q_MM`; exact SOS at $\alpha^* + \varepsilon$ and refutations at $\alpha^* - \varepsilon$; 24-step bisection on $[0, 10]$; bisection with simplest-rational reconstruction | A run is reported as converged only with an exact SOS at $\alpha^*$ and a vector $v$ with $v^\top M(\alpha^*) v = 0$, $v^\top A v > 0$. From $\alpha_0 = 0$ the multi-witness strategy takes `1` step on `4/4` families; its step-0 witnesses span the whole space on `Q_WCS` and `Q_MM`, a line on `Q_Schur` and 4 of 5 dimensions on `Q_Cong5`. Over the 40 starts it takes `1`–`4` steps and stops at the 2000-bit cap for `4/40` `Q_MM` starts. From $\alpha_0 = 0$ the one-witness strategies take `1` (`Q_Schur`), `4` (`Q_WCS`), `3` (`Q_Cong5`) steps; on `Q_MM` the sequential one takes `4` and the first-witness ablation stops at the cap (largest evaluated $\alpha$: 505 bits), and over the 24 coordinate orders of `Q_MM` the ablation stops on `20` and converges in `4` steps on `4`. No point of 24-step bisection on $[0, 10]$ can equal any of the four $\alpha^*$ (arithmetic fact); on `Q_Schur` from $[0, 16]$ it ends exactly on $9/2$. Reconstruction recovers every $\alpha^*$ with `9` / `21` / `11` / `5` PSD checks | Exact-$\mathbb{Q}$ pencil oracle; the independent verifier derives each $\alpha^*$ from $A$ and $C$, replays every trace and recomputes both baselines |
| **Suite B (`M3+M2+M16`)** | 6-theorem $N$-variable symmetric polynomial family ($N \in \{3,4,5,6,8,10,12\}$) in $\mathbb{Q}[x_0,\dots,x_{N-1}]$ under $S_N$ quotient bank $\{p_1, p_2, e_2, \Delta_2\}$ vs unfactored per-theorem AST baseline + matched nulls | `10241/64` (`160.0x`) at $N=10$ and `8527/36` (`236.9x`) at $N=12$; `20/20` random non-invariant definition banks and asymmetric target yield $\Delta K < 0$ | Exact multivariate ring identity oracle + matched nulls |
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

1. **`VergeCore` is never forced as a library dependency.** External libraries keep their native `Std` or `Mathlib` types; `verge.lean_axiom_auditor` runs an ephemeral runner inside `tempfile.TemporaryDirectory` via `LEAN_NUM_THREADS=1 lake env lean`.
2. **Module-indexed `O(|target_modules|)` inspection (`env.header.moduleData`).** Rather than enumerating `env.constants.map₁.toList` (which couples to private `SMap` internals and scans all `180,000+` imported `Mathlib` constants), Verge indexes directly into `env.header.moduleNames` and `env.header.moduleData[i]!.constNames`, auditing a small module on top of `Mathlib` in milliseconds while remaining forward-compatible across Lean `4.x` releases (`4.36`, `4.37+`).
3. **Full eight-constructor declaration & signature coverage.** Every target-module declaration (`theorem`, `def`, `opaque`, `axiom`, `induct`, `ctor`, `rec`, `quot`) is walked by a fresh transitive axiom collector. User-authored `unsafe` definitions and raw `axiom` declarations are separated from compiler-synthesised IR helpers (`*.mk.injEq`, `*.ctorIdx._impl`), custom axiom type signatures are compared across baseline and candidate (`DI-1` rejects `axiom myAx : True` $\to$ `axiom myAx : False`), `sorryAx`-tainted stubs are quarantined from verified dead-hypothesis counts, and `--replay-kernel` / `--replay-fresh` invoke `lake env leanchecker` (fast target-module replay or full `--fresh` prelude replay) in a timeout-guarded process group to defeat `set_option debug.skipKernelTC true`.
4. **Transparent dual Extended-Frege metrics.** Verge reports **both** the iterative postorder call-site recurrence (`inlined(T) = dag(T) + \sum_L \text{edges}(T, L)(\text{inlined}(L) - 1)`, stack-safe on `>10,000`-deep theorem chains) **and** the actual built, universe-instantiated, `Expr.beta`-reduced, hash-consed proof-DAG node ratio (`ef_beta_inlined_dag_ratio_decimal_3dp`), charging the entire library's public and private proof DAG in the denominator.

## Repository Layout

- `lean/VergeCore/` — Modular Pure-`Init` Lean `4.36.0` formal core (`SignedArith.lean`, `Lakatos.lean`, `EFCompression.lean`, `ReverseMath.lean`, `ZeroDistortion.lean`), umbrella `VergeCore.lean`, and `VerifyAxioms.lean`.
- `verge/` — Stdlib-only exact-$\mathbb{Q}$ Python package:
  - `verge/lakatos.py` — Executable Lakatos loop (`exact_psd_or_refute_all`, `run_lakatos_loop`, dyadic and reconstruction baselines, Suite A).
  - `verge/stability.py`, `verge/periodic.py`, `verge/lattices.py` and `verge/f3.py` — exact inertia, restrained joints, Bloch phases and lattice examples.
  - `verge/ef_compression.py` — Exact multivariate polynomial ring $\mathbb{Q}[x_0,\dots,x_{N-1}]$, typed `ProofDAG`, $S_N$ quotient compression, matched nulls (Suite B).
  - `verge/reverse_math.py` — Proof-term minimisation, countermodel verification, `DI-1` guard (Suite C).
  - `verge/lean_axiom_auditor.py` — Module-indexed live Lean 4 auditor, `Expr.beta` DAG inliner, and hardened `DI-1` comparison gate.
  - `verge/benchmark.py` — Reproducible external-library verification benchmark harness (`--target Label=ProjectDir:RootModule` + 4 self-contained external archetypes).
- `tests/` — Zero-shared-code independent exact-$\mathbb{Q}$ verifier (`test_verge_independent.py`), Suite A regressions and verifier negative controls (`test_lakatos_robustness.py`), and live Lean `M9` + soundness/robustness regression suite (`test_lean_axiom_auditor.py`).
- `docs/ARCHITECTURE.md` — Constructive kernel boundary, operator contracts, and external adoption architecture.
- `docs/PREREGISTRATION.md` — Five-layer architecture (`M1–M16`), stop-sign bounds, and destructive-interference gates (`DI-1..DI-4`).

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

# 5. Run reproducible external-library verification benchmark harness
LEAN_NUM_THREADS=1 python3 -I -B verge/benchmark.py --target VergeCore=lean:VergeCore

# 6. Audit any external Lean 4 Lake library with cold kernel replay (--replay-fresh for full prelude replay)
LEAN_NUM_THREADS=1 python3 -B -m verge.lean_axiom_auditor --project /path/to/lake-repo --module MyLib --replay-kernel
```

## Honest Boundaries

Suite A's loop is defined only for positive semidefinite $A$ (checked; other input is refused) and can end exactly only when $\alpha^*$ is rational. When the witness subspace is the whole space and the largest root of $\det(\alpha A + C)$ is irrational it stops with `THRESHOLD_NOT_RATIONAL` and a bracket whose ends carry a refuting vector and an exact SOS; it stops with `INFEASIBLE` when no $\alpha$ can give a PSD pencil, and with `BIT_CAP_REACHED` (default 2000 bits) or `MAX_STEPS_REACHED` without any convergence claim. The argument behind the subspace-determinant step (it never passes $\alpha^*$, and the irrationality and infeasibility conclusions drawn from the determinant) is written out in `verge/lakatos.py` and is not machine-checked; `lean/VergeCore/Lakatos.lean` covers the $9/2$ dichotomy of `Q_Schur` and the cross-multiplied Rayleigh-cut statements (`lakatos_rayleigh_below_cut_iff`, `lakatos_rayleigh_rational_cut_strict_progress`), not the determinant step.

The Stage-1 suites (`M13`, `M3+M2+M16`, `M9+DI-1`) establish exact constructive witnesses on rational quadratic pencils, symmetric polynomial families, and equational rewrite chains — not general undecidable theorem discovery over arbitrary first-order theories. Likewise, `verge/lean_axiom_auditor.py` detects provably unused top-level binders on `sorryAx`-free proof terms, audits full-module axiom footprints and signatures, and verifies kernel integrity via `leanchecker --fresh`; automated tactic synthesis that rewrites proof bodies to eliminate deep classical helper dependencies remains an open research direction.

## Licence

Apache-2.0. See [LICENSE](LICENSE).
