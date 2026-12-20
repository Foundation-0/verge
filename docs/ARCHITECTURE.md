# Verge Architecture

Verge is split into three layers that never trust each other's implementation: a Pure-`Init` Lean `4.36.0` kernel core, a stdlib-only exact-$\mathbb{Q}$ Python engine paired with a module-indexed Lean 4 metaprogramming auditor and external-library benchmark harness, and a zero-shared-code independent verifier.

## 1. Pure-`Init` Lean `4.36.0` Formal Core (`lean/VergeCore/`)

`VergeCore` avoids `Mathlib`, `Std`, and tactic automation (`omega`, `simp`, `grind`, `native_decide`) so that every theorem compiles against Lean's core `Init` prelude alone with literal `[]` axioms (verified both by `#print axioms` in `lean/VerifyAxioms.lean` and by cold kernel replay via `lake env leanchecker --fresh VergeCore`).

| Module | Public Theorems | Private Helpers | Responsibility |
|---|---:|---:|---|
| `VergeCore/SignedArith.lean` | `50` | `18` | Constructive signed integer ring `Z` represented as `Nat` pairs (`p - n`), equivalence `Z.eq`, orders `Z.le`/`Z.lt`, strict positivity `Z.mul_pos`, and multiplicative order cancellation `Z.lt_of_mul_pos_right` without `Quot.sound` or `propext` |
| `VergeCore/Lakatos.lean` | `12` | `6` | Exact `3x3` Schur quadratic form `qForm3`, SOS identity, sharp dichotomy at `9/2`, additive cut bounds, rational Rayleigh cut equivalence (`lakatos_rayleigh_below_cut_iff`), and strict cross-multiplied progress (`lakatos_rayleigh_rational_cut_strict_progress`) |
| `VergeCore/EFCompression.lean` | `5` | `0` | Arithmetic cost model for `efDeltaK` positivity, polynomial family crossover inequalities, truncated-subtraction penalty bound, and amortisation monotonicity |
| `VergeCore/ReverseMath.lean` | `7` | `1` | Axiom-list inclusion & drop-one membership properties (`MemAx`, `SubsetAx`, `DI1Admitted`) plus inductive Birkhoff equational derivability (`EqDerivable`), weakening (`eq_derivable_weaken`), semantic model soundness (`eq_derivable_sound`), and countermodel non-derivability (`eq_countermodel_refutes_derivability`) |
| `VergeCore/ZeroDistortion.lean` | `4` | `0` | Definitional zero-distortion predicate (`IsExactSound`), monotone refinement preservation, non-zero distortion breakage, and exact-soundness Pareto ordering |
| **Total** | **`78`** | **`25`** | **`103/103` user theorems with `[]` axioms** |

## 2. Zero-Lock-In External Lean `4.x` & Mathlib Compatibility Boundary

External Lean 4 projects — whether Pure-`Init` constructive cores (`CoreInit`, `BraidCore`) or repositories importing `Std` and `Mathlib` (`180,000+` imported declarations) — must be able to run Verge without inheriting a custom foundation type or pinning to private compiler internals:

1. **Decoupled verification interface:** `VergeCore` serves as Verge's self-contained constructive reference proof of its own operators, never as an upstream dependency that external users must import. External libraries keep their native `Int`/`Rat`/`Real`/Mathlib types untouched; `verge.lean_axiom_auditor` and `verge.benchmark` inspect compiled `.olean` modules from an isolated temporary directory (`0` edits to `lakefile.toml` or `lean-toolchain`).
2. **Module-indexed `EnvironmentHeader` traversal (`O(|target_modules|)`):** Rather than iterating over `env.constants.map₁.toList` (which breaks across Lean `4.37+` internal `SMap` changes and scans every transitive `Mathlib` constant), the metaprogram indexes directly into `env.header.moduleNames` and `env.header.moduleData[i]!.constNames` filtered by `env.getModuleIdxFor?`. Auditing a 20-theorem module atop `Mathlib` visits only those 20 declarations' module entries.
3. **Full eight-constructor declaration audit & fresh transitive axiom walk:** Every target-module constant (`thmInfo`, `defnInfo`, `opaqueInfo`, `axiomInfo`, `quotInfo`, `inductInfo`, `ctorInfo`, `recInfo`) is traversed by an uncached transitive collector (`collectAxiomsFresh`, avoiding `ExportedAxiomsState` undercounts on cyclic inductives). User-authored `unsafe` definitions and raw `axiom` declarations are separated from compiler-synthesised IR helpers (`*.ctorIdx._impl`, `*.mk.injEq`), and every axiom's pretty-printed kernel type signature is recorded in `axiom_signatures`.
4. **`sorryAx`-aware binder audit (`M9`):** `auditBinders` walks `Expr.forallE` and `Expr.lam` across both public and private user theorems. Incomplete theorems depending on `sorryAx` have their unused binders quarantined under `sorry_tainted_theorems_with_unused_prop_hypotheses` rather than misreported as verified dead hypotheses.
5. **Dual Extended-Frege metrics (`M3`):** Reports both the iterative postorder call-site substitution recurrence (`ef_lemma_reuse_ratio_exact`, stack-safe to `>10,000` linear theorem chains) and the actual universe-instantiated, `Expr.beta`-reduced, hash-consed proof-DAG size (`ef_beta_inlined_dag_ratio_exact`).
6. **Cold kernel replay (`--replay-kernel`):** Runs `lake env leanchecker --fresh <RootModule>` in an isolated process group (`start_new_session=True`, `SIGKILL` cleanup on timeout) so `.olean` files compiled with `set_option debug.skipKernelTC true` are caught and rejected by `check_di1_axiom_inflation`.

## 3. Exact-$\mathbb{Q}$ Python Engine & Benchmark Harness (`verge/`)

All arithmetic in `verge/` uses Python's arbitrary-precision `int` and `fractions.Fraction`. Float literals and bare `assert` statements are rejected statically by AST audit in CI.

- **`verge/exact.py`**: Explicit `require()` guard (never stripped under `python3 -O`), canonical fraction serialisation (`frac_str`), and bit-width measurement (`frac_bits`).
- **`verge/lakatos.py`**: Exact rational symmetric congruence $LDL^\top$ (square symmetric exact input only), exact SOS matrix reconstruction, primitive-integer RREF subspace projection, Lagrange determinant interpolation, a rational root solver without a coefficient cutoff (Sturm sign counts on the monic integer transform), and the parametric Lakatos loop for PSD $A$ with distinct stop statuses (`CONVERGED` with a sharpness vector, `PSD_AT_START`, `THRESHOLD_NOT_RATIONAL`, `INFEASIBLE`, `BIT_CAP_REACHED`, `MAX_STEPS_REACHED`), a dyadic bisection baseline and a bisection-with-reconstruction baseline (Suite A).
- **`verge/ef_compression.py`**: Sparse multivariate polynomial ring $\mathbb{Q}[x_0,\dots,x_{N-1}]$, typed `ProofDAG`, $S_N$ quotient bank $\{p_1, p_2, e_2, \Delta_2\}$, seeded random non-invariant null banks, and asymmetric control (Suite B).
- **`verge/reverse_math.py`**: Equational proof-term chain verifier, drop-one minimal footprint extractor, explicit $(\mathbb{N},+,\cdot)$ and $(\mathbb{Z},+,\cdot)$ algebraic countermodels, and `DI-1` guard (Suite C).
- **`verge/lean_axiom_auditor.py`**: Module-indexed live Lean 4 auditor + hardened `DI-1` comparison gate.
- **`verge/benchmark.py`**: Reproducible external-library verification benchmark harness (`python3 -B -m verge.benchmark`) measuring full-module axiom footprints, binder cleanliness, DAG sharing, $\beta$-inlined EF ratios, and `leanchecker --fresh` throughput across arbitrary `--target Label=ProjectDir:RootModule` libraries plus a built-in 4-archetype suite (`PureConstructiveBench`, `StdClassicalBench`, `QuotedPrimeModBench`, `AdversarialBypassBench`).

## 4. Zero-Shared-Code Verification (`tests/`)

- **`tests/test_verge_independent.py`** imports nothing from `verge/`. It runs `python3 -B -m verge.cli` in a subprocess, rejects any JSON float token via `parse_float`, independently recomputes every SOS matrix, Rayleigh cut, symmetric ground identity, countermodel, Lean hygiene check (`78` public theorems), and Python AST scan (`0` floats, `0` bare `assert`s). For Suite A it derives each $\alpha^*$ from $A$ and $C$ (rational roots of the determinant, PSD by principal minors) and compares it with the published value, replays every run in the certificate (witness values, strategy picks, Rayleigh cuts, step chaining, subspace dimensions, boundary and sharpness vectors, bit counts), recomputes both baselines, and recomputes every histogram and summary count from the per-run data.
- **`tests/test_lakatos_robustness.py`** imports `verge.lakatos`: regression tests for the Suite A findings of issue #4, inputs that make each `build_suite_a` gate fail, and certificate mutants that the Suite A verifier must reject.
- **`tests/test_lean_axiom_auditor.py`** verifies the live auditor + cold kernel replay on `VergeCore` and runs adversarial fixtures covering dead hypotheses, `sorryAx` separation, `def`/`axiom` smuggling, axiom signature swaps (`True -> False`), vacuous `0`-theorem candidates, primed/guillemet module names, `1,500`-deep linear theorem chains, stale-`.olean` detection, and exponential-sharing RSS caps.
