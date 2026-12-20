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
| **Suite A (`M13` Lakatos)** | Rational quadratic pencils `Q_Schur` ($\alpha^* = 9/2$), `Q_WCS` ($\alpha^* = 247/210$), `Q_MM` ($\alpha^* = 7/3$) from configured initial brackets with exact SOS residuals, $\alpha^* \pm \varepsilon$ sharpness, single-pivot ablation, and 24-step dyadic bisection | `1`-step exact convergence via multi-mode RREF on all `3/3` configured pencils; `0/1` SOS residual; single-pivot ablation stalls at `>2000`-bit swell; 24-step dyadic misses exact $\alpha^*$ on `3/3` | Exact-$\mathbb{Q}$ rational pencil oracle & independent SOS/Rayleigh recomputation |
| **Suite B (`M3+M2+M16`)** | 6-theorem $N$-variable symmetric polynomial family ($N \in \{3,4,5,6,8,10,12\}$) in $\mathbb{Q}[x_0,\dots,x_{N-1}]$ under $S_N$ quotient bank $\{p_1, p_2, e_2, \Delta_2\}$ vs unfactored per-theorem AST baseline + matched nulls | `10241/64` (`160.0x`) at $N=10$ and `8527/36` (`236.9x`) at $N=12$; `20/20` random non-invariant definition banks and asymmetric target yield $\Delta K < 0$ | Exact multivariate ring identity oracle + matched nulls |
| **Suite C (`M9+DI-1`)** | Equational proof checker (a step is accepted only if it replaces one subterm by one instance of the cited axiom schema; `8` schemas, each one equation); proof footprints (labels a checked proof cites); search of a fixed list of finite structures (all `4096` on `2` elements, then `8` named ones) for necessity of each cited label and independence of each uncited label; tight control with a planted redundant label; the `DI-1` rule of `DI1Admitted` on pairs of checked proofs | `4` proofs, `3141` steps checked (P3 Schur identity: `3070`); necessity shown for `15/17` cited labels (not shown: `ADD_ASSOC`, `ADD_COMM` in P3); independence shown for `9/9` uncited labels; P4 prunes `0` labels, its planted variant prunes exactly `MUL_COMM`; `DI-1` rejects `2/2` inflating candidates and admits `1/4` cases; `5/5` negative controls rejected | Stdlib Python checker, re-checked by the independent verifier with its own parser and rewriter; no Python proof is translated to Lean (see Honest Boundaries) |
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
  - `verge/lakatos.py` — Executable Lakatos loop (`exact_psd_or_refute_all`, `run_lakatos_loop`, dyadic baseline, Suite A).
  - `verge/stability.py`, `verge/periodic.py`, `verge/lattices.py` and `verge/f3.py` — exact inertia, restrained joints, Bloch phases and lattice examples.
  - `verge/ef_compression.py` — Exact multivariate polynomial ring $\mathbb{Q}[x_0,\dots,x_{N-1}]$, typed `ProofDAG`, $S_N$ quotient compression, matched nulls (Suite B).
  - `verge/reverse_math.py` — Term parser, equational step checker, proof footprints, finite-structure search, `DI-1` rule on checked proofs (Suite C).
  - `verge/lean_axiom_auditor.py` — Module-indexed live Lean 4 auditor, `Expr.beta` DAG inliner, and hardened `DI-1` comparison gate.
  - `verge/benchmark.py` — Reproducible external-library verification benchmark harness (`--target Label=ProjectDir:RootModule` + 4 self-contained external archetypes).
- `tests/` — Zero-shared-code independent exact-$\mathbb{Q}$ verifier (`test_verge_independent.py`), Suite C negative controls and certificate mutations (`test_reverse_math_checker.py`), and live Lean `M9` + soundness/robustness regression suite (`test_lean_axiom_auditor.py`).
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

# 3b. Suite C checker negative controls and certificate mutations (same three modes)
python3 -I -B tests/test_reverse_math_checker.py

# 4. Run live Lean 4 M9 auditor, soundness/robustness regressions, and RSS cap checks
LEAN_NUM_THREADS=1 python3 -I -B tests/test_lean_axiom_auditor.py

# 5. Run reproducible external-library verification benchmark harness
LEAN_NUM_THREADS=1 python3 -I -B verge/benchmark.py --target VergeCore=lean:VergeCore

# 6. Audit any external Lean 4 Lake library with cold kernel replay (--replay-fresh for full prelude replay)
LEAN_NUM_THREADS=1 python3 -B -m verge.lean_axiom_auditor --project /path/to/lake-repo --module MyLib --replay-kernel
```

## Honest Boundaries

The Stage-1 suites (`M13`, `M3+M2+M16`, `M9+DI-1`) establish exact constructive witnesses on rational quadratic pencils, symmetric polynomial families, and equational rewrite chains — not general undecidable theorem discovery over arbitrary first-order theories. Likewise, `verge/lean_axiom_auditor.py` detects provably unused top-level binders on `sorryAx`-free proof terms, audits full-module axiom footprints and signatures, and verifies kernel integrity via `leanchecker --fresh`; automated tactic synthesis that rewrites proof bodies to eliminate deep classical helper dependencies remains an open research direction.

Suite C: a footprint is the set of labels one checked proof cites; it is not claimed to be a smallest axiom set for the theorem. Necessity of a cited label is shown only when a structure in the searched list makes the other cited labels hold and the goal fail; for P3 no such structure was found for `ADD_ASSOC` or `ADD_COMM`. `ADD_COMM` follows from P3's other six labels by expanding `(1 + 1)*(a + b)` in two ways; that standard argument is not checked by the code. The P3 proof is produced by a ring normaliser and counts only because every one of its `3070` steps passes the checker. For terms without unary `-`, each accepted step corresponds to a `VergeCore.EqDerivable` derivation (an axiom instance, `symm` for right-to-left use, `congAdd`/`congMul` with `refl` along the path, `trans` between steps), and a necessity structure is an `EqModel` to which `eq_countermodel_refutes_derivability` applies; this correspondence is an argument, not a formalisation, and it covers P1 and P4 only, because `EqTerm` has no unary minus (P2, P3 and the `DI-1` proofs that cite `ADD_INV` use it). The Lean theorems `m9_*` and `m3_m9_di1_axiom_inflation_rejected` are facts about lists of numbers and are not used by the Python code. `check_di1_axiom_inflation` in `verge/lean_axiom_auditor.py` checks only the subset leg of the `DI-1` rule.

## Licence

Apache-2.0. See [LICENSE](LICENSE).
