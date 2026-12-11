# Verge Architecture

Verge is split into three clean layers that never trust each other's implementation: a Pure-`Init` Lean `4.36.0` kernel core, a stdlib-only exact-$\mathbb{Q}$ Python engine plus live Lean metaprogramming auditor, and a zero-shared-code independent verifier.

## 1. Pure-`Init` Lean `4.36.0` Formal Core (`lean/VergeCore/`)

`VergeCore` deliberately avoids `Mathlib`, `Std`, and tactic automation (`omega`, `simp`, `grind`, `native_decide`) so that every theorem compiles against Lean's core `Init` prelude alone with literal `[]` axioms (verified both by `#print axioms` in `lean/VerifyAxioms.lean` and by the standalone kernel checker `lake env leanchecker --fresh VergeCore`).

| Module | Public Theorems | Private Helpers | Responsibility |
|---|---:|---:|---|
| `VergeCore/SignedArith.lean` | `42` | `15` | Constructive signed integer ring `Z` represented as `Nat` pairs (`pos - neg`), setoid equivalence `Z.Eq`, order `Z.Le`, and ring laws without `Quot.sound` or `propext` |
| `VergeCore/Lakatos.lean` | `10` | `6` | Exact `3x3` Schur quadratic form `qForm3`, SOS identity (`2*Q_Schur = (2*a - 9)*x^2 + (2*y - 2*z - x)^2 + 2*(z - 2*x)^2`), PSD sufficiency for `2*a >= 9`, counterexample witness `(2,5,4)` for `2*a < 9`, sharp dichotomy, and Rayleigh non-overshoot |
| `VergeCore/EFCompression.lean` | `5` | `0` | Extended-Frege $\Delta K$ positivity equivalence, quadratic and cubic family crossover dominance, null-definition penalty, and amortisation monotonicity |
| `VergeCore/ReverseMath.lean` | `4` | `0` | Weakest-theory soundness, drop-required breakage, dead-hypothesis pruning, and `DI-1` axiom-inflation rejection theorem |
| `VergeCore/ZeroDistortion.lean` | `4` | `0` | Zero-distortion soundness equivalence (`M14`), monotone refinement invariance, non-zero distortion breakage, and Pareto dominance at `D = 0` |
| **Total** | **`65`** | **`21`** | **`86/86` user theorems with `[]` axioms** |

## 2. Exact-$\mathbb{Q}$ Python Engine (`verge/`)

All arithmetic in `verge/` uses Python's arbitrary-precision `int` and `fractions.Fraction`. Float literals and bare `assert` statements are rejected statically by AST audit in CI.

- **`verge/exact.py`**: Explicit `require()` guard (never stripped under `python3 -O`), canonical fraction serialisation (`frac_str`), and numerator+denominator bit-width measurement (`frac_bits`).
- **`verge/lakatos.py`**: Exact rational symmetric congruence $LDL^\top$ (`exact_psd_or_refute_all`), exact SOS matrix reconstruction (`verify_sos_exact`), canonical primitive-integer RREF subspace projection (`rref_basis`, `subspace_project`), Lagrange interpolation of subspace characteristic determinants (`lagrange_poly`), exact rational root theorem solver (`exact_rational_roots`), and the parametric Lakatos loop (`run_lakatos_loop`) with three strategies (`multimode_rref`, `sequential_novel`, `naive_first_only`) plus 24-step dyadic bisection baseline.
- **`verge/ef_compression.py`**: Sparse multivariate polynomial ring $\mathbb{Q}[x_0,\dots,x_{N-1}]$, typed `ProofDAG` tracking total nodes, irreversible merges (`M16`), and coefficient bit-widths (`DI-3`), canonical $S_N$ quotient bank $\{p_1, p_2, e_2, \Delta_2\}$, unfactored Frege vs Extended-Frege DAG builders, $B=20$ seeded random non-invariant null definitions, and asymmetric target control.
- **`verge/reverse_math.py`**: Equational proof-term chain verifier (`check_proof_term`), minimal footprint extractor with `100%` drop-one sharpness (`extract_minimal_footprint`), explicit $(\mathbb{N},+,\cdot)$ and $(\mathbb{Z},+,\cdot)$ algebraic countermodels, and `DI-1` axiom-inflation guard.
- **`verge/lean_axiom_auditor.py`**: Stage-2 live Lean `4.36.0` auditor. Invokes `LEAN_NUM_THREADS=1 lake env lean` on a generated metaprogram inside an isolated `tempfile.TemporaryDirectory` so the target repository is never mutated.

### Live Lean 4 Metaprogram Mechanics (`verge/lean_axiom_auditor.py`)

For every compiled `.olean` module matching `root_module` (or its submodules):

1. **Source-range separation:** Uses `Lean.findDeclarationRanges?` to distinguish user-authored theorems (public and private) from compiler-synthesised lemmas (`mk.inj`, `mk.injEq`, `sizeOf_spec`, `brecOn`, `eq_1`, `decEq._proof_*`). Both categories are reported explicitly.
2. **Exact kernel axiom audit:** Runs `Lean.collectAxioms` on every theorem and classifies footprints (`pure_empty`, `propext_only`, `quot_sound`, `classical_choice`, `sorry_tainted`, `custom_axiom`).
3. **Exact unused-binder & dead-hypothesis scan:** Walks each theorem's type (`Expr.forallE`) and proof term (`Expr.lam`) in lockstep under `Meta.withLocalDecl`, checking `Meta.isProp`, `!body.hasLooseBVar 0`, and `!valBody.hasLooseBVar 0`. Stops cleanly on eta-contracted proofs to guarantee zero false positives.
4. **Exact arbitrary-precision proof-DAG compression:** Computes per-theorem unique `Expr` DAG nodes, exact memoized `Nat` tree size, and local-theorem DAG call-site multiplicities inside Lean; then computes exact topological DP inlining and `Fraction` compression ratios in Python, always charging the full library proof DAG (public + private helpers) in the denominator.
5. **`DI-1` cross-module comparison:** `check_di1_axiom_inflation(base_report, candidate_report)` enforces `candidate_axiom_union <= base_axiom_union`.

## 3. Zero-Shared-Code Verification (`tests/`)

- **`tests/test_verge_independent.py`** imports nothing from `verge/`. It executes `python3 -B -m verge.cli` in a subprocess, rejects any JSON float token via `parse_float`, independently checks every SOS matrix entry, every Rayleigh cut, every symmetric ground identity, every countermodel, every Lean source hygiene invariant across all 6 `VergeCore` files, and runs an AST scan forbidding `float` literals and bare `assert`s across `verge/` and `tests/`.
- **`tests/test_lean_axiom_auditor.py`** verifies the live auditor on `VergeCore` and constructs temporary adversarial Lean `4.36.0` libraries with planted dead `Prop` hypotheses, dead value binders, `propext`, and `Classical.choice` to confirm `100%` detection and `0` false positives.
