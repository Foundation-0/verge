# Verge

Formal proof systems treat refutation as an error path and definition invention as an undocumented human art, even though every sharp mathematical boundary lives precisely where proof and counterexample meet. Verge formalises and executes that boundary: counterexample-guided hypothesis tightening in exact rational arithmetic, canonical symmetry-quotient Extended-Frege compression, and live kernel-level reverse-mathematics auditing over Lean 4 proof terms.

```mermaid
flowchart LR
    C["Conjecture M(alpha) >= 0"] --> P["Exact LDL^T Prover / Refuter"]
    P -->|"SOS residual = 0"| S["Certified Boundary alpha*"]
    P -->|"Primitive v with v^T M v < 0"| L["RREF Subspace Tightening (M13)"]
    L --> C
    S --> Q["Symmetry Quotient & EF DAG (M2 + M3)"]
    Q --> G["DI-1 Axiom-Inflation Guard"]
    G --> K["Live Lean 4 Kernel Auditor (M9)"]
    K -->|"0 dead hyps, [] axioms"| V["Verified Pure-Init Core"]
```

## What Is Verified

The core results in the table below are backed by either a zero-axiom Lean `4.36.0` proof (`leanchecker --fresh` clean) or a deterministic exact-$\mathbb{Q}$ Python oracle verified with zero floats, zero bare `assert`s, and bit-exact `3x` interpreter parity (`-I -B`, `-I -O -B`, `-I -B -W error`).

| Pillar | What It Checks | Verified Result | Scope & Attribution |
|---|---|---|---|
| **VergeCore (Lean `4.36.0`)** | Pure-`Init` formalisation of `M13` Schur dichotomy, `M3` Extended-Frege crossover & null penalty, `M9` weakest-theory soundness & `DI-1` guard, `M14` zero-distortion Pareto frontier | `65/65` public + `21/21` private = `86/86` literal `[]` axioms, `0` warnings, `leanchecker --fresh` exit `0` | Exact constructive kernel proof (`N0/N1` foundation) |
| **Suite A (`M13` Lakatos)** | `Q_Schur` ($\alpha^* = 9/2$), `Q_WCS` ($\alpha^* = 247/210$), `Q_MM` ($\alpha^* = 7/3$) with exact SOS residuals, $\alpha^* \pm \varepsilon$ sharpness, naive ablation (`DI-2`/`DI-3`), and 24-step dyadic baseline | `1`-step exact convergence via multi-mode RREF on all `3/3` families; `0/1` SOS residual; naive ablation stalls at `>2000`-bit swell; 24-step dyadic misses exact $\alpha^*$ on `3/3` | Exact-$\mathbb{Q}$ rational pencil oracle (`N1` executable loop) |
| **Suite B (`M3+M2+M16`)** | 6-theorem $N$-variable symmetric polynomial family ($N \in \{3,4,5,6,8,10,12\}$) in $\mathbb{Q}[x_0,\dots,x_{N-1}]$ under $S_N$ quotient bank $\{p_1, p_2, e_2, \Delta_2\}$ vs unfactored Frege + matched nulls | `10241/64` (`160.0x`) at $N=10$ and `8527/36` (`236.9x`) at $N=12$; `20/20` random-definition nulls strictly negative (`Delta-K < 0`); asymmetric control `Delta-K = -44` | Exact ring identity oracle + matched nulls (`N0/N1`) |
| **Suite C (`M9+DI-1`)** | Proof-term minimal axiom extraction $T_{\min}(t)$, `100%` drop-one sharpness, $(\mathbb{N},+,\cdot)$ & $(\mathbb{Z},+,\cdot)$ countermodels, tight-context null, and `DI-1` axiom-inflation gate | `4/4` terms sharp, `0` false drops on tight control, `2/2` planted inflations rejected (`1/1` clean constructive admitted) | Exact equational proof-term checker (`N0/N1`) |
| **Live Lean 4 `M9` Auditor** | Real Lean `4.36.0` metaprogram inspecting compiled `.olean` environments for kernel axioms (`CollectAxioms`), provably dead hypotheses (`!hasLooseBVar 0`), and inter-theorem EF lemma reuse | Audited on `VergeCore` (`86` user thms) and `HoneCore` (`219` user thms) plus adversarial planted fixtures (`2/2` dead `Prop` hyps, `1/1` dead value binder, `propext`/`Classical.choice` caught, `0` false positives) | Live Lean `4.36.0` kernel metaprogram (Stage-2 tool) |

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
rational Gram lift for all wavevectors.

On [120 supported three-dimensional cells](docs/TRUSSES.md), 25
instabilities survived both the doubled and fourth-order grids. Exact
off-grid modes exposed all 25. The other 40 instabilities were visible
on the fourth-order grid. All 55 stable cells have continuous Gram proofs.
The [masked lift](docs/GRAM.md) cut the two-dimensional checkerboard
certificate at $m=5/4$ from 3,878 to 656 bytes.

Run `bash tests/check_torus.sh` with NumPy 2, SciPy and a C11 compiler
supporting `__int128` and checked arithmetic.
The [continuous guide](docs/TORUS.md) gives the proof formats, timing,
failure periods and search limits. See also the [Gram degree gap](docs/GRAM.md)
and [which geometries admit finite tests](docs/ZONE.md).

### Prestress and unilateral cables

[Exact LP and monotone LCP solvers](docs/PRICES.md) use a signed price
market to choose scales and active variables. Certificates replay against
the original rational data. In a [100-case comparison](docs/PRICE_STUDY.md)
the price-scaled and plain rational solvers both certified every result.
On the 60 cases above $2^{53}$, FP64 HiGHS returned 45 wrong feasibility
verdicts. Plain rational pivots were fastest on these small systems.

## Live Lean 4 `M9` Audit Across Real Formal Libraries

Running `verge.lean_axiom_auditor` directly against compiled `.olean` environments separates user-authored declarations (via kernel `findDeclarationRanges?`) from compiler-synthesised auxiliaries, checks every theorem's exact axiom set and binder liveness, and measures exact arbitrary-precision proof-DAG compression (charging the entire library's proof DAG in the denominator, including private helper lemmas):

| Compiled Library | User Theorems (Public + Private) | Pure `[]` Axioms | Unused `Prop` Hyps / Value Binders | Intra-Proof DAG Sharing | Inter-Theorem EF Lemma Reuse | Peak Single-Theorem Inlined Expansion |
|---|---:|---:|---:|---:|---:|---|
| **`VergeCore`** (this repo, 6 modules) | `86` (`65 + 21`) | `86/86` (`100%`) | `0/60` / `0/246` | `22.686x` (`329129/14508`) | `160.882x` (`2795477/17376`) | `lakatos_schur_sharp_dichotomy` (`854,688 / 171 = 4,998.175x`) |
| **`HoneCore`** (cross-repo audit, 8 modules) | `219` (`202 + 17`) | `219/219` (`100%`) | `0/120` / `0/801` | `30.150x` (`1568980/52039`) | `2,675.750x` (`157176234/58741`) | `mzi_cascaded_unitary_norm_preserve` (`12,056,520 / 152 = 79,319.211x`) |

One concrete kernel subtlety surfaced immediately during the live audit of `VergeCore`: even when `86/86` user-authored theorems depend on `[]` axioms, Lean's `structure` elaborator still synthesises `3` unused `*.mk.injEq` theorems (`Z.mk.injEq`, `EFCompressionSpec.mk.injEq`, `CompressionState.mk.injEq`) that pull in `propext`. Separating source-range declarations from compiler-synthesised auxiliaries keeps both visible rather than letting one obscure the other.

## Repository Layout

- `lean/VergeCore/` — Modular Pure-`Init` Lean `4.36.0` formal core (`SignedArith.lean`, `Lakatos.lean`, `EFCompression.lean`, `ReverseMath.lean`, `ZeroDistortion.lean`), umbrella `VergeCore.lean`, and `VerifyAxioms.lean`.
- `verge/` — Stdlib-only exact-$\mathbb{Q}$ Python package:
  - `verge/lakatos.py` — Executable Lakatos loop (`exact_psd_or_refute_all`, `run_lakatos_loop`, dyadic baseline, Suite A).
  - `verge/stability.py`, `verge/periodic.py`, `verge/lattices.py` and `verge/f3.py` — exact inertia, restrained joints, Bloch phases and lattice examples.
  - `verge/ef_compression.py` — Exact multivariate polynomial ring $\mathbb{Q}[x_0,\dots,x_{N-1}]$, typed `ProofDAG`, $S_N$ quotient compression, matched nulls (Suite B).
  - `verge/reverse_math.py` — Proof-term minimisation, countermodel verification, `DI-1` guard (Suite C).
  - `verge/lean_axiom_auditor.py` — Live Lean `4.36.0` kernel metaprogram auditing axioms, dead hypotheses, and EF proof-DAG reuse across arbitrary Lake libraries.
- `tests/` — Zero-shared-code independent exact-$\mathbb{Q}$ verifier (`test_verge_independent.py`) and live Lean `M9` + adversarial fixture test suite (`test_lean_axiom_auditor.py`).
- `docs/PREREGISTRATION.md` — Full five-layer retrodictive architecture (`M1–M16`), bedrock walls, stop-sign proof, and destructive-interference gates (`DI-1..DI-4`).
- `docs/ARCHITECTURE.md` — Exact operator contracts, verification boundaries, and extension points.

## Reproducing Every Result

```bash
# 1. Build VergeCore sequentially, check 65/65 literal [] axioms, and run fresh kernel verification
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

# 4. Run live Lean 4 M9 auditor on VergeCore and adversarial planted fixtures
LEAN_NUM_THREADS=1 python3 -I -B tests/test_lean_axiom_auditor.py

# 5. Audit any external Lean 4 Lake library sequentially
LEAN_NUM_THREADS=1 python3 -B -m verge.lean_axiom_auditor --project lean --module VergeCore
```

## Honest Boundaries

The Stage-1 suites (`M13`, `M3+M2+M16`, `M9+DI-1`) establish exact constructive witnesses on rational quadratic pencils, symmetric polynomial families, and equational proof terms — not general undecidable theorem discovery over arbitrary first-order theories. Likewise, `verge/lean_axiom_auditor.py` detects provably unused top-level hypotheses and exact kernel axiom footprints on compiled `.olean` libraries; automated tactic synthesis that rewrites proof bodies to strip transitively redundant deep axioms remains future work beyond the current boundary.

## Licence

Apache-2.0. See [LICENSE](LICENSE).
