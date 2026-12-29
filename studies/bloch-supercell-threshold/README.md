# Supercell-Aliasing Phase Transition for Mean-One Bloch Dispersion Curves (`Track Z1-B`)

This study proves an exact one-sided supercell-aliasing phase transition for mean-one degree-`d` Bloch dispersion curves `p(q) = 1 + sum_{j=1}^d c_j cos(j q)` screened on finite commensurate supercell grids. It supplies complete algebraic proofs, a pure-`Init` Lean `v4.36.0` library with zero `Classical.choice`, and a zero-float exact Python verification oracle.

The results resolve the continuous Bloch stability screening phenomenon from `Foundation-0/verge` (`K(q) = (cos q - 3/5)^2 - 1/50`, which passes all periods `1..5` yet buckles at period `6`). They quantify the exact gap between single-period screening (`P >= 2 d`), adjacent-pair and cumulative screening (`P >= d + 2`), universal degree-2 blind-spot depths, and critical degree-3 depths at `P = 5`.

## Main Results (`THEOREM_AND_PROOFS.md`)

| Theorem | Statement | Exact Receipt |
|---|---|---|
| **Z1-B.1** | Sharp threshold for `d >= 2`: `Delta(d, {1..P}) < inf` and `Delta(d, {P - 1, P}) < inf` iff `P >= d + 2`, whereas `Delta(d, {P}) < inf` iff `P >= 2 d`. In degree `1`, `{1..P}` and `{P - 1, P}` give `Delta = 0` (`P >= 2`), while odd single `P >= 3` gives `sec(pi / P) - 1` (`Delta(1, {3}) = 1`) | Constructive Lagrange bound on `|S({a, b})| = floor(a/2) + floor(b/2) - floor(gcd(a, b)/2) + 1`, `1,600` two-period checks, `deg1_single_period3_counterexample` |
| **Z1-B.2** | Explicit closed-form mean-zero subcritical blow-up rays for every subcritical regime (`1 <= P <= 2 d - 1` single, `1 <= P <= d + 1` cumulative) | Farey kernel `w_P(q) = sin(phi)(1 - cos(P q))/(2(cos phi - cos q))`, `38` exact group-ring checks (`P = 3..40`), concrete `P = 3` (`-9/8`) & `P = 4` (`-3/2`) witnesses |
| **Z1-B.3** | Universal degree-2 blind-spot depth law `Delta(2, S) = max (x_{i+1} - x_i)^2 / (2(2 x_i x_{i+1} + 1))` on any screen containing `{-1, 0, 1}` | `P = 4`: `1/2`. `{4, 5}`: `(3 + sqrt(5))/16`. `{1..5}`: `5 (sqrt(5) - 2) / 8`. `{1..6}`: `1/8`. `Verge` mean `21/25`, period-6 `-1/84`, min `-1/42` |
| **Z1-B.4** | Exact critical cubic depths at `d = 3, P = 5` via nonnegative cubic Bernstein 3-node duals over `Q(sqrt(5))` | `{1..5}` extremal `2 (2 phi_g t - 1)(t^2 - 1)` (`12918220/10000000 < Delta < 12918221/10000000`, `60` Bernstein coeffs). `{4, 5}` extremal `2 phi_g^2 t (1 - t)(2 t + phi_g)` (`24546704/10000000 < Delta < 24546705/10000000`, `48` Bernstein coeffs), separated by `13/10 < 24/10` |

## Verification Stack

1. **Pure-`Init` Lean `v4.36.0` (`lean/`):** Nine proof modules (`Ring.lean`, `Ordered.lean`, `Scalars.lean`, `Golden.lean`, `Chebyshev.lean`, `QuadratureAndThreshold.lean`, `DegreeTwoExact.lean`, `DegreeThreeExact.lean`, `Models.lean`) plus `BlochSupercell.lean` total `5,238` LOC and `393` authored theorems (`VerifyAxioms.lean` is `430` LOC and the standalone metaprogram `CheckSignatures.lean` is `1,499` LOC).
   - The proof library (`BlochSupercell` and `VerifyAxioms`) has zero `set_option`, zero `macro`, zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero declared axioms, and zero opaques across all `1,677` library constants (`1,407` literally `[]`, `28` `[propext]`, `242` `[propext, Quot.sound]`, `28` compiler-aux). Independent Rust `nanoda_bin` checks all `3,750` proof-library declarations with `0` errors.
   - `CheckSignatures.lean` is a separate `import Lean` audit metaprogram (so its `CoreM` / `ST.Ref` harness transitively references `Classical.choice` outside the proof library). It structurally pins `130` headline theorems, `70` core definitions and instances (including `ratNat`, `ratAdd`, `ratMul`, `ratInv`, `PhiExt.Pos`, `PhiExt.phi`), `11` structures, and all `5` concrete scalar instances (`25` projection locks, `Z1B_CHECK_SIGNATURES_OK=1`). `VerifyAxioms.lean` matches the `400`-line receipt (`310` `[]`, `17` `[propext]`, `73` `[propext, Quot.sound]`) byte-for-byte, and `lake env leanchecker --fresh` exits `0` on `BlochSupercell`, `VerifyAxioms`, and `CheckSignatures`.
2. **Exact Algebraic Python Oracle (`src/verify_z1b_bloch.py`):** Pure standard-library arithmetic over `Q`, `Q(sqrt(5))`, and exact Laurent group rings with zero floats, zero `ast.Div`, zero `ast.Pow`, zero bare `assert`s, exact AST/doc/Lean/vendor/receipt SHA-256 pinning, and `30/30` distinct native production-validator fault tests plus `30/30` paired clean twins. Reproduces `data/z1b_exact_receipts.json` identically across `-I -B`, `-I -O -B`, and `-I -B -W error`.
3. **Vendored Counterfactual Grader (`vendor/counterfactual_harness/`):** All `12/12` files from `Foundation-0/counterfactual-harness` (including `LICENSE` and `py.typed`) are SHA-256 pinned and executed via `-I -B` CLI against `data/z1b_counterfactual_verdict.json` (`frame_parity == 24` distinct balanced frames, `24/24` math-evaluated decoys, `3` representation-level equivariance perturbations, `4` hard-zeroing gates, `9261/8000` scale). Exact grade: `final_score = 1.000000000000`, `all_gates_passed = true` (`data/z1b_counterfactual_grade.json`).

## Reproduce Everything

Run the self-contained cold verification runner from this directory:

```bash
./r4.sh
```

`r4.sh` verifies symlink absence (including bundle-root symlink rejection), clean-lake state, strict bidirectional `SHA256SUMS` manifest integrity before and after execution, zero-`set_option` and zero-`macro` Lean hygiene, 3-mode `-I` Python oracle parity with `30/30` native fault tests, vendored `counterfactual-harness` CLI replay, cold single-threaded Lean `v4.36.0` build, `CheckSignatures.lean`, byte-exact `VerifyAxioms.lean` diff (`400/400`), and `leanchecker --fresh` on `BlochSupercell`, `VerifyAxioms`, and `CheckSignatures`.

## Prior-Art Citations and Scope Boundaries

This study builds on classical baselines: Vaidyanathan and Pal (*IEEE Trans. Signal Processing* 59(2):573-586, 2011, DOI `10.1109/tsp.2010.2089682`) for coprime difference-coarray sampling, Marcinkiewicz-Zygmund equispaced inequalities, Fejer-Riesz nonnegative trigonometric factorization, Landau-Revesz cosine-polynomial bounds, and Turan/Beurling-Selberg extremal trigonometric kernels.

In Lean, the three threshold `iff` theorems assume a `CosModel` structure (strictly decreasing cosine map and root-of-unity orbits). Exact cubic depth formulas assume square roots `r_1, r_2` outside `Q(sqrt(5))`, whereas the root-free theorem proves `Delta(3, {1..5}) <= 13/10 < 24/10 < Delta(3, {4, 5})` directly in `Q(sqrt(5))`.

Rational arithmetic is rebuilt choice-free without proving equivalence to core `Rat`, and benchmark degree-2 screens are proved individually without asserting extremal uniqueness. Section 6 of `THEOREM_AND_PROOFS.md` details each boundary.

## Repository Layout

- `THEOREM_AND_PROOFS.md`: Complete proof text for Theorems Z1-B.1 through Z1-B.4 and scope boundaries.
- `r4.sh`: Cold end-to-end verification script (`SHA256SUMS`).
- `lean/`: Pure-`Init` Lean `v4.36.0` formalization (`BlochSupercell/*.lean`, `BlochSupercell.lean`, `VerifyAxioms.lean`, `CheckSignatures.lean`, `bloch_supercell_axioms_receipt.txt`).
- `src/`: Exact Python oracle (`verify_z1b_bloch.py`).
- `data/`: Frozen receipts (`z1b_exact_receipts.json`, `z1b_counterfactual_verdict.json`, `z1b_counterfactual_grade.json`, `z1b_ant_router_log.json`).
- `vendor/counterfactual_harness/`: Digest-pinned `12/12` files from `Foundation-0/counterfactual-harness`.
