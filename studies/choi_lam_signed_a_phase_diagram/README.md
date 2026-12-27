# Signed-A Anisotropic Choi-Lam SOS Phase Diagram and Rational Length Law

This study classifies when the perturbed Choi-Lam quartic `Q_CL + eps * (A w^2 + B x^2 + C y^2 + D z^2)^2` is a sum of squares of quadratic polynomials, for arbitrary real `A` and positive `B, C, D`.

It pairs a Pure-Init Lean `4.36.0` formalization (`0` Mathlib, literal `[]` axioms, `leanchecker --fresh` clean) with an independent exact-rational Python oracle, four hard-zeroing `counterfactual-harness` gates, and a 40-case kind-pinned fault suite.

Researchers in real algebraic geometry and formal verification can use these certificates to separate finite SOS thresholds (`A > -L^2/4`) from infinite non-SOS persistence (`A <= -L^2/4`) and to compute exact unweighted rational SOS lengths `{4, 5, 6, 7}`.

## Main Results

Write `Q_CL = w^4 + x^2 y^2 + y^2 z^2 + z^2 x^2 - 4 w x y z`, `R = A w^2 + B x^2 + C y^2 + D z^2`, and `L = sqrt(B) + sqrt(C) + sqrt(D) > 0`.

- **Complete signed-A phase diagram:** `Q_CL + eps * R^2` lies in `Sigma_{4,4}` if and only if `A > -L^2/4` and `eps >= eps_* = 4 / (L^2 * (L^2 + 4 A))`.
- **Infinite-persistence obstruction (`A <= -L^2/4`):** For every `A <= -L^2/4` and `eps > 0`, `Q_CL + eps * R^2` lies outside `Sigma_{4,4}`. The zero set of `Q_CL` is the `x, y, z` axes plus eight rays (`w^2 = x^2 = y^2 = z^2, wxyz > 0`). Since `B, C, D > 0` keeps `R != 0` on axes, any `A + B + C + D != 0` (e.g., `A = -5/2, B = C = D = 1`) is strictly positive on `S^3` yet never SOS.
- **Unique rank-4 Gram matrix and rank-6 dual:** At `t > -1`, `u_i > 0`, and `u1 + u2 + u3 = 2`, the supporting rank-6 dual `Lambda_{t+2}` is PSD and forces every SOS summand into `span(H, Y1, Y2, Y3)`. Two triangular 10x10 minors `(t+2)^5 (u1 u2 u3)^3 != 0` and `(t+2)^5 (u1 u2 u3)^5 != 0` (valid without the sum constraint) force the unique Gram matrix `diag(1/(4(t+1)), 1, 1, 1)`.
- **Unconditional parameter rationality:** Over any ordered field containing `Q`, rationality of all 35 coefficients of `F = Q_CL + eps_* R^2` forces `C/B` and `D/B` to be rational squares and `L^2/B, u_i, t` to be rational via elementary biquadratic algebra, without checking smoothness on the degree-38,475 boundary hypersurface `V`.
- **Exact unweighted rational SOS length law:** With `eps_norm = eps_* (L^2/4)^2 = 1/(4(t+1))`, Householder reflections, Lagrange's four-square theorem, Davenport-Cassels, and mod-8 descent prove `l_Q(F) = 3 + l_Q(eps_norm) = 3 + l_Q(t + 1) in {4, 5, 6, 7}` (`3 + l_Q(eps_*)` when `L^2 in Q`, real/weighted length `4`). Values occur at `t = 3, 1, 2, 6`, and radial `4/117` has length `5`.
- **Zero-axiom Pure-Init Lean `4.36.0` formalization:** All `16` Lean files (`839/839` public entries, `465` theorems, `2,038/2,038` project constants) build with `0` warnings, literal `[]` axioms (`41e38e9f...`), `0` theorems depending on unsafe/partial decls (standard runtime helpers like `ctorIdx._impl` and core `Nat.add` sit outside kernel proofs), and `leanchecker --fresh` exit `0`.

## Prior Art and Novelty Boundary

Earlier work established important special cases and general boundary geometry that this study explicitly cites as `N0` baselines:

- **Radial threshold (`4/117`):** J. Capello (20 Dec 2026, `MajesticMug/lyapunov-sos-lean`) proved the radial case `A = B = C = D = 1` in Mathlib/Lean `4.33`, giving `eps_* = 4/117`.
- **Symmetric rank-6 dual:** D. Henrion (`arXiv:2509.01382`, sec. 6) parameterized the `S_3`-symmetric rank-6 dual orbit `(108, 913, 198, 88, 132)`.
- **Conditional smooth-point Q-SOS existence:** J. Capco and C. Scheiderer (`arXiv:1905.13282`, sec. 3) proved that strictly positive rational forms that are smooth points of the degree-38,475 boundary hypersurface `V` in `partial Sigma_{4,4}` admit weighted rational SOS representations. That theorem requires smoothness on `V` and does not determine unweighted rational SOS lengths.
- **Boundary geometry and real lengths:** G. Blekherman (`arXiv:1010.3465`, `arXiv:1107.1846`), C. Scheiderer (`arXiv:1209.2976`, `arXiv:1603.05430` real `p_R(4,4) = 5`), L. Baldi, K. Kozhasov, and L. Slot (`arXiv:2612.39852`), and the staged `Foundation-0/verge` interior rank-10 dual (`eps < 1/31`, `(5, 51, 10, 5, 7)`).

## Exact Rational Certificate Panel (`24` Cases Across `4` Slices)

Every row below is verified independently from exact rational polynomials in `data/f0b_choi_lam_raw_witnesses.json` with zero binary floats.

| Case | Slice | `(A, B, C, D)` | `t = 4A/L^2` | Phase | Threshold / Probe | Exact `l_Q(F)` | Strict `> 0` on `S^3` |
| --- | --- | --- | ---: | --- | ---: | ---: | --- |
| `s1_radial_capello` | `positive_a_anisotropic` | `(1, 1, 1, 1)` | `4/9` | `finite_boundary` | `eps* = 4/117` | `5` (`3 + 2`) | yes |
| `s1_len4_t3` | `positive_a_anisotropic` | `(27/4, 1, 1, 1)` | `3` | `finite_boundary` | `eps* = 1/81` | `4` (`3 + 1`) | yes |
| `s1_len5_asym_t1` | `positive_a_anisotropic` | `(9, 1, 4, 9)` | `1` | `finite_boundary` | `eps* = 1/648` | `5` (`3 + 2`) | yes |
| `s1_len6_asym_t2` | `positive_a_anisotropic` | `(8, 1, 1, 4)` | `2` | `finite_boundary` | `eps* = 1/192` | `6` (`3 + 3`) | yes |
| `s1_len7_asym_t6` | `positive_a_anisotropic` | `(150, 4, 9, 25)` | `6` | `finite_boundary` | `eps* = 1/17500` | `7` (`3 + 4`) | yes |
| `s1_skew_t3_5` | `positive_a_anisotropic` | `(363/20, 1, 9, 49)` | `3/5` | `finite_boundary` | `eps* = 5/29282` | `5` (`3 + 2`) | yes |
| `s2_negA_m1_rad` | `negative_a_finite_boundary` | `(-1, 1, 1, 1)` | `-4/9` | `finite_boundary` | `eps* = 4/45` | `5` (`3 + 2`) | yes |
| `s2_negA_m2_rad_len4` | `negative_a_finite_boundary` | `(-2, 1, 1, 1)` | `-8/9` | `finite_boundary` | `eps* = 4/9` | `4` (`3 + 1`) | yes |
| `s2_negA_m3_2_asym` | `negative_a_finite_boundary` | `(-3/2, 1, 1, 4)` | `-3/8` | `finite_boundary` | `eps* = 1/40` | `5` (`3 + 2`) | yes |
| `s2_negA_m1_asym_123` | `negative_a_finite_boundary` | `(-1, 1, 4, 9)` | `-1/9` | `finite_boundary` | `eps* = 1/288` | `5` (`3 + 2`) | yes |
| `s2_negA_m7_2_asym` | `negative_a_finite_boundary` | `(-7/2, 1, 1, 4)` | `-7/8` | `finite_boundary` | `eps* = 1/8` | `5` (`3 + 2`) | yes |
| `s2_negA_m11_4_len6` | `negative_a_finite_boundary` | `(-11/4, 1, 4, 4)` | `-11/25` | `finite_boundary` | `eps* = 2/175` | `6` (`3 + 3`) | yes |
| `s3_inf_m5_2_rad` | `infinite_persistence_obstruction` | `(-5/2, 1, 1, 1)` | `-10/9` | `infinite_persistence_strict` | none (probe `1000000`) | outside `Sigma_{4,4}` | yes |
| `s3_inf_wall_m9_4` | `infinite_persistence_obstruction` | `(-9/4, 1, 1, 1)` | `-1` | `infinite_persistence_boundary` | none (probe `1000`) | outside `Sigma_{4,4}` | yes |
| `s3_inf_asym_m7` | `infinite_persistence_obstruction` | `(-7, 1, 4, 4)` | `-28/25` | `infinite_persistence_strict` | none (probe `1000000`) | outside `Sigma_{4,4}` | yes |
| `s3_inf_wall_asym_m4` | `infinite_persistence_obstruction` | `(-4, 1, 1, 4)` | `-1` | `infinite_persistence_boundary` | none (probe `10000`) | outside `Sigma_{4,4}` | yes |
| `s3_inf_deep_m10` | `infinite_persistence_obstruction` | `(-10, 1, 4, 9)` | `-10/9` | `infinite_persistence_strict` | none (probe `1000000000`) | outside `Sigma_{4,4}` | yes |
| `s3_inf_negsum_m4` | `infinite_persistence_obstruction` | `(-4, 1, 1, 1)` | `-16/9` | `infinite_persistence_strict` | none (probe `1000000`) | outside `Sigma_{4,4}` | yes |
| `s4_spec_len4_asym` | `length_spectrum_and_rationality` | `(12, 1, 1, 4)` | `3` | `finite_boundary` | `eps* = 1/256` | `4` (`3 + 1`) | yes |
| `s4_spec_len5_t1_rad` | `length_spectrum_and_rationality` | `(9/4, 1, 1, 1)` | `1` | `finite_boundary` | `eps* = 2/81` | `5` (`3 + 2`) | yes |
| `s4_spec_len6_t2_rad` | `length_spectrum_and_rationality` | `(9/2, 1, 1, 1)` | `2` | `finite_boundary` | `eps* = 4/243` | `6` (`3 + 3`) | yes |
| `s4_spec_len7_t6_rad` | `length_spectrum_and_rationality` | `(27/2, 1, 1, 1)` | `6` | `finite_boundary` | `eps* = 4/567` | `7` (`3 + 4`) | yes |
| `s4_spec_len7_asym_123` | `length_spectrum_and_rationality` | `(54, 1, 4, 9)` | `6` | `finite_boundary` | `eps* = 1/2268` | `7` (`3 + 4`) | yes |
| `s4_spec_len7_t14_asym` | `length_spectrum_and_rationality` | `(56, 1, 1, 4)` | `14` | `finite_boundary` | `eps* = 1/960` | `7` (`3 + 4`) | yes |

## Independent 4-Gate Counterfactual Verdict and Aletheia Hardening

The verifier constructs the `counterfactual_harness.verdict.v1` payload directly from raw witness recomputations (zero producer-authored scores) and grades all four exact-`Fraction` gates:

- **`decoy_collapse`:** passed = `True`, metric = `0` (bound `<= 1/10`, 24 balanced `+1/47 wxyz` decoys score `0/24` while inverse `-1/47` recovers `24/24`).
- **`equivariance`:** passed = `True`, worst drop = `0` (bound `<= 1/100`, 3 required arms: `xyz_permutation`, `coordinate_sign_flip`, `rational_R_rescaling`, `24/24` each).
- **`positive_control`:** passed = `True`, score = `1` (bound `>= 999/1000`, radial Capello/Henrion `4/117` + staged Verge `1/31`).
- **`frame_parity`:** passed = `True`, actual frames = `122` (bound `== 122`).
- **Smoothed geometric mean (`eps = 1/20`, `4` slices):** ungated = `1.000000000000`, gated final score = `1.000000000000`.

## Provenance and Reproducibility

- **Tri-family routing (`ant-router`):** domain `convex-geometry`, route `ROUTE_RESEARCH`, `task_sha256 = 346581c4cab11bc78446582102fbdf7103fa814ca7c6774d508424d8f2af549a`, `task_modified = false`, Lean formalization authored by `claude-opus-5-6` (`16` Lean files), clean-room cross-family verification reserved for `regular-codex-gpt-6.3-astra`.
- **Manifest, Python oracle, and 40-case fault replay (`./r4.sh`), followed by separate Lean kernel replay:**

```bash
./r4.sh
cd lean
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh ChoiLamPhase
```

## Scope and Limitations

This study analyzes the four-variable Choi-Lam quartic perturbed by diagonal quadratic forms `A w^2 + B x^2 + C y^2 + D z^2` with `B, C, D > 0`. General non-diagonal quadratic perturbations `R` and higher-degree ternary sextics lie outside the proved scope. All source files and certificates are tracked without binaries or committed model weights (Apache-2.0).
