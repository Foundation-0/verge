# Task Specification: Signed-A Anisotropic Choi-Lam SOS Phase Diagram & Automatic-Rationality Length Law (Pure-Init Lean v4.36.0)

Formalize and prove in Pure-Init Lean 4 (version 4.36.0, zero Mathlib, zero Std, literal empty axiom list `[]`, zero `sorry`, zero `native_decide`, zero warnings under `-DwarningAsError=true`, passing `lake env leanchecker --fresh`) the complete signed-A anisotropic Choi-Lam quartic sum-of-squares phase diagram and rational SOS length theorem:

Let `Q_CL(w, x, y, z) = w^4 + x^2 y^2 + y^2 z^2 + z^2 x^2 - 4 w x y z` be the Choi-Lam quartic, and for real `A` and positive `B, C, D > 0`, set `R(w, x, y, z) = A w^2 + B x^2 + C y^2 + D z^2` and `L = sqrt(B) + sqrt(C) + sqrt(D) > 0`.

## Five Formal Pillars Required (All Literal `[]` Axioms)

1. **Pillar 1 (Anisotropic Primal Identity & Sufficiency):**
   Define exact 35-monomial quartic polynomials (`Quartic4`) and 10-monomial quadratic polynomials (`Quad4`) over an exact zero-axiom rational/field representation (no `Quot`, no `propext`, no `Classical.choice`). For `u1 + u2 + u3 = 2`, `R_t = t w^2 + u1^2 x^2 + u2^2 y^2 + u3^2 z^2`, `H = (t+2) w^2 - u1^2 x^2 - u2^2 y^2 - u3^2 z^2`, `Y1 = u1 w x - y z`, `Y2 = u2 w y - z x`, `Y3 = u3 w z - x y`, prove the exact 35-monomial identity `4(t+1) Q_CL + R_t^2 = H^2 + 4(t+1)(Y1^2 + Y2^2 + Y3^2)`. Deduce that for `t > -1` and `eps >= 1/(4(t+1))`, `Q_CL + eps R_t^2` is a weighted sum of squares (4 squares at `eps = 1/(4(t+1))`, 5 squares for `eps > 1/(4(t+1))`), and link to unnormalized `(A, B, C, D)` with `eps_* = 4/(L^2(L^2 + 4A))`.

2. **Pillar 2 (Free-h Rank-6 Dual & Infinite-Persistence Obstruction):**
   For `u1, u2, u3 > 0`, `u1 + u2 + u3 = 2`, `p = u1 u2 u3`, prove AM-GM `27 p <= 8` (`2 p < 1`). For any `h > 2 p`, define the quartic linear functional `Lambda_h` and prove its exact positive-semidefinite quadratic form decomposition on all 10-variable quadratics `f`:
   `Lambda_h(f^2) = (h/2)(2 c0/h + u1 a1 + u2 a2 + u3 a3)^2 + ((h - 2p)/2)(u1 u2 (a1 - a2)^2 + u2 u3 (a2 - a3)^2 + u3 u1 (a3 - a1)^2) + (1/u1)(c4 + u1 c9)^2 + (1/u2)(c5 + u2 c8)^2 + (1/u3)(c6 + u3 c7)^2 >= 0` (where `ai = ci / ui^2`), with exact kernel `span(H_h, Y1, Y2, Y3)` (rank 6).
   Prove exact pairings `Lambda_h(Q_CL) = -2(h-1)/h` and `Lambda_h(R_t^2) = 2(h+t)^2/h`. Deduce:
   - Exact threshold for `t > -1`: for every `eps < 1/(4(t+1))`, `Q_CL + eps R_t^2` is NOT a sum of squares (using `h = t + 2 > 1 > 2p`).
   - **Infinite-Persistence Obstruction (`t <= -1`, i.e., `A <= -L^2/4`):** for every `eps > 0`, `Q_CL + eps R_t^2` is NOT a sum of squares (using `h = -t > 1` for `t < -1`, and `h = 1 + 1/(2 eps + 1)` for `t = -1`).
   - **Strict Positivity on `R^4 \ {0}`:** prove `Q_CL >= 0` everywhere via the orthant identity, characterize its zeros as the 8 rays `w^2 = x^2 = y^2 = z^2` with `wxyz > 0`, and prove that whenever `A + B + C + D != 0` and `eps > 0` (specifically `A = -5/2, B = C = D = 1`), `Q_CL + eps R^2 > 0` strictly on `R^4 \ {0}` yet lies outside `Sigma_{4,4}` for EVERY `eps > 0`.
   - **Radial Capello/Henrion Corollary (`N0` explicitly attributed):** at `A = B = C = D = 1` (`t = 4/9`, `h = 22/9`), `eps_* = 4/117` and the sphere-lifted degree-4 Lasserre bound is `-4/117 < -1/31`.

3. **Pillar 3 (Exact 10x10 Independence Minor & Unique Rank-4 Gram Matrix):**
   For `t > -1`, `u1, u2, u3 > 0`, `u1 + u2 + u3 = 2`, prove that if `Q_CL + (1/(4(t+1))) R_t^2 = sum_m f_m^2` (over any ordered field), then every `f_m` lies in `span(H, Y1, Y2, Y3)` and the resulting `4x4` symmetric Gram matrix `G = A^T A` is uniquely forced to `diag(1/(4(t+1)), 1, 1, 1)` via exact triangular back-substitution on the 10 quartic monomials (`w^3 x, w^3 y, w^3 z, w^2 x y, w^2 x z, w^2 y z, w^4, y^2 z^2, z^2 x^2, x^2 y^2`) with nonzero diagonal product `(t+2)^5 (u1 u2 u3)^3 != 0` (and verify the `(t+2)^5 (u1 u2 u3)^5` minor on `{w^2 x^2, w^2 y^2, w^2 z^2}`).

4. **Pillar 4 (Automatic Rationality on the Boundary):**
   Over an abstract ordered field `K` equipped with an ordered-field embedding of `Q`, suppose `A, B, C, D in K` with `b, c, d > 0`, `b^2 = B`, `c^2 = C`, `d^2 = D`, `L = b + c + d`, `4A + L^2 > 0`, `eps_* = 4/(L^2(L^2 + 4A))`, and all coefficients of `F = Q_CL + eps_* R^2` lie in the image of `Q`. Prove constructively (using only elementary quadratic/biquadratic field algebra — zero Galois theory, zero Besicovitch) that `C/B, D/B` are rational squares, and `L^2/B, u1, u2, u3, t` all lie in the image of `Q`.

5. **Pillar 5 (Constructive Householder-Witt Rational SOS Length Law):**
   For rational boundary parameters `t > -1`, `u1, u2, u3 > 0`, `u1 + u2 + u3 = 2`:
   - Prove via 3 explicit rational Householder reflections over `Q` that `F = Q_CL + (1/(4(t+1))) R_t^2` is a sum of `k` unweighted rational squares in `Q[w,x,y,z]_2` if and only if `k >= 3` and `t + 1` (equivalently `eps_*`) is a sum of `k - 3` rational squares in `Q`.
   - Prove pure-Init Lagrange's four-square theorem over `Nat` (so every positive rational is a sum of `<= 4` rational squares), establishing `4 <= l_Q(F) <= 7` universally.
   - Prove via elementary 2-adic / mod-4 / mod-8 infinite descent that `t = 3, 1, 2, 6` realize exact unweighted rational SOS lengths `4, 5, 6, 7` respectively, and the radial Capello point (`t = 4/9`, `eps_* = 4/117`) has exact rational SOS length `5`.
