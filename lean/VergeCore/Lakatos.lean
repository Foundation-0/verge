/-
  VergeCore.Lakatos — M13 Executable Lakatos Sharp Threshold Duality

  Proves the exact sharp PSD threshold dichotomy for the 3x3 Schur pencil
  Q_Schur(p/q; x, y, z) at alpha* = 9/2, including SOS certification above
  the boundary, primitive ray refutation `(2, 5, 4)` strictly below it, and
  Rayleigh cut tightening monotonicity / no-overshoot.
-/

import VergeCore.SignedArith

namespace VergeCore

/-- Canonical 6-monomial quadratic form basis over `(x, y, z)`. -/
def qForm3 (cxx cyy czz cxy cyz cxz x y z : Z) : Z :=
  Z.add
    (Z.add
      (Z.add (Z.mul cxx (Z.sq x)) (Z.mul cyy (Z.sq y)))
      (Z.add (Z.mul czz (Z.sq z)) (Z.mul cxy (Z.mul x y))))
    (Z.add (Z.mul cyz (Z.mul y z)) (Z.mul cxz (Z.mul x z)))

theorem qForm3_congr {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 x y z : Z}
    (h1 : Z.eq a1 b1) (h2 : Z.eq a2 b2) (h3 : Z.eq a3 b3)
    (h4 : Z.eq a4 b4) (h5 : Z.eq a5 b5) (h6 : Z.eq a6 b6) :
    Z.eq (qForm3 a1 a2 a3 a4 a5 a6 x y z) (qForm3 b1 b2 b3 b4 b5 b6 x y z) :=
  Z.eq_add
    (Z.eq_add
      (Z.eq_add (Z.eq_mul_right _ h1) (Z.eq_mul_right _ h2))
      (Z.eq_add (Z.eq_mul_right _ h3) (Z.eq_mul_right _ h4)))
    (Z.eq_add (Z.eq_mul_right _ h5) (Z.eq_mul_right _ h6))

theorem qForm3_add (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 x y z : Z) :
    Z.eq
      (Z.add (qForm3 a1 a2 a3 a4 a5 a6 x y z) (qForm3 b1 b2 b3 b4 b5 b6 x y z))
      (qForm3 (Z.add a1 b1) (Z.add a2 b2) (Z.add a3 b3)
              (Z.add a4 b4) (Z.add a5 b5) (Z.add a6 b6) x y z) := by
  unfold qForm3
  have sTop := Z.add4_swap
    (Z.add (Z.add (Z.mul a1 (Z.sq x)) (Z.mul a2 (Z.sq y)))
           (Z.add (Z.mul a3 (Z.sq z)) (Z.mul a4 (Z.mul x y))))
    (Z.add (Z.mul a5 (Z.mul y z)) (Z.mul a6 (Z.mul x z)))
    (Z.add (Z.add (Z.mul b1 (Z.sq x)) (Z.mul b2 (Z.sq y)))
           (Z.add (Z.mul b3 (Z.sq z)) (Z.mul b4 (Z.mul x y))))
    (Z.add (Z.mul b5 (Z.mul y z)) (Z.mul b6 (Z.mul x z)))
  have sL1 := Z.add4_swap
    (Z.add (Z.mul a1 (Z.sq x)) (Z.mul a2 (Z.sq y)))
    (Z.add (Z.mul a3 (Z.sq z)) (Z.mul a4 (Z.mul x y)))
    (Z.add (Z.mul b1 (Z.sq x)) (Z.mul b2 (Z.sq y)))
    (Z.add (Z.mul b3 (Z.sq z)) (Z.mul b4 (Z.mul x y)))
  have s12 := Z.eq_trans
    (Z.add4_swap (Z.mul a1 (Z.sq x)) (Z.mul a2 (Z.sq y)) (Z.mul b1 (Z.sq x)) (Z.mul b2 (Z.sq y)))
    (Z.eq_add (Z.eq_symm (Z.add_mul a1 b1 (Z.sq x))) (Z.eq_symm (Z.add_mul a2 b2 (Z.sq y))))
  have s34 := Z.eq_trans
    (Z.add4_swap (Z.mul a3 (Z.sq z)) (Z.mul a4 (Z.mul x y)) (Z.mul b3 (Z.sq z)) (Z.mul b4 (Z.mul x y)))
    (Z.eq_add (Z.eq_symm (Z.add_mul a3 b3 (Z.sq z))) (Z.eq_symm (Z.add_mul a4 b4 (Z.mul x y))))
  have s56 := Z.eq_trans
    (Z.add4_swap (Z.mul a5 (Z.mul y z)) (Z.mul a6 (Z.mul x z)) (Z.mul b5 (Z.mul y z)) (Z.mul b6 (Z.mul x z)))
    (Z.eq_add (Z.eq_symm (Z.add_mul a5 b5 (Z.mul y z))) (Z.eq_symm (Z.add_mul a6 b6 (Z.mul x z))))
  exact Z.eq_trans sTop (Z.eq_add (Z.eq_trans sL1 (Z.eq_add s12 s34)) s56)

theorem qForm3_scale (k a1 a2 a3 a4 a5 a6 x y z : Z) :
    Z.eq
      (Z.mul k (qForm3 a1 a2 a3 a4 a5 a6 x y z))
      (qForm3 (Z.mul k a1) (Z.mul k a2) (Z.mul k a3)
              (Z.mul k a4) (Z.mul k a5) (Z.mul k a6) x y z) := by
  unfold qForm3
  have m1 := Z.mul_add k
    (Z.add (Z.add (Z.mul a1 (Z.sq x)) (Z.mul a2 (Z.sq y)))
           (Z.add (Z.mul a3 (Z.sq z)) (Z.mul a4 (Z.mul x y))))
    (Z.add (Z.mul a5 (Z.mul y z)) (Z.mul a6 (Z.mul x z)))
  have mL := Z.mul_add k
    (Z.add (Z.mul a1 (Z.sq x)) (Z.mul a2 (Z.sq y)))
    (Z.add (Z.mul a3 (Z.sq z)) (Z.mul a4 (Z.mul x y)))
  have m12 := Z.eq_trans
    (Z.mul_add k (Z.mul a1 (Z.sq x)) (Z.mul a2 (Z.sq y)))
    (Z.eq_add (Z.eq_symm (Z.mul_assoc k a1 (Z.sq x))) (Z.eq_symm (Z.mul_assoc k a2 (Z.sq y))))
  have m34 := Z.eq_trans
    (Z.mul_add k (Z.mul a3 (Z.sq z)) (Z.mul a4 (Z.mul x y)))
    (Z.eq_add (Z.eq_symm (Z.mul_assoc k a3 (Z.sq z))) (Z.eq_symm (Z.mul_assoc k a4 (Z.mul x y))))
  have m56 := Z.eq_trans
    (Z.mul_add k (Z.mul a5 (Z.mul y z)) (Z.mul a6 (Z.mul x z)))
    (Z.eq_add (Z.eq_symm (Z.mul_assoc k a5 (Z.mul y z))) (Z.eq_symm (Z.mul_assoc k a6 (Z.mul x z))))
  exact Z.eq_trans m1 (Z.eq_add (Z.eq_trans mL (Z.eq_add m12 m34)) m56)

theorem qForm3_lin_sq (a b c x y z : Z) :
    Z.eq
      (Z.sq (Z.add (Z.add (Z.mul a x) (Z.mul b y)) (Z.mul c z)))
      (qForm3 (Z.sq a) (Z.sq b) (Z.sq c)
              (Z.mul (Z.ofNat 2) (Z.mul a b))
              (Z.mul (Z.ofNat 2) (Z.mul b c))
              (Z.mul (Z.ofNat 2) (Z.mul a c)) x y z) := by
  let u := Z.mul a x
  let v := Z.mul b y
  let w := Z.mul c z
  have h_sum2 (r s : Z) :
      Z.eq (Z.sq (Z.add r s)) (Z.add (Z.add (Z.sq r) (Z.sq s)) (Z.mul (Z.ofNat 2) (Z.mul r s))) := by
    unfold Z.sq
    have e1 := Z.add_mul r s (Z.add r s)
    have e2 := Z.eq_add (Z.mul_add r r s) (Z.mul_add s r s)
    have eSwap :
        Z.eq (Z.add (Z.add (Z.mul r r) (Z.mul r s)) (Z.add (Z.mul s r) (Z.mul s s)))
             (Z.add (Z.add (Z.mul r r) (Z.mul s s)) (Z.add (Z.mul r s) (Z.mul s r))) := by
      have p1 := Z.eq_add (Z.eq_refl (Z.add (Z.mul r r) (Z.mul r s)))
                          (Z.add_comm (Z.mul s r) (Z.mul s s))
      have p2 := Z.add4_swap (Z.mul r r) (Z.mul r s) (Z.mul s s) (Z.mul s r)
      exact Z.eq_trans p1 p2
    have e4 := Z.eq_add (Z.eq_refl (Z.add (Z.mul r r) (Z.mul s s)))
      (Z.eq_trans (Z.eq_add (Z.eq_refl (Z.mul r s)) (Z.mul_comm s r))
                  (Z.add_self_eq_two_mul (Z.mul r s)))
    exact Z.eq_trans e1 (Z.eq_trans e2 (Z.eq_trans eSwap e4))
  have step1 := h_sum2 (Z.add u v) w
  have step2 := Z.eq_add
    (Z.eq_add (h_sum2 u v) (Z.eq_refl (Z.sq w)))
    (Z.eq_trans (Z.eq_mul_left (Z.ofNat 2) (Z.add_mul u v w))
                (Z.mul_add (Z.ofNat 2) (Z.mul u w) (Z.mul v w)))
  have hReL :
      Z.eq (Z.add (Z.add (Z.add (Z.sq u) (Z.sq v)) (Z.mul (Z.ofNat 2) (Z.mul u v))) (Z.sq w))
           (Z.add (Z.add (Z.sq u) (Z.sq v)) (Z.add (Z.sq w) (Z.mul (Z.ofNat 2) (Z.mul u v)))) :=
    Z.eq_trans
      (Z.add_assoc (Z.add (Z.sq u) (Z.sq v)) (Z.mul (Z.ofNat 2) (Z.mul u v)) (Z.sq w))
      (Z.eq_add (Z.eq_refl _) (Z.add_comm (Z.mul (Z.ofNat 2) (Z.mul u v)) (Z.sq w)))
  have hReR :
      Z.eq (Z.add (Z.mul (Z.ofNat 2) (Z.mul u w)) (Z.mul (Z.ofNat 2) (Z.mul v w)))
           (Z.add (Z.mul (Z.ofNat 2) (Z.mul v w)) (Z.mul (Z.ofNat 2) (Z.mul u w))) :=
    Z.add_comm _ _
  have hExpand := Z.eq_trans step1 (Z.eq_trans step2 (Z.eq_add hReL hReR))
  have hu2 : Z.eq (Z.sq u) (Z.mul (Z.sq a) (Z.sq x)) := Z.mul_four_swap a x a x
  have hv2 : Z.eq (Z.sq v) (Z.mul (Z.sq b) (Z.sq y)) := Z.mul_four_swap b y b y
  have hw2 : Z.eq (Z.sq w) (Z.mul (Z.sq c) (Z.sq z)) := Z.mul_four_swap c z c z
  have huv : Z.eq (Z.mul (Z.ofNat 2) (Z.mul u v)) (Z.mul (Z.mul (Z.ofNat 2) (Z.mul a b)) (Z.mul x y)) :=
    Z.eq_trans (Z.eq_mul_left (Z.ofNat 2) (Z.mul_four_swap a x b y))
               (Z.eq_symm (Z.mul_assoc (Z.ofNat 2) (Z.mul a b) (Z.mul x y)))
  have hvw : Z.eq (Z.mul (Z.ofNat 2) (Z.mul v w)) (Z.mul (Z.mul (Z.ofNat 2) (Z.mul b c)) (Z.mul y z)) :=
    Z.eq_trans (Z.eq_mul_left (Z.ofNat 2) (Z.mul_four_swap b y c z))
               (Z.eq_symm (Z.mul_assoc (Z.ofNat 2) (Z.mul b c) (Z.mul y z)))
  have huw : Z.eq (Z.mul (Z.ofNat 2) (Z.mul u w)) (Z.mul (Z.mul (Z.ofNat 2) (Z.mul a c)) (Z.mul x z)) :=
    Z.eq_trans (Z.eq_mul_left (Z.ofNat 2) (Z.mul_four_swap a x c z))
               (Z.eq_symm (Z.mul_assoc (Z.ofNat 2) (Z.mul a c) (Z.mul x z)))
  unfold qForm3
  exact Z.eq_trans hExpand (Z.eq_add (Z.eq_add (Z.eq_add hu2 hv2) (Z.eq_add hw2 huv)) (Z.eq_add hvw huw))

/--
  Denominator-cleared `2 * q * Q_Schur(p/q; x, y, z)`:
    `2 p x^2 + 4 q y^2 + 6 q z^2 - 4 q x y - 8 q y z - 4 q x z`.
-/
def qSchurScaled (p q x y z : Z) : Z :=
  qForm3
    (Z.mul (Z.ofNat 2) p)
    (Z.mul (Z.ofNat 4) q)
    (Z.mul (Z.ofNat 6) q)
    (Z.mul (Z.negOfNat 4) q)
    (Z.mul (Z.negOfNat 8) q)
    (Z.mul (Z.negOfNat 4) q)
    x y z

/--
  Exact Schur-SOS certificate form of `2 * q * Q_Schur(p/q; x, y, z)`:
    `(2 p - 9 q) x^2 + q (-x + 2 y - 2 z)^2 + 2 q (-2 x + 0 y + z)^2`.
-/
def qSchurSOS (p q x y z : Z) : Z :=
  let c0 := Z.sub (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q)
  let s1 := Z.add (Z.add (Z.mul (Z.negOfNat 1) x) (Z.mul (Z.ofNat 2) y)) (Z.mul (Z.negOfNat 2) z)
  let s2 := Z.add (Z.add (Z.mul (Z.negOfNat 2) x) (Z.mul Z.zero y)) (Z.mul (Z.ofNat 1) z)
  Z.add
    (Z.add (Z.mul c0 (Z.sq x)) (Z.mul q (Z.sq s1)))
    (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq s2))

private theorem qSchur_term0_as_qForm3 (c0 x y z : Z) :
    Z.eq (Z.mul c0 (Z.sq x)) (qForm3 c0 Z.zero Z.zero Z.zero Z.zero Z.zero x y z) := by
  unfold qForm3
  have hz1 := Z.zero_mul (Z.sq y)
  have hz2 := Z.zero_mul (Z.sq z)
  have hz3 := Z.zero_mul (Z.mul x y)
  have hz4 := Z.zero_mul (Z.mul y z)
  have hz5 := Z.zero_mul (Z.mul x z)
  have r12 : Z.eq (Z.add (Z.mul c0 (Z.sq x)) (Z.mul Z.zero (Z.sq y))) (Z.mul c0 (Z.sq x)) :=
    Z.eq_trans (Z.eq_add (Z.eq_refl _) hz1) (Z.add_zero _)
  have r34 : Z.eq (Z.add (Z.mul Z.zero (Z.sq z)) (Z.mul Z.zero (Z.mul x y))) Z.zero :=
    Z.eq_trans (Z.eq_add hz2 hz3) (Z.add_zero Z.zero)
  have r56 : Z.eq (Z.add (Z.mul Z.zero (Z.mul y z)) (Z.mul Z.zero (Z.mul x z))) Z.zero :=
    Z.eq_trans (Z.eq_add hz4 hz5) (Z.add_zero Z.zero)
  have rL : Z.eq (Z.add (Z.add (Z.mul c0 (Z.sq x)) (Z.mul Z.zero (Z.sq y)))
                        (Z.add (Z.mul Z.zero (Z.sq z)) (Z.mul Z.zero (Z.mul x y))))
                 (Z.mul c0 (Z.sq x)) :=
    Z.eq_trans (Z.eq_add r12 r34) (Z.add_zero _)
  exact Z.eq_symm (Z.eq_trans (Z.eq_add rL r56) (Z.add_zero _))

private theorem coeff_mul_add_cancel (p q : Z) :
    Z.eq
      (Z.add
        (Z.add (Z.sub (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q))
               (Z.mul q (Z.sq (Z.negOfNat 1))))
        (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq (Z.negOfNat 2))))
      (Z.mul (Z.ofNat 2) p) := by
  have h1 : Z.eq (Z.sq (Z.negOfNat 1)) (Z.ofNat 1) := rfl
  have h2 : Z.eq (Z.sq (Z.negOfNat 2)) (Z.ofNat 4) := rfl
  have hq1 : Z.eq (Z.mul q (Z.sq (Z.negOfNat 1))) (Z.mul (Z.ofNat 1) q) :=
    Z.eq_trans (Z.eq_mul_left q h1) (Z.mul_comm q (Z.ofNat 1))
  have hq8 : Z.eq (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq (Z.negOfNat 2))) (Z.mul (Z.ofNat 8) q) := by
    have t1 := Z.eq_mul_left (Z.mul (Z.ofNat 2) q) h2
    have t2 := Z.mul_comm (Z.mul (Z.ofNat 2) q) (Z.ofNat 4)
    have t3 := Z.eq_symm (Z.mul_assoc (Z.ofNat 4) (Z.ofNat 2) q)
    have t4 : Z.eq (Z.mul (Z.ofNat 4) (Z.ofNat 2)) (Z.ofNat 8) := rfl
    exact Z.eq_trans t1 (Z.eq_trans t2 (Z.eq_trans t3 (Z.eq_mul_right q t4)))
  have hq9 : Z.eq (Z.add (Z.mul (Z.ofNat 1) q) (Z.mul (Z.ofNat 8) q)) (Z.mul (Z.ofNat 9) q) :=
    Z.eq_symm (Z.add_mul (Z.ofNat 1) (Z.ofNat 8) q)
  let c0 := Z.sub (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q)
  have hstep1 := Z.eq_add (Z.eq_add (Z.eq_refl c0) hq1) hq8
  have hstep2 := Z.add_assoc c0 (Z.mul (Z.ofNat 1) q) (Z.mul (Z.ofNat 8) q)
  have hstep3 := Z.eq_add (Z.eq_refl c0) hq9
  have hstep4 := Z.add_assoc (Z.mul (Z.ofNat 2) p) (Z.neg (Z.mul (Z.ofNat 9) q)) (Z.mul (Z.ofNat 9) q)
  have hstep5 := Z.eq_add (Z.eq_refl (Z.mul (Z.ofNat 2) p))
    (Z.eq_trans (Z.add_comm (Z.neg (Z.mul (Z.ofNat 9) q)) (Z.mul (Z.ofNat 9) q))
                (Z.add_neg_cancel (Z.mul (Z.ofNat 9) q)))
  exact Z.eq_trans hstep1 (Z.eq_trans hstep2 (Z.eq_trans hstep3
    (Z.eq_trans hstep4 (Z.eq_trans hstep5 (Z.add_zero (Z.mul (Z.ofNat 2) p))))))

private theorem coeff_mul_const_z (q : Z) (c d : Z) (h : Z.eq c d) :
    Z.eq (Z.mul q c) (Z.mul d q) :=
  Z.eq_trans (Z.eq_mul_left q h) (Z.mul_comm q d)

/-- Exact algebraic SOS identity for `2 q Q_Schur(p/q; x, y, z)`. -/
theorem lakatos_schur_sos_identity (p q x y z : Z) :
    Z.eq (qSchurScaled p q x y z) (qSchurSOS p q x y z) := by
  apply Z.eq_symm
  unfold qSchurSOS qSchurScaled
  let c0 := Z.sub (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q)
  have ht0 := qSchur_term0_as_qForm3 c0 x y z
  have ht1 := Z.eq_trans
    (Z.eq_mul_left q (qForm3_lin_sq (Z.negOfNat 1) (Z.ofNat 2) (Z.negOfNat 2) x y z))
    (qForm3_scale q _ _ _ _ _ _ x y z)
  have ht2 := Z.eq_trans
    (Z.eq_mul_left (Z.mul (Z.ofNat 2) q) (qForm3_lin_sq (Z.negOfNat 2) Z.zero (Z.ofNat 1) x y z))
    (qForm3_scale (Z.mul (Z.ofNat 2) q) _ _ _ _ _ _ x y z)
  have hsum01 := Z.eq_trans (Z.eq_add ht0 ht1) (qForm3_add _ _ _ _ _ _ _ _ _ _ _ _ x y z)
  have hsum012 := Z.eq_trans (Z.eq_add hsum01 ht2) (qForm3_add _ _ _ _ _ _ _ _ _ _ _ _ x y z)
  have hc1 : Z.eq
      (Z.add (Z.add c0 (Z.mul q (Z.sq (Z.negOfNat 1))))
             (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq (Z.negOfNat 2))))
      (Z.mul (Z.ofNat 2) p) := coeff_mul_add_cancel p q
  have hc2 : Z.eq
      (Z.add (Z.add Z.zero (Z.mul q (Z.sq (Z.ofNat 2))))
             (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq Z.zero)))
      (Z.mul (Z.ofNat 4) q) := by
    have a1 := Z.zero_add (Z.mul q (Z.sq (Z.ofNat 2)))
    have a2 : Z.eq (Z.mul q (Z.sq (Z.ofNat 2))) (Z.mul (Z.ofNat 4) q) :=
      coeff_mul_const_z q _ (Z.ofNat 4) rfl
    have a3 : Z.eq (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq Z.zero)) Z.zero :=
      Z.mul_zero (Z.mul (Z.ofNat 2) q)
    exact Z.eq_trans (Z.eq_add (Z.eq_trans a1 a2) a3) (Z.add_zero _)
  have hc3 : Z.eq
      (Z.add (Z.add Z.zero (Z.mul q (Z.sq (Z.negOfNat 2))))
             (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq (Z.ofNat 1))))
      (Z.mul (Z.ofNat 6) q) := by
    have a1 := Z.eq_trans (Z.zero_add _) (coeff_mul_const_z q _ (Z.ofNat 4) rfl)
    have a2 : Z.eq (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq (Z.ofNat 1))) (Z.mul (Z.ofNat 2) q) :=
      Z.mul_one (Z.mul (Z.ofNat 2) q)
    exact Z.eq_trans (Z.eq_add a1 a2) (Z.eq_symm (Z.add_mul (Z.ofNat 4) (Z.ofNat 2) q))
  have hc4 : Z.eq
      (Z.add (Z.add Z.zero (Z.mul q (Z.mul (Z.ofNat 2) (Z.mul (Z.negOfNat 1) (Z.ofNat 2)))))
             (Z.mul (Z.mul (Z.ofNat 2) q) (Z.mul (Z.ofNat 2) (Z.mul (Z.negOfNat 2) Z.zero))))
      (Z.mul (Z.negOfNat 4) q) := by
    have a1 := Z.eq_trans (Z.zero_add _) (coeff_mul_const_z q _ (Z.negOfNat 4) rfl)
    have a2 : Z.eq (Z.mul (Z.mul (Z.ofNat 2) q) (Z.mul (Z.ofNat 2) (Z.mul (Z.negOfNat 2) Z.zero))) Z.zero :=
      Z.mul_zero (Z.mul (Z.ofNat 2) q)
    exact Z.eq_trans (Z.eq_add a1 a2) (Z.add_zero _)
  have hc5 : Z.eq
      (Z.add (Z.add Z.zero (Z.mul q (Z.mul (Z.ofNat 2) (Z.mul (Z.ofNat 2) (Z.negOfNat 2)))))
             (Z.mul (Z.mul (Z.ofNat 2) q) (Z.mul (Z.ofNat 2) (Z.mul Z.zero (Z.ofNat 1)))))
      (Z.mul (Z.negOfNat 8) q) := by
    have a1 := Z.eq_trans (Z.zero_add _) (coeff_mul_const_z q _ (Z.negOfNat 8) rfl)
    have a2 : Z.eq (Z.mul (Z.mul (Z.ofNat 2) q) (Z.mul (Z.ofNat 2) (Z.mul Z.zero (Z.ofNat 1)))) Z.zero :=
      Z.mul_zero (Z.mul (Z.ofNat 2) q)
    exact Z.eq_trans (Z.eq_add a1 a2) (Z.add_zero _)
  have hc6 : Z.eq
      (Z.add (Z.add Z.zero (Z.mul q (Z.mul (Z.ofNat 2) (Z.mul (Z.negOfNat 1) (Z.negOfNat 2)))))
             (Z.mul (Z.mul (Z.ofNat 2) q) (Z.mul (Z.ofNat 2) (Z.mul (Z.negOfNat 2) (Z.ofNat 1)))))
      (Z.mul (Z.negOfNat 4) q) := by
    have a1 := Z.eq_trans (Z.zero_add _) (coeff_mul_const_z q _ (Z.ofNat 4) rfl)
    have a2 : Z.eq (Z.mul (Z.mul (Z.ofNat 2) q) (Z.mul (Z.ofNat 2) (Z.mul (Z.negOfNat 2) (Z.ofNat 1))))
                   (Z.mul (Z.negOfNat 8) q) := by
      have c8 : Z.eq (Z.mul (Z.ofNat 2) (Z.mul (Z.negOfNat 2) (Z.ofNat 1))) (Z.negOfNat 4) := rfl
      have t1 := Z.eq_mul_left (Z.mul (Z.ofNat 2) q) c8
      have t2 := Z.mul_comm (Z.mul (Z.ofNat 2) q) (Z.negOfNat 4)
      have t3 := Z.eq_symm (Z.mul_assoc (Z.negOfNat 4) (Z.ofNat 2) q)
      have t4 : Z.eq (Z.mul (Z.negOfNat 4) (Z.ofNat 2)) (Z.negOfNat 8) := rfl
      exact Z.eq_trans t1 (Z.eq_trans t2 (Z.eq_trans t3 (Z.eq_mul_right q t4)))
    have hsum48 : Z.eq (Z.add (Z.ofNat 4) (Z.negOfNat 8)) (Z.negOfNat 4) := rfl
    exact Z.eq_trans (Z.eq_add a1 a2)
      (Z.eq_trans (Z.eq_symm (Z.add_mul (Z.ofNat 4) (Z.negOfNat 8) q))
                  (Z.eq_mul_right q hsum48))
  exact Z.eq_trans hsum012 (qForm3_congr hc1 hc2 hc3 hc4 hc5 hc6)

/-- Prove branch: whenever `q >= 0` and `2*p >= 9*q`, `2*q*Q_Schur(p/q; x, y, z) >= 0`. -/
theorem lakatos_schur_psd_of_ge {p q : Z}
    (hq : Z.le Z.zero q) (hge : Z.le (Z.mul (Z.ofNat 9) q) (Z.mul (Z.ofNat 2) p))
    (x y z : Z) :
    Z.le Z.zero (qSchurScaled p q x y z) := by
  have hc0 : Z.le Z.zero (Z.sub (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q)) :=
    Z.sub_nonneg_of_le hge
  have h2q : Z.le Z.zero (Z.mul (Z.ofNat 2) q) :=
    Z.le_mul_nonneg (Nat.zero_le 2) hq
  let s1 := Z.add (Z.add (Z.mul (Z.negOfNat 1) x) (Z.mul (Z.ofNat 2) y)) (Z.mul (Z.negOfNat 2) z)
  let s2 := Z.add (Z.add (Z.mul (Z.negOfNat 2) x) (Z.mul Z.zero y)) (Z.mul (Z.ofNat 1) z)
  have ht0 := Z.le_mul_nonneg hc0 (Z.sq_nonneg x)
  have ht1 := Z.le_mul_nonneg hq (Z.sq_nonneg s1)
  have ht2 := Z.le_mul_nonneg h2q (Z.sq_nonneg s2)
  have hsos : Z.le Z.zero (qSchurSOS p q x y z) :=
    Z.le_add_nonneg (Z.le_add_nonneg ht0 ht1) ht2
  exact Z.le_of_eq_right hsos (Z.eq_symm (lakatos_schur_sos_identity p q x y z))

/-- Refute witness evaluation: on `(2, 5, 4)`, `2*q*Q_Schur` collapses to `4 * (2*p - 9*q)`. -/
theorem lakatos_schur_refute_witness_eval (p q : Z) :
    Z.eq
      (qSchurScaled p q (Z.ofNat 2) (Z.ofNat 5) (Z.ofNat 4))
      (Z.mul (Z.ofNat 4) (Z.sub (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q))) := by
  have hid := lakatos_schur_sos_identity p q (Z.ofNat 2) (Z.ofNat 5) (Z.ofNat 4)
  unfold qSchurSOS at hid
  let c0 := Z.sub (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q)
  have hsq2 : Z.eq (Z.sq (Z.ofNat 2)) (Z.ofNat 4) := rfl
  have hs1zero : Z.eq
      (Z.add (Z.add (Z.mul (Z.negOfNat 1) (Z.ofNat 2)) (Z.mul (Z.ofNat 2) (Z.ofNat 5)))
             (Z.mul (Z.negOfNat 2) (Z.ofNat 4))) Z.zero := rfl
  have hs2zero : Z.eq
      (Z.add (Z.add (Z.mul (Z.negOfNat 2) (Z.ofNat 2)) (Z.mul Z.zero (Z.ofNat 5)))
             (Z.mul (Z.ofNat 1) (Z.ofNat 4))) Z.zero := rfl
  have ht0 : Z.eq (Z.mul c0 (Z.sq (Z.ofNat 2))) (Z.mul (Z.ofNat 4) c0) :=
    Z.eq_trans (Z.eq_mul_left c0 hsq2) (Z.mul_comm c0 (Z.ofNat 4))
  have ht1 : Z.eq (Z.mul q (Z.sq _)) Z.zero :=
    Z.eq_trans (Z.eq_mul_left q (Z.eq_sq hs1zero)) (Z.mul_zero q)
  have ht2 : Z.eq (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq _)) Z.zero :=
    Z.eq_trans (Z.eq_mul_left (Z.mul (Z.ofNat 2) q) (Z.eq_sq hs2zero))
               (Z.mul_zero (Z.mul (Z.ofNat 2) q))
  have hred : Z.eq
      (Z.add (Z.add (Z.mul c0 (Z.sq (Z.ofNat 2))) (Z.mul q (Z.sq _)))
             (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq _)))
      (Z.mul (Z.ofNat 4) c0) :=
    Z.eq_trans (Z.eq_add (Z.eq_trans (Z.eq_add ht0 ht1) (Z.add_zero _)) ht2) (Z.add_zero _)
  exact Z.eq_trans hid hred

/-- Refute branch: whenever `2*p < 9*q`, `(2, 5, 4)` strictly refutes global PSD. -/
theorem lakatos_schur_refute_of_lt {p q : Z}
    (hlt : Z.lt (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q)) :
    Z.lt (qSchurScaled p q (Z.ofNat 2) (Z.ofNat 5) (Z.ofNat 4)) Z.zero := by
  have hsub : Z.lt (Z.sub (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q)) Z.zero :=
    Z.sub_lt_zero_of_lt hlt
  have h4neg : Z.lt (Z.mul (Z.ofNat 4) (Z.sub (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q))) Z.zero :=
    Z.mul_pos_nat_lt_zero (Nat.succ_le_succ (Nat.zero_le 3)) hsub
  exact Z.lt_of_eq_left (lakatos_schur_refute_witness_eval p q) h4neg

/-- Sharp threshold dichotomy at `alpha* = 9/2`. -/
theorem lakatos_schur_sharp_dichotomy {p q : Z} (hq : Z.le Z.zero q) :
    (∀ x y z, Z.le Z.zero (qSchurScaled p q x y z)) ↔
    Z.le (Z.mul (Z.ofNat 9) q) (Z.mul (Z.ofNat 2) p) := by
  constructor
  · intro hall
    cases Z.le_or_lt (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q) with
    | inl hge => exact hge
    | inr hlt =>
      have hneg := lakatos_schur_refute_of_lt hlt
      have hpos := hall (Z.ofNat 2) (Z.ofNat 5) (Z.ofNat 4)
      exact False.elim (Z.not_le_of_lt hneg hpos)
  · intro hge x y z
    exact lakatos_schur_psd_of_ge hq hge x y z

/-- Additive Rayleigh cut extraction: separates `alphaK * vAv` and `alphaStar * vAv` across `-vCv`. -/
theorem lakatos_rayleigh_tighten_no_overshoot {alphaK alphaStar vAv vCv : Z}
    (href : Z.lt (Z.add (Z.mul alphaK vAv) vCv) Z.zero)
    (hpsd : Z.le Z.zero (Z.add (Z.mul alphaStar vAv) vCv)) :
    Z.lt (Z.mul alphaK vAv) (Z.neg vCv) ∧ Z.le (Z.neg vCv) (Z.mul alphaStar vAv) := by
  constructor
  · change ((Z.mul alphaK vAv).p + vCv.p) + 0 < 0 + ((Z.mul alphaK vAv).n + vCv.n) at href
    change (Z.mul alphaK vAv).p + vCv.p < vCv.n + (Z.mul alphaK vAv).n
    rw [Nat.add_zero, Nat.zero_add, Nat.add_comm (Z.mul alphaK vAv).n vCv.n] at href
    exact href
  · change 0 + ((Z.mul alphaStar vAv).n + vCv.n) ≤ ((Z.mul alphaStar vAv).p + vCv.p) + 0 at hpsd
    change vCv.n + (Z.mul alphaStar vAv).n ≤ (Z.mul alphaStar vAv).p + vCv.p
    rw [Nat.zero_add, Nat.add_zero, Nat.add_comm (Z.mul alphaStar vAv).n vCv.n] at hpsd
    exact hpsd

/-- Exact rational Rayleigh cut characterization: `p/q` is refuted by `v` if and only if
    its cross-multiplied numerator `p * vAv` lies strictly below `(-vCv) * q`. -/
theorem lakatos_rayleigh_below_cut_iff (p q vAv vCv : Z) :
    Z.lt (Z.add (Z.mul p vAv) (Z.mul q vCv)) Z.zero ↔
    Z.lt (Z.mul p vAv) (Z.mul (Z.neg vCv) q) := by
  have hneg : Z.eq (Z.neg (Z.mul q vCv)) (Z.mul (Z.neg vCv) q) :=
    Z.eq_trans (Z.eq_neg (Z.mul_comm q vCv)) (Z.eq_symm (Z.mul_neg_left vCv q))
  constructor
  · intro href
    have h1 : Z.lt (Z.mul p vAv) (Z.neg (Z.mul q vCv)) := by
      change ((Z.mul p vAv).p + (Z.mul q vCv).p) + 0 < 0 + ((Z.mul p vAv).n + (Z.mul q vCv).n) at href
      change (Z.mul p vAv).p + (Z.mul q vCv).p < (Z.mul q vCv).n + (Z.mul p vAv).n
      rw [Nat.add_zero, Nat.zero_add, Nat.add_comm (Z.mul p vAv).n (Z.mul q vCv).n] at href
      exact href
    exact Z.lt_of_eq_right h1 hneg
  · intro hcut
    have h1 : Z.lt (Z.mul p vAv) (Z.neg (Z.mul q vCv)) :=
      Z.lt_of_eq_right hcut (Z.eq_symm hneg)
    change (Z.mul p vAv).p + (Z.mul q vCv).p < (Z.mul q vCv).n + (Z.mul p vAv).n at h1
    change ((Z.mul p vAv).p + (Z.mul q vCv).p) + 0 < 0 + ((Z.mul p vAv).n + (Z.mul q vCv).n)
    rw [Nat.add_zero, Nat.zero_add, Nat.add_comm (Z.mul p vAv).n (Z.mul q vCv).n]
    exact h1

/-- Rational Rayleigh cut strict progress and no-overshoot under `0 < vAv`, `0 < qK`, `0 < qStar`:
    proves `pK / qK < (-vCv) / vAv <= pStar / qStar` and cancels `vAv > 0` to establish
    strict rational progress `pK * qStar < pStar * qK`. -/
theorem lakatos_rayleigh_rational_cut_strict_progress {pK qK pStar qStar vAv vCv : Z}
    (hqK : Z.lt Z.zero qK)
    (hqStar : Z.lt Z.zero qStar)
    (hvAv : Z.lt Z.zero vAv)
    (href : Z.lt (Z.add (Z.mul pK vAv) (Z.mul qK vCv)) Z.zero)
    (hpsd : Z.le Z.zero (Z.add (Z.mul pStar vAv) (Z.mul qStar vCv))) :
    Z.lt (Z.mul pK vAv) (Z.mul (Z.neg vCv) qK) ∧
    Z.le (Z.mul (Z.neg vCv) qStar) (Z.mul pStar vAv) ∧
    Z.lt (Z.mul pK qStar) (Z.mul pStar qK) := by
  have hlow : Z.lt (Z.mul pK vAv) (Z.mul (Z.neg vCv) qK) :=
    (lakatos_rayleigh_below_cut_iff pK qK vAv vCv).mp href
  have hnegStar : Z.eq (Z.mul (Z.neg vCv) qStar) (Z.neg (Z.mul qStar vCv)) :=
    Z.eq_trans (Z.mul_neg_left vCv qStar) (Z.eq_neg (Z.mul_comm vCv qStar))
  have hhigh0 : Z.le (Z.neg (Z.mul qStar vCv)) (Z.mul pStar vAv) := by
    change 0 + ((Z.mul pStar vAv).n + (Z.mul qStar vCv).n) ≤
           ((Z.mul pStar vAv).p + (Z.mul qStar vCv).p) + 0 at hpsd
    change (Z.mul qStar vCv).n + (Z.mul pStar vAv).n ≤
           (Z.mul pStar vAv).p + (Z.mul qStar vCv).p
    rw [Nat.zero_add, Nat.add_zero, Nat.add_comm (Z.mul pStar vAv).n (Z.mul qStar vCv).n] at hpsd
    exact hpsd
  have hhigh : Z.le (Z.mul (Z.neg vCv) qStar) (Z.mul pStar vAv) :=
    Z.le_of_eq_left hnegStar hhigh0
  have hm1 : Z.lt (Z.mul (Z.mul pK vAv) qStar) (Z.mul (Z.mul (Z.neg vCv) qK) qStar) :=
    Z.lt_mul_pos_right hqStar hlow
  have hm2 : Z.le (Z.mul (Z.mul (Z.neg vCv) qStar) qK) (Z.mul (Z.mul pStar vAv) qK) :=
    Z.le_mul_nonneg_right (Z.le_of_lt hqK) hhigh
  have hmidSwap : Z.eq (Z.mul (Z.mul (Z.neg vCv) qK) qStar) (Z.mul (Z.mul (Z.neg vCv) qStar) qK) := by
    have s1 := Z.mul_assoc (Z.neg vCv) qK qStar
    have s2 := Z.eq_mul_left (Z.neg vCv) (Z.mul_comm qK qStar)
    have s3 := Z.eq_symm (Z.mul_assoc (Z.neg vCv) qStar qK)
    exact Z.eq_trans s1 (Z.eq_trans s2 s3)
  have hchain : Z.lt (Z.mul (Z.mul pK vAv) qStar) (Z.mul (Z.mul pStar vAv) qK) :=
    Z.lt_of_lt_of_le (Z.lt_of_eq_right hm1 hmidSwap) hm2
  have hlhs : Z.eq (Z.mul (Z.mul pK qStar) vAv) (Z.mul (Z.mul pK vAv) qStar) := by
    have s1 := Z.mul_assoc pK qStar vAv
    have s2 := Z.eq_mul_left pK (Z.mul_comm qStar vAv)
    have s3 := Z.eq_symm (Z.mul_assoc pK vAv qStar)
    exact Z.eq_trans s1 (Z.eq_trans s2 s3)
  have hrhs : Z.eq (Z.mul (Z.mul pStar vAv) qK) (Z.mul (Z.mul pStar qK) vAv) := by
    have s1 := Z.mul_assoc pStar vAv qK
    have s2 := Z.eq_mul_left pStar (Z.mul_comm vAv qK)
    have s3 := Z.eq_symm (Z.mul_assoc pStar qK vAv)
    exact Z.eq_trans s1 (Z.eq_trans s2 s3)
  have hscaled : Z.lt (Z.mul (Z.mul pK qStar) vAv) (Z.mul (Z.mul pStar qK) vAv) :=
    Z.lt_of_eq_left hlhs (Z.lt_of_eq_right hchain hrhs)
  exact ⟨hlow, hhigh, Z.lt_of_mul_pos_right hvAv hscaled⟩

end VergeCore
