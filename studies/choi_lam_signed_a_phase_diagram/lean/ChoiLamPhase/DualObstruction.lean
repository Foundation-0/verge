import ChoiLamPhase.Primal
/-
Pillar 2: the free-`h` rank-6 dual functional, the exact threshold, the infinite-persistence
obstruction for `t ≤ -1`, and strict positivity.
-/
universe u
set_option genInjectivity false
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 0

namespace ChoiLam

variable {K : Type u} [OField K]
open OField

/-- AM-GM in the exact form needed: `8 - 27 u1 u2 u3` is a nonnegative combination of squares. -/
theorem amgm_identity {u1 u2 u3 : K} (hs : u1 + u2 + u3 = 2) :
    8 - 27 * (u1 * u2 * u3) =
      (u1 - u2) * (u1 - u2) + (u2 - u3) * (u2 - u3) + (u3 - u1) * (u3 - u1) +
      3 * (u1 * ((u2 - u3) * (u2 - u3)) + u2 * ((u3 - u1) * (u3 - u1)) + u3 * ((u1 - u2) * (u1 - u2))) := by
  have h3 := u3_eq hs
  subst h3
  exact ring_eq [u1, u2]

/-- `27 u1 u2 u3 ≤ 8` for positive `u_i` with sum 2. -/
theorem amgm {u1 u2 u3 : K} (h1 : 0 < u1) (h2 : 0 < u2) (h3 : 0 < u3) (hs : u1 + u2 + u3 = 2) :
    27 * (u1 * u2 * u3) ≤ 8 := by
  apply le_of_sub_nonneg
  refine nn_of_eq ?_ (amgm_identity hs)
  exact nn_add (nn_add (nn_add (sq_nn _) (sq_nn _)) (sq_nn _))
    (nn_mul (.inl (lit_pos 3 (Nat.succ_pos 2)))
      (nn_add (nn_add (nn_mul (.inl h1) (sq_nn _)) (nn_mul (.inl h2) (sq_nn _))) (nn_mul (.inl h3) (sq_nn _))))

/-- `2 u1 u2 u3 < 1`. -/
theorem two_p_lt_one {u1 u2 u3 : K} (h1 : 0 < u1) (h2 : 0 < u2) (h3 : 0 < u3) (hs : u1 + u2 + u3 = 2) :
    2 * (u1 * u2 * u3) < 1 := by
  have h := sub_nonneg (amgm h1 h2 h3 hs)
  apply lt_of_sub_pos
  refine pos_of_mul_pos (a := 27) (lit_pos 27 (Nat.succ_pos 26)) ?_
  generalize u1 * u2 * u3 = p at *
  exact pos_of_eq (add_pos_nn (lit_pos 11 (Nat.succ_pos 10)) (nn_mul (.inl two_pos) h)) (ring_eq [p])

/-- The dual functional `Lambda_h` on quartic forms, given by its moments. -/
def Lam (h u1 u2 u3 : K) (F : Quartic4 K) : K :=
  2 / h * F.q4000 + 1 / u1 * F.q2200 + 1 / u2 * F.q2020 + 1 / u3 * F.q2002 +
  u1 * F.q0022 + u2 * F.q0202 + u3 * F.q0220 + F.q1111 +
  (h * (1 / u1) ^ 3 - u2 * u3 * (u2 + u3) * (1 / u1) ^ 2) * F.q0400 +
  (h * (1 / u2) ^ 3 - u3 * u1 * (u3 + u1) * (1 / u2) ^ 2) * F.q0040 +
  (h * (1 / u3) ^ 3 - u1 * u2 * (u1 + u2) * (1 / u3) ^ 2) * F.q0004

theorem Lam_add (h u1 u2 u3 : K) (F G : Quartic4 K) :
    Lam h u1 u2 u3 (F + G) = Lam h u1 u2 u3 F + Lam h u1 u2 u3 G := by
  dsimp only [quad_mul_def, quad_add_def, quad_smul_def, quartic_add_def, quartic_smul_def, Quad4.mul, Quad4.add, Quad4.smul, Quartic4.add, Quartic4.smul, QCL, Rt, Hh, Y1, Y2, Y3, Lam]
  exact ring_eq [h, u1, u2, u3, inv h, inv u1, inv u2, inv u3, F.q4000, F.q2200, F.q2020, F.q2002, F.q1111, F.q0400, F.q0220, F.q0202, F.q0040, F.q0022, F.q0004, G.q4000, G.q2200, G.q2020, G.q2002, G.q1111, G.q0400, G.q0220, G.q0202, G.q0040, G.q0022, G.q0004]

theorem Lam_smul (h u1 u2 u3 c : K) (F : Quartic4 K) :
    Lam h u1 u2 u3 (c • F) = c * Lam h u1 u2 u3 F := by
  dsimp only [quad_mul_def, quad_add_def, quad_smul_def, quartic_add_def, quartic_smul_def, Quad4.mul, Quad4.add, Quad4.smul, Quartic4.add, Quartic4.smul, QCL, Rt, Hh, Y1, Y2, Y3, Lam]
  exact ring_eq [c, h, u1, u2, u3, inv h, inv u1, inv u2, inv u3, F.q4000, F.q2200, F.q2020, F.q2002, F.q1111, F.q0400, F.q0220, F.q0202, F.q0040, F.q0022, F.q0004]

theorem Lam_zero (h u1 u2 u3 : K) : Lam h u1 u2 u3 Quartic4.zero = 0 := by
  dsimp only [Lam, Quartic4.zero]
  exact ring_eq [h, u1, u2, u3, inv h, inv u1, inv u2, inv u3]

theorem inv_sq {a : K} (h : a ≠ 0) : inv (a * a) = inv a * inv a :=
  (inv_unique (lc1 [a, inv a] (a * inv a + 1) (mul_inv' h))).symm

set_option maxHeartbeats 4000000 in
/-- Exact decomposition of `Lambda_h (f^2)` for every quadratic form `f` (all ten coefficients). -/
theorem dual_decomposition {h u1 u2 u3 : K} (hh : 0 < h) (h1 : 0 < u1) (h2 : 0 < u2) (h3 : 0 < u3)
    (hs : u1 + u2 + u3 = 2) (f : Quad4 K) :
    Lam h u1 u2 u3 (f * f) =
      h / 2 * ((2 * f.c0 / h + u1 * (f.c1 / (u1 * u1)) + u2 * (f.c2 / (u2 * u2)) + u3 * (f.c3 / (u3 * u3))) *
        (2 * f.c0 / h + u1 * (f.c1 / (u1 * u1)) + u2 * (f.c2 / (u2 * u2)) + u3 * (f.c3 / (u3 * u3)))) +
      (h - 2 * (u1 * u2 * u3)) / 2 *
        (u1 * u2 * ((f.c1 / (u1 * u1) - f.c2 / (u2 * u2)) * (f.c1 / (u1 * u1) - f.c2 / (u2 * u2))) +
         u2 * u3 * ((f.c2 / (u2 * u2) - f.c3 / (u3 * u3)) * (f.c2 / (u2 * u2) - f.c3 / (u3 * u3))) +
         u3 * u1 * ((f.c3 / (u3 * u3) - f.c1 / (u1 * u1)) * (f.c3 / (u3 * u3) - f.c1 / (u1 * u1)))) +
      1 / u1 * ((f.c4 + u1 * f.c9) * (f.c4 + u1 * f.c9)) +
      1 / u2 * ((f.c5 + u2 * f.c8) * (f.c5 + u2 * f.c8)) +
      1 / u3 * ((f.c6 + u3 * f.c7) * (f.c6 + u3 * f.c7)) := by
  have e1 := mul_inv' (ne_of_pos h1)
  have e2 := mul_inv' (ne_of_pos h2)
  have e3 := mul_inv' (ne_of_pos h3)
  have eh := mul_inv' (ne_of_pos hh)
  have e4 := mul_inv' (ne_of_pos (two_pos (K := K)))
  rw [div_def' f.c1, div_def' f.c2, div_def' f.c3, inv_sq (ne_of_pos h1), inv_sq (ne_of_pos h2),
    inv_sq (ne_of_pos h3)]
  dsimp only [quad_mul_def, quad_add_def, quad_smul_def, quartic_add_def, quartic_smul_def, Quad4.mul, Quad4.add, Quad4.smul, Quartic4.add, Quartic4.smul, QCL, Rt, Hh, Y1, Y2, Y3, Lam]
  refine stepc (inv 2*(-4*f.c0*f.c1*h*inv h*inv u1 - f.c1^2*h*u1*(inv u1)^3 - f.c1^2*h*u2*(inv u1)^3 - f.c1^2*h*u3*(inv u1)^3 + 2*f.c1^2*u1*u2^2*u3*(inv u1)^3 + 2*f.c1^2*u1*u2*u3^2*(inv u1)^3 + 2*f.c1^2*u2^2*u3*(inv u1)^2 + 2*f.c1^2*u2*u3^2*(inv u1)^2 - 4*f.c1*f.c2*u1*u2^2*u3*inv u1*(inv u2)^2 - 4*f.c1*f.c2*u2^2*u3*(inv u2)^2 - 4*f.c1*f.c3*u1*u2*u3^2*inv u1*(inv u3)^2 - 4*f.c1*f.c3*u2*u3^2*(inv u3)^2 - 4*f.c4*f.c9 - 2*f.c9^2*u1)) e1
    (stepc (inv 2*(-4*f.c0*f.c2*h*inv h*inv u2 - 4*f.c1*f.c2*u2*u3*inv u2 - 4*f.c1*f.c2*u3 - f.c2^2*h*u1*(inv u2)^3 - f.c2^2*h*u2*(inv u2)^3 - f.c2^2*h*u3*(inv u2)^3 + 2*f.c2^2*u1^2*u2*u3*(inv u2)^3 + 2*f.c2^2*u1^2*u3*(inv u2)^2 + 2*f.c2^2*u1*u2*u3^2*(inv u2)^3 + 2*f.c2^2*u1*u3^2*(inv u2)^2 - 4*f.c2*f.c3*u1*u2*u3^2*inv u2*(inv u3)^2 - 4*f.c2*f.c3*u1*u3^2*(inv u3)^2 - 4*f.c5*f.c8 - 2*f.c8^2*u2)) e2
    (stepc (inv 2*(-4*f.c0*f.c3*h*inv h*inv u3 - 4*f.c1*f.c3*u2*u3*inv u3 - 4*f.c1*f.c3*u2 - 4*f.c2*f.c3*u1*u3*inv u3 - 4*f.c2*f.c3*u1 - f.c3^2*h*u1*(inv u3)^3 - f.c3^2*h*u2*(inv u3)^3 - f.c3^2*h*u3*(inv u3)^3 + 2*f.c3^2*u1^2*u2*u3*(inv u3)^3 + 2*f.c3^2*u1^2*u2*(inv u3)^2 + 2*f.c3^2*u1*u2^2*u3*(inv u3)^3 + 2*f.c3^2*u1*u2^2*(inv u3)^2 - 4*f.c6*f.c7 - 2*f.c7^2*u3)) e3
    (stepc (-4*f.c0*inv 2*(f.c0*inv h + f.c1*inv u1 + f.c2*inv u2 + f.c3*inv u3)) eh
    (stepc (-2*f.c0^2*inv h - 2*f.c0*f.c1*inv u1 - 2*f.c0*f.c2*inv u2 - 2*f.c0*f.c3*inv u3 - f.c1^2*h*(inv u1)^3 + f.c1^2*u2^2*u3*(inv u1)^2 + f.c1^2*u2*u3^2*(inv u1)^2 - 2*f.c1*f.c2*u3 - 2*f.c1*f.c3*u2 - f.c2^2*h*(inv u2)^3 + f.c2^2*u1^2*u3*(inv u2)^2 + f.c2^2*u1*u3^2*(inv u2)^2 - 2*f.c2*f.c3*u1 - f.c3^2*h*(inv u3)^3 + f.c3^2*u1^2*u2*(inv u3)^2 + f.c3^2*u1*u2^2*(inv u3)^2 + 2*f.c4*f.c9*u1*inv u1 - 2*f.c4*f.c9 + 2*f.c5*f.c8*u2*inv u2 - 2*f.c5*f.c8 + 2*f.c6*f.c7*u3*inv u3 - 2*f.c6*f.c7 + f.c7^2*u3^2*inv u3 - f.c7^2*u3 + f.c8^2*u2^2*inv u2 - f.c8^2*u2 + f.c9^2*u1^2*inv u1 - f.c9^2*u1) e4
    (stepc (-h*inv 2*(f.c1^2*(inv u1)^3 + f.c2^2*(inv u2)^3 + f.c3^2*(inv u3)^3)) hs ?_)))))
  exact ring_eq [u1, u2, u3, h, inv u1, inv u2, inv u3, inv h, inv 2, f.c0, f.c1, f.c2, f.c3, f.c4, f.c5, f.c6, f.c7, f.c8, f.c9]

/-- The span of the kernel: `a H_h + b1 Y1 + b2 Y2 + b3 Y3`. -/
def span4 (h u1 u2 u3 a b1 b2 b3 : K) : Quad4 K :=
  a • Hh h u1 u2 u3 + b1 • Y1 u1 + b2 • Y2 u2 + b3 • Y3 u3

/-- Coefficients of a kernel combination. -/
theorem span4_eq (h u1 u2 u3 a b1 b2 b3 : K) : span4 h u1 u2 u3 a b1 b2 b3 =
    ⟨a * h, -(a * (u1 * u1)), -(a * (u2 * u2)), -(a * (u3 * u3)), b1 * u1, b2 * u2, b3 * u3, -b3, -b2, -b1⟩ := by
  unfold span4
  refine Quad4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [quad_add_def, quad_smul_def, Quad4.add, Quad4.smul, Hh, Y1, Y2, Y3]
     exact ring_eq [h, u1, u2, u3, a, b1, b2, b3])

theorem div2_pos {a : K} (ha : 0 < a) : 0 < a / 2 := pos_mul ha (inv_pos two_pos)
theorem one_div_pos {a : K} (ha : 0 < a) : 0 < 1 / a := pos_mul one_pos (inv_pos ha)

/-- A vanishing positive multiple of a square forces the base to vanish. -/
theorem base_zero {a x : K} (ha : 0 < a) (h0 : a * (x * x) = 0) : x = 0 :=
  (mul_eq_zero' h0).elim (fun e => absurd e (ne_of_pos ha)) sq_eq_zero

section Dual
variable {h u1 u2 u3 : K} (hh : 0 < h) (h1 : 0 < u1) (h2 : 0 < u2) (h3 : 0 < u3)
  (hs : u1 + u2 + u3 = 2) (hp : 2 * (u1 * u2 * u3) < h)
include hh h1 h2 h3 hs hp


/-- `Lambda_h` is positive semidefinite on squares. -/
theorem dual_psd (f : Quad4 K) : 0 ≤ Lam h u1 u2 u3 (f * f) := by
  rw [dual_decomposition hh h1 h2 h3 hs f]
  exact nn_add (nn_add (nn_add (nn_add
    (nn_mul (.inl (div2_pos hh)) (sq_nn _))
    (nn_mul (.inl (div2_pos (sub_pos hp))) (nn_add (nn_add
      (nn_mul (.inl (pos_mul h1 h2)) (sq_nn _)) (nn_mul (.inl (pos_mul h2 h3)) (sq_nn _)))
      (nn_mul (.inl (pos_mul h3 h1)) (sq_nn _)))))
    (nn_mul (.inl (one_div_pos h1)) (sq_nn _)))
    (nn_mul (.inl (one_div_pos h2)) (sq_nn _)))
    (nn_mul (.inl (one_div_pos h3)) (sq_nn _))

/-- The kernel of `Lambda_h` on quadratic forms is exactly `span (H_h, Y1, Y2, Y3)`. -/
theorem dual_kernel (f : Quad4 K) : Lam h u1 u2 u3 (f * f) = 0 ↔
    ∃ a b1 b2 b3 : K, f = span4 h u1 u2 u3 a b1 b2 b3 := by
  have e1 := mul_inv' (ne_of_pos h1)
  have e2 := mul_inv' (ne_of_pos h2)
  have e3 := mul_inv' (ne_of_pos h3)
  have eh := mul_inv' (ne_of_pos hh)
  constructor
  · intro h0
    rw [dual_decomposition hh h1 h2 h3 hs f, div_def' f.c1, div_def' f.c2, div_def' f.c3,
      inv_sq (ne_of_pos h1), inv_sq (ne_of_pos h2), inv_sq (ne_of_pos h3)] at h0
    have n1 := nn_mul (.inl (div2_pos hh)) (sq_nn (2 * f.c0 / h + u1 * (f.c1 * (inv u1 * inv u1)) + u2 * (f.c2 * (inv u2 * inv u2)) + u3 * (f.c3 * (inv u3 * inv u3))))
    have m1 := nn_mul (.inl (pos_mul h1 h2)) (sq_nn (f.c1 * (inv u1 * inv u1) - f.c2 * (inv u2 * inv u2)))
    have m2 := nn_mul (.inl (pos_mul h2 h3)) (sq_nn (f.c2 * (inv u2 * inv u2) - f.c3 * (inv u3 * inv u3)))
    have m3 := nn_mul (.inl (pos_mul h3 h1)) (sq_nn (f.c3 * (inv u3 * inv u3) - f.c1 * (inv u1 * inv u1)))
    have n2 := nn_mul (.inl (div2_pos (sub_pos hp))) (nn_add (nn_add m1 m2) m3)
    have n3 := nn_mul (.inl (one_div_pos h1)) (sq_nn (f.c4 + u1 * f.c9))
    have n4 := nn_mul (.inl (one_div_pos h2)) (sq_nn (f.c5 + u2 * f.c8))
    have n5 := nn_mul (.inl (one_div_pos h3)) (sq_nn (f.c6 + u3 * f.c7))
    have z5 := base_zero (one_div_pos h3) (right_zero (nn_add (nn_add (nn_add n1 n2) n3) n4) n5 h0)
    have h0 := left_zero (nn_add (nn_add (nn_add n1 n2) n3) n4) n5 h0
    have z4 := base_zero (one_div_pos h2) (right_zero (nn_add (nn_add n1 n2) n3) n4 h0)
    have h0 := left_zero (nn_add (nn_add n1 n2) n3) n4 h0
    have z3 := base_zero (one_div_pos h1) (right_zero (nn_add n1 n2) n3 h0)
    have h0 := left_zero (nn_add n1 n2) n3 h0
    have z1 := base_zero (div2_pos hh) (left_zero n1 n2 h0)
    have h0 := right_zero n1 n2 h0
    have h0 := (mul_eq_zero' h0).elim (fun e => absurd e (ne_of_pos (div2_pos (sub_pos hp)))) id
    have h0 := left_zero (nn_add m1 m2) m3 h0
    have y1 := base_zero (pos_mul h1 h2) (left_zero m1 m2 h0)
    have y2 := base_zero (pos_mul h2 h3) (right_zero m1 m2 h0)
    refine ⟨f.c0 * inv h, -f.c9, -f.c8, -f.c7, ?_⟩
    rw [span4_eq]
    -- the common value of `a_i` is `- c0 / h`
    have ha : f.c1 * (inv u1 * inv u1) = -(f.c0 * inv h) := by
      apply cancel (ne_of_pos (two_pos (K := K)))
      generalize f.c1 * (inv u1 * inv u1) = A1 at *
      generalize f.c2 * (inv u2 * inv u2) = A2 at *
      generalize f.c3 * (inv u3 * inv u3) = A3 at *
      refine stepc 1 z1 (stepc (u2 + u3) y1 (stepc u3 y2 (stepc (-A1) hs ?_)))
      exact ring_eq [u1, u2, u3, A1, A2, A3, f.c0, inv h]
    have hb : f.c2 * (inv u2 * inv u2) = -(f.c0 * inv h) := by
      generalize f.c1 * (inv u1 * inv u1) = A1 at *
      generalize f.c2 * (inv u2 * inv u2) = A2 at *
      exact stepc (-1) y1 (stepc 1 ha (ring_eq [A1, A2, f.c0, inv h]))
    have hc : f.c3 * (inv u3 * inv u3) = -(f.c0 * inv h) := by
      generalize f.c2 * (inv u2 * inv u2) = A2 at *
      generalize f.c3 * (inv u3 * inv u3) = A3 at *
      exact stepc (-1) y2 (stepc 1 hb (ring_eq [A2, A3, f.c0, inv h]))
    have back : ∀ {c u a : K}, u * inv u = 1 → c * (inv u * inv u) = -a → c = -(a * (u * u)) := by
      intro c u a hu hc
      exact stepc (u * u) hc (stepc (-(c * (u * inv u + 1))) hu (ring_eq [c, u, a, inv u]))
    refine Quad4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact lc1 [f.c0, h, inv h] (-f.c0) eh
    · exact back e1 ha
    · exact back e2 hb
    · exact back e3 hc
    · exact lc1 [f.c4, f.c9, u1] 1 z3
    · exact lc1 [f.c5, f.c8, u2] 1 z4
    · exact lc1 [f.c6, f.c7, u3] 1 z5
    · exact ring_eq [f.c7]
    · exact ring_eq [f.c8]
    · exact ring_eq [f.c9]
  · intro ⟨a, b1, b2, b3, hf⟩
    rw [hf, dual_decomposition hh h1 h2 h3 hs, span4_eq, div_def' (Quad4.c1 _), div_def' (Quad4.c2 _), div_def' (Quad4.c3 _),
      inv_sq (ne_of_pos h1), inv_sq (ne_of_pos h2), inv_sq (ne_of_pos h3)]
    dsimp only
    have e : ∀ {u : K}, u * inv u = 1 → -(a * (u * u)) * (inv u * inv u) = -a := fun {u} hu =>
      lc1 [a, u, inv u] (-(a * (u * inv u + 1))) hu
    rw [e e1, e e2, e e3]
    have eS : 2 * (a * h) / h + u1 * -a + u2 * -a + u3 * -a = 0 := by
      refine stepc (2 * a) eh (stepc (-a) hs ?_)
      exact ring_eq [a, h, inv h, u1, u2, u3]
    rw [eS]
    generalize h / 2 = r1
    generalize (h - 2 * (u1 * u2 * u3)) / 2 = r2
    exact ring_eq [r1, r2, u1, u2, u3, a, b1, b2, b3, inv u1, inv u2, inv u3]

omit h1 h2 h3 hs hp in
/-- The four kernel generators are independent, so the kernel has dimension 4 and the form on the
ten-dimensional space of quadratics has rank 6. -/
theorem kernel_independent {a b1 b2 b3 : K}
    (e : span4 h u1 u2 u3 a b1 b2 b3 = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) :
    a = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 := by
  rw [span4_eq] at e
  have e0 : a * h = 0 := congrArg Quad4.c0 e
  have e7 : -b3 = 0 := congrArg Quad4.c7 e
  have e8 : -b2 = 0 := congrArg Quad4.c8 e
  have e9 : -b1 = 0 := congrArg Quad4.c9 e
  exact ⟨(mul_eq_zero' e0).elim id (fun x => absurd x (ne_of_pos hh)),
    lc1 [b1] (-1) e9, lc1 [b2] (-1) e8, lc1 [b3] (-1) e7⟩

omit h1 h2 h3 hp in
/-- `Lambda_h (Q_CL) = -2 (h - 1) / h`. -/
theorem pairing_QCL : Lam h u1 u2 u3 QCL = -(2 * (h - 1) / h) := by
  have eh := mul_inv' (ne_of_pos hh)
  dsimp only [quad_mul_def, quad_add_def, quad_smul_def, quartic_add_def, quartic_smul_def, Quad4.mul, Quad4.add, Quad4.smul, Quartic4.add, Quartic4.smul, QCL, Rt, Hh, Y1, Y2, Y3, Lam]
  refine stepc 2 eh (stepc 1 hs ?_)
  exact ring_eq [h, inv h, u1, u2, u3, inv u1, inv u2, inv u3]

omit hp in
/-- `Lambda_h (R_t^2) = 2 (h + t)^2 / h`. -/
theorem pairing_R (t : K) : Lam h u1 u2 u3 (Rt t u1 u2 u3 * Rt t u1 u2 u3) =
    2 * ((h + t) * (h + t)) / h := by
  have e1 := mul_inv' (ne_of_pos h1)
  have e2 := mul_inv' (ne_of_pos h2)
  have e3 := mul_inv' (ne_of_pos h3)
  have eh := mul_inv' (ne_of_pos hh)
  dsimp only [quad_mul_def, quad_add_def, quad_smul_def, quartic_add_def, quartic_smul_def, Quad4.mul, Quad4.add, Quad4.smul, Quartic4.add, Quartic4.smul, QCL, Rt, Hh, Y1, Y2, Y3, Lam]
  refine stepc (u1*(h*u1^2*(inv u1)^2 + h*u1*inv u1 + h + 2*t - u1^2*u2^2*u3*inv u1 - u1^2*u2*u3^2*inv u1 - u1*u2^2*u3 - u1*u2*u3^2)) e1
    (stepc (u2*(h*u2^2*(inv u2)^2 + h*u2*inv u2 + h + 2*t - u1^2*u2^2*u3*inv u2 - u1^2*u2*u3 - u1*u2^2*u3^2*inv u2 - u1*u2*u3^2)) e2
    (stepc (u3*(h*u3^2*(inv u3)^2 + h*u3*inv u3 + h + 2*t - u1^2*u2*u3^2*inv u3 - u1^2*u2*u3 - u1*u2^2*u3^2*inv u3 - u1*u2^2*u3)) e3
    (stepc (-2*h - 4*t) eh (stepc (h + 2*t) hs ?_))))
  exact ring_eq [t, h, inv h, u1, u2, u3, inv u1, inv u2, inv u3]

/-- `Lambda_h` is nonnegative on every weighted sum of squares. -/
theorem dual_wsum : ∀ (n : Nat) (a : Nat → K) (f : Nat → Quad4 K), (∀ i, i < n → 0 ≤ a i) →
    0 ≤ Lam h u1 u2 u3 (wsum n a f)
  | 0, _, _, _ => .inr (Lam_zero h u1 u2 u3).symm
  | n + 1, a, f, ha => by
    show 0 ≤ Lam h u1 u2 u3 (a 0 • (f 0 * f 0) + wsum n _ _)
    rw [Lam_add, Lam_smul]
    exact nn_add (nn_mul (ha 0 (Nat.succ_pos n)) (dual_psd hh h1 h2 h3 hs hp (f 0)))
      (dual_wsum n _ _ (fun i hi => ha (i + 1) (Nat.succ_lt_succ hi)))

omit hp in
/-- `Lambda_h (Q_CL + eps R_t^2)` is negative as soon as `eps (h + t)^2 < h - 1`. -/
theorem dual_negative {t eps : K} (hn : 0 < (h - 1) - eps * ((h + t) * (h + t))) :
    ¬ 0 ≤ Lam h u1 u2 u3 (QCL + eps • (Rt t u1 u2 u3 * Rt t u1 u2 u3)) := by
  intro h0
  rw [Lam_add, Lam_smul, pairing_QCL hh hs, pairing_R hh h1 h2 h3 hs t] at h0
  have h4 := add_pos_nn (pos_mul (pos_mul two_pos (inv_pos hh)) hn) h0
  exact ne_of_pos h4 (ring_eq [h, t, eps, inv h])

/-- Master obstruction: any admissible `h` with `eps (h + t)^2 < h - 1` rules out sums of squares. -/
theorem obstruction {t eps : K} (hn : 0 < (h - 1) - eps * ((h + t) * (h + t))) :
    ¬ IsSOS (QCL + eps • (Rt t u1 u2 u3 * Rt t u1 u2 u3)) := by
  intro ⟨n, a, f, ha, hF⟩
  have h0 := dual_wsum hh h1 h2 h3 hs hp n a f ha
  rw [hF] at h0
  exact dual_negative hh h1 h2 h3 hs hn h0
end Dual

section Threshold
variable {t u1 u2 u3 : K} (h1 : 0 < u1) (h2 : 0 < u2) (h3 : 0 < u3) (hs : u1 + u2 + u3 = 2)
include h1 h2 h3 hs

/-- Exact threshold for `t > -1`: below `1/(4(t+1))` there is no sum-of-squares representation
(the dual witness is `h = t + 2`). -/
theorem below_threshold {eps : K} (ht : -1 < t) (he : eps < 1 / (4 * (t + 1))) :
    ¬ IsSOS (QCL + eps • (Rt t u1 u2 u3 * Rt t u1 u2 u3)) := by
  have ht1 := t1_pos ht
  have hh : 1 < t + 2 := lt_of_sub_pos (pos_of_eq ht1 (ring_eq [t]))
  refine obstruction (h := t + 2) (t2_pos ht) h1 h2 h3 hs
    (lt_trans _ _ _ (two_p_lt_one h1 h2 h3 hs) hh) ?_
  have hq := four_t1_pos ht
  have e := mul_inv' (ne_of_pos hq)
  refine pos_of_eq (pos_mul ht1 (pos_mul hq (sub_pos he))) ?_
  generalize hv : inv (4 * (t + 1)) = v at e
  rw [div_def' 1, hv]
  exact lc1 [t, eps, v] (-(t + 1)) e

/-- Infinite persistence for `t < -1`: no `eps` whatsoever gives a sum of squares
(the dual witness is `h = -t`, for which `Lambda_h (R_t^2) = 0`). -/
theorem persistence_lt (ht : t < -1) (eps : K) :
    ¬ IsSOS (QCL + eps • (Rt t u1 u2 u3 * Rt t u1 u2 u3)) := by
  have hh : 1 < -t := lt_of_sub_pos (pos_of_eq (sub_pos ht) (ring_eq [t]))
  refine obstruction (h := -t) (lt_trans _ _ _ one_pos hh) h1 h2 h3 hs
    (lt_trans _ _ _ (two_p_lt_one h1 h2 h3 hs) hh) ?_
  exact pos_of_eq (sub_pos hh) (ring_eq [t, eps])

/-- Infinite persistence at the critical value `t = -1`. For `eps > 0` the dual witness is
`h = 1 + 1/(2 eps + 1)`; for `eps ≤ 0` it is `h = 2`. -/
theorem persistence_eq (ht : t = -1) (eps : K) :
    ¬ IsSOS (QCL + eps • (Rt t u1 u2 u3 * Rt t u1 u2 u3)) := by
  rw [ht]
  cases lt_or_ge 0 eps with
  | inl he =>
    have hq : 0 < 2 * eps + 1 := add_pos (pos_mul two_pos he) one_pos
    have hg := one_div_pos hq
    have hh : 1 < 1 + 1 / (2 * eps + 1) := lt_of_sub_pos (by
      generalize 1 / (2 * eps + 1) = g at *
      exact pos_of_eq hg (ring_eq [g]))
    refine obstruction (h := 1 + 1 / (2 * eps + 1)) (lt_trans _ _ _ one_pos hh) h1 h2 h3 hs
      (lt_trans _ _ _ (two_p_lt_one h1 h2 h3 hs) hh) ?_
    have e : (2 * eps + 1) * (1 / (2 * eps + 1)) = 1 := by
      have e := mul_inv' (ne_of_pos hq)
      generalize 2 * eps + 1 = q at *
      exact lc1 [q, inv q] 1 e
    generalize 1 / (2 * eps + 1) = g at *
    refine pos_of_eq (pos_mul hg (pos_mul (add_pos he one_pos) hg)) ?_
    exact lc1 [eps, g] (-g) e
  | inr he =>
    have hh : (1 : K) < 2 := lt_of_sub_pos (pos_of_eq one_pos (ring_eq []))
    refine obstruction (h := 2) two_pos h1 h2 h3 hs
      (lt_trans _ _ _ (two_p_lt_one h1 h2 h3 hs) hh) ?_
    exact pos_of_eq (add_pos_nn one_pos (sub_nonneg he)) (ring_eq [eps])

/-- Infinite-persistence obstruction for all `t ≤ -1`. -/
theorem persistence (ht : t ≤ -1) (eps : K) :
    ¬ IsSOS (QCL + eps • (Rt t u1 u2 u3 * Rt t u1 u2 u3)) := by
  cases ht with
  | inl ht => exact persistence_lt h1 h2 h3 hs ht eps
  | inr ht => exact persistence_eq h1 h2 h3 hs ht eps

/-- The complete phase diagram in normalised coordinates. -/
theorem phase_diagram (eps : K) : IsSOS (QCL + eps • (Rt t u1 u2 u3 * Rt t u1 u2 u3)) ↔
    -1 < t ∧ 1 / (4 * (t + 1)) ≤ eps := by
  constructor
  · intro h
    cases lt_or_ge (-1) t with
    | inr ht => exact absurd h (persistence h1 h2 h3 hs ht eps)
    | inl ht =>
      cases lt_or_ge eps (1 / (4 * (t + 1))) with
      | inl he => exact absurd h (below_threshold h1 h2 h3 hs ht he)
      | inr he => exact ⟨ht, he⟩
  · intro ⟨ht, he⟩
    exact sufficiency ht hs he
end Threshold

/-! ### Unnormalised phase diagram -/

section Unnormalised
variable {A b c d L : K} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hLd : L = b + c + d)
include hb hc hd hLd

/-- For `4 A + L^2 > 0` the form `Q_CL + eps R^2` is a sum of squares exactly when
`eps ≥ 4 / (L^2 (L^2 + 4 A))`. Here `B = b^2`, `C = c^2`, `D = d^2`. -/
theorem phase_unnormalised (hA : 0 < L * L + 4 * A) (eps : K) :
    IsSOS (QCL + eps • (Rgen A (b * b) (c * c) (d * d) * Rgen A (b * b) (c * c) (d * d))) ↔
      epsStar A L ≤ eps := by
  have hL : 0 < L := by rw [hLd]; exact add_pos (add_pos hb hc) hd
  have pos : ∀ {b : K}, 0 < b → 0 < 2 * b / L := fun hb => pos_mul (pos_mul two_pos hb) (inv_pos hL)
  have hM : 0 < L * L / 4 * (L * L / 4) :=
    pos_mul (pos_mul (pos_mul hL hL) (inv_pos four_pos)) (pos_mul (pos_mul hL hL) (inv_pos four_pos))
  rw [family_scale hL]
  refine Iff.trans (phase_diagram (pos hb) (pos hc) (pos hd) (params_sum hL hLd) _) ?_
  have hsc := epsStar_scale hL hA
  rw [← hsc]
  generalize L * L / 4 * (L * L / 4) = M at *
  generalize epsStar A L = E at *
  constructor
  · intro ⟨_, h⟩
    refine le_of_sub_nonneg (nn_of_mul_nn hM (nn_of_eq (sub_nonneg h) (ring_eq [M, eps, E])))
  · intro h
    exact ⟨t_cond hL hA, le_of_sub_nonneg (nn_of_eq (nn_mul (.inl hM) (sub_nonneg h)) (ring_eq [M, eps, E]))⟩

/-- For `4 A + L^2 ≤ 0`, i.e. `A ≤ -L^2/4`, no `eps` gives a sum of squares. -/
theorem persistence_unnormalised (hA : L * L + 4 * A ≤ 0) (eps : K) :
    ¬ IsSOS (QCL + eps • (Rgen A (b * b) (c * c) (d * d) * Rgen A (b * b) (c * c) (d * d))) := by
  have hL : 0 < L := by rw [hLd]; exact add_pos (add_pos hb hc) hd
  have pos : ∀ {b : K}, 0 < b → 0 < 2 * b / L := fun hb => pos_mul (pos_mul two_pos hb) (inv_pos hL)
  rw [family_scale hL]
  refine persistence (pos hb) (pos hc) (pos hd) (params_sum hL hLd) ?_ _
  have hM := pos_mul hL hL
  apply le_of_sub_nonneg
  refine nn_of_eq (nn_mul (.inl (inv_pos hM)) (sub_nonneg hA)) ?_
  have h := mul_inv' (ne_of_pos hM)
  generalize L * L = M at *
  exact lc1 [A, M, inv M] 1 h
end Unnormalised

end ChoiLam
