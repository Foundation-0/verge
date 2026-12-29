import ChoiLamPhase.DualObstruction
/-
Pillar 3: at the threshold every square lies in `span (H, Y1, Y2, Y3)` and the 4x4 Gram matrix is
forced to be `diag (1/(4(t+1)), 1, 1, 1)`; the governing 10x10 coefficient minors are
`(t+2)^5 (u1 u2 u3)^3` and `(t+2)^5 (u1 u2 u3)^5`.
-/
universe u
set_option genInjectivity false
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 0

namespace ChoiLam

variable {K : Type u} [OField K]
open OField

/-- Dot product of the first `n` entries. -/
def dot (n : Nat) (x y : Nat → K) : K := sumN n (fun i => x i * y i)

/-- The quartic form with Gram matrix `G` in the generators `H, Y1, Y2, Y3`. -/
def gramForm (h u1 u2 u3 g00 g01 g02 g03 g11 g12 g13 g22 g23 g33 : K) : Quartic4 K :=
  g00 • (Hh h u1 u2 u3 * Hh h u1 u2 u3) + (2 * g01) • (Hh h u1 u2 u3 * Y1 u1) +
  (2 * g02) • (Hh h u1 u2 u3 * Y2 u2) + (2 * g03) • (Hh h u1 u2 u3 * Y3 u3) +
  g11 • (Y1 u1 * Y1 u1) + (2 * g12) • (Y1 u1 * Y2 u2) + (2 * g13) • (Y1 u1 * Y3 u3) +
  g22 • (Y2 u2 * Y2 u2) + (2 * g23) • (Y2 u2 * Y3 u3) + g33 • (Y3 u3 * Y3 u3)

set_option maxHeartbeats 4000000 in
/-- The ten coefficients of `gramForm` used for back-substitution, plus the alternative three. -/
theorem gramForm_coeffs (h u1 u2 u3 g00 g01 g02 g03 g11 g12 g13 g22 g23 g33 : K) :
    let G := gramForm h u1 u2 u3 g00 g01 g02 g03 g11 g12 g13 g22 g23 g33
    G.q3100 = 2 * (h * u1) * g01 ∧ G.q3010 = 2 * (h * u2) * g02 ∧ G.q3001 = 2 * (h * u3) * g03 ∧
    G.q2110 = 2 * (u1 * u2) * g12 - 2 * h * g03 ∧ G.q2101 = 2 * (u1 * u3) * g13 - 2 * h * g02 ∧
    G.q2011 = 2 * (u2 * u3) * g23 - 2 * h * g01 ∧ G.q4000 = h * h * g00 ∧
    G.q0022 = g11 + 2 * (u2 * u2 * (u3 * u3)) * g00 ∧ G.q0202 = g22 + 2 * (u1 * u1 * (u3 * u3)) * g00 ∧
    G.q0220 = g33 + 2 * (u1 * u1 * (u2 * u2)) * g00 ∧
    G.q2200 = u1 * u1 * g11 - 2 * (h * (u1 * u1)) * g00 ∧
    G.q2020 = u2 * u2 * g22 - 2 * (h * (u2 * u2)) * g00 ∧
    G.q2002 = u3 * u3 * g33 - 2 * (h * (u3 * u3)) * g00 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [gramForm, quad_mul_def, quartic_add_def, quartic_smul_def, Quad4.mul, Quartic4.add,
      Quartic4.smul, Hh, Y1, Y2, Y3]
     exact ring_eq [h, u1, u2, u3, g00, g01, g02, g03, g11, g12, g13, g22, g23, g33])

set_option maxHeartbeats 4000000 in
/-- One square of a span element is a rank-one Gram form. -/
theorem span_sq (h u1 u2 u3 a b1 b2 b3 : K) :
    span4 h u1 u2 u3 a b1 b2 b3 * span4 h u1 u2 u3 a b1 b2 b3 =
      gramForm h u1 u2 u3 (a * a) (a * b1) (a * b2) (a * b3) (b1 * b1) (b1 * b2) (b1 * b3)
        (b2 * b2) (b2 * b3) (b3 * b3) := by
  rw [span4_eq]
  refine Quartic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [gramForm, quad_mul_def, quartic_add_def, quartic_smul_def, Quad4.mul, Quartic4.add,
      Quartic4.smul, Hh, Y1, Y2, Y3]
     exact ring_eq [h, u1, u2, u3, a, b1, b2, b3])

/-- Gram forms add entrywise. -/
theorem gramForm_add (h u1 u2 u3 g00 g01 g02 g03 g11 g12 g13 g22 g23 g33
    k00 k01 k02 k03 k11 k12 k13 k22 k23 k33 : K) :
    gramForm h u1 u2 u3 g00 g01 g02 g03 g11 g12 g13 g22 g23 g33 +
      gramForm h u1 u2 u3 k00 k01 k02 k03 k11 k12 k13 k22 k23 k33 =
    gramForm h u1 u2 u3 (g00 + k00) (g01 + k01) (g02 + k02) (g03 + k03) (g11 + k11) (g12 + k12)
      (g13 + k13) (g22 + k22) (g23 + k23) (g33 + k33) := by
  unfold gramForm
  have e : ∀ x y : K, 2 * (x + y) = 2 * x + 2 * y := fun x y => CSemi.mul_add _ _ _
  rw [e, e, e, e, e, e, q_add_smul, q_add_smul, q_add_smul, q_add_smul, q_add_smul, q_add_smul,
    q_add_smul, q_add_smul, q_add_smul, q_add_smul]
  have c : ∀ {P Q p q S : Quartic4 K}, P + Q = S → (P + p) + (Q + q) = S + (p + q) := by
    intro P Q p q S hS
    rw [← hS, q_add_assoc, q_add_assoc, ← q_add_assoc p, q_add_comm p Q, q_add_assoc]
  exact c (c (c (c (c (c (c (c (c rfl))))))))

theorem gramForm_zero (h u1 u2 u3 : K) :
    gramForm h u1 u2 u3 0 0 0 0 0 0 0 0 0 0 = Quartic4.zero := by
  unfold gramForm
  have e : (2 : K) * 0 = 0 := mul_zero' _
  rw [e, q_zero_smul, q_zero_smul, q_zero_smul, q_zero_smul, q_zero_smul, q_zero_smul, q_zero_smul,
    q_zero_smul, q_zero_smul, q_zero_smul, q_add_zero, q_add_zero, q_add_zero, q_add_zero, q_add_zero, q_add_zero, q_add_zero, q_add_zero, q_add_zero]

/-- A sum of squares of span elements is the Gram form of `A^T A`. -/
theorem sqsum_gram (h u1 u2 u3 : K) : ∀ (n : Nat) (a b1 b2 b3 : Nat → K),
    sqsum n (fun i => span4 h u1 u2 u3 (a i) (b1 i) (b2 i) (b3 i)) =
      gramForm h u1 u2 u3 (dot n a a) (dot n a b1) (dot n a b2) (dot n a b3) (dot n b1 b1)
        (dot n b1 b2) (dot n b1 b3) (dot n b2 b2) (dot n b2 b3) (dot n b3 b3)
  | 0, _, _, _, _ => (gramForm_zero h u1 u2 u3).symm
  | n + 1, a, b1, b2, b3 => by
    show span4 h u1 u2 u3 (a 0) (b1 0) (b2 0) (b3 0) * span4 h u1 u2 u3 (a 0) (b1 0) (b2 0) (b3 0) +
      sqsum n (fun i => span4 h u1 u2 u3 (a (i + 1)) (b1 (i + 1)) (b2 (i + 1)) (b3 (i + 1))) = _
    rw [sqsum_gram h u1 u2 u3 n (fun i => a (i + 1)) (fun i => b1 (i + 1)) (fun i => b2 (i + 1))
      (fun i => b3 (i + 1)), span_sq, gramForm_add]
    rfl

section Boundary
variable {t u1 u2 u3 : K} (ht : -1 < t) (h1 : 0 < u1) (h2 : 0 < u2) (h3 : 0 < u3)
  (hs : u1 + u2 + u3 = 2)
include ht h1 h2 h3 hs

omit h1 h2 h3 hs in
theorem two_p_lt_t2 (hp : 2 * (u1 * u2 * u3) < 1) : 2 * (u1 * u2 * u3) < t + 2 :=
  lt_trans _ _ _ hp (lt_of_sub_pos (pos_of_eq (t1_pos ht) (ring_eq [t])))

/-- The dual functional at `h = t + 2` annihilates the boundary form. -/
theorem boundary_annihilated : Lam (t + 2) u1 u2 u3 (Fb t u1 u2 u3) = 0 := by
  have hh := t2_pos ht
  unfold Fb
  rw [Lam_add, Lam_smul, pairing_QCL hh hs, pairing_R hh h1 h2 h3 hs t]
  have e := mul_inv' (ne_of_pos (four_t1_pos ht))
  generalize hv : inv (4 * (t + 1)) = v at e
  rw [div_def' 1, hv]
  exact lc1 [t, v, inv (t + 2)] (2 * (t + 1) * inv (t + 2)) e

omit ht h1 h2 h3 hs in
theorem Lam_sqsum (h : K) (n : Nat) (f : Nat → Quad4 K) :
    Lam h u1 u2 u3 (sqsum n f) = sumN n (fun i => Lam h u1 u2 u3 (f i * f i)) := by
  induction n generalizing f with
  | zero => exact Lam_zero h u1 u2 u3
  | succ n ih =>
    show Lam h u1 u2 u3 (f 0 * f 0 + sqsum n _) = _
    rw [Lam_add, ih]; rfl

/-- Kernel coordinates can be read off from the coefficients. -/
theorem span_coords {f : Quad4 K} (hf : Lam (t + 2) u1 u2 u3 (f * f) = 0) :
    f = span4 (t + 2) u1 u2 u3 (f.c0 * inv (t + 2)) (-f.c9) (-f.c8) (-f.c7) := by
  have hh := t2_pos ht
  obtain ⟨a, b1, b2, b3, e⟩ := (dual_kernel hh h1 h2 h3 hs
    (two_p_lt_t2 ht (two_p_lt_one h1 h2 h3 hs)) f).1 hf
  have e' := e
  rw [span4_eq] at e'
  have e0 : f.c0 = a * (t + 2) := congrArg Quad4.c0 e'
  have e7 : f.c7 = -b3 := congrArg Quad4.c7 e'
  have e8 : f.c8 = -b2 := congrArg Quad4.c8 e'
  have e9 : f.c9 = -b1 := congrArg Quad4.c9 e'
  have n : ∀ x : K, - -x = x := fun x => ring_eq [x]
  have a0 : a * (t + 2) * inv (t + 2) = a := lc1 [a, t, inv (t + 2)] a (mul_inv' (ne_of_pos hh))
  rw [e0, e7, e8, e9, n, n, n, a0]
  exact e

/-- Every square in a representation of the boundary form lies in `span (H, Y1, Y2, Y3)`. -/
theorem squares_in_span {n : Nat} {f : Nat → Quad4 K} (hF : sqsum n f = Fb t u1 u2 u3) :
    ∀ i, i < n → f i = span4 (t + 2) u1 u2 u3 ((f i).c0 * inv (t + 2)) (-(f i).c9) (-(f i).c8) (-(f i).c7) := by
  have hp := two_p_lt_t2 ht (two_p_lt_one h1 h2 h3 hs)
  have h0 := boundary_annihilated ht h1 h2 h3 hs
  rw [← hF, Lam_sqsum] at h0
  intro i hi
  exact span_coords ht h1 h2 h3 hs
    (sumN_zero n _ (fun i _ => dual_psd (t2_pos ht) h1 h2 h3 hs hp (f i)) h0 i hi)

omit hs in
/-- Triangular back-substitution: a Gram form equal to the boundary form has the unique Gram
matrix `diag (1/(4(t+1)), 1, 1, 1)`. -/
theorem gram_unique {g00 g01 g02 g03 g11 g12 g13 g22 g23 g33 : K}
    (hG : gramForm (t + 2) u1 u2 u3 g00 g01 g02 g03 g11 g12 g13 g22 g23 g33 = Fb t u1 u2 u3) :
    g00 = 1 / (4 * (t + 1)) ∧ g01 = 0 ∧ g02 = 0 ∧ g03 = 0 ∧ g11 = 1 ∧ g12 = 0 ∧ g13 = 0 ∧
      g22 = 1 ∧ g23 = 0 ∧ g33 = 1 := by
  have hh := t2_pos ht
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, _⟩ :=
    gramForm_coeffs (t + 2) u1 u2 u3 g00 g01 g02 g03 g11 g12 g13 g22 g23 g33
  rw [hG] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  have ev := mul_inv' (ne_of_pos (four_t1_pos ht))
  dsimp only [Fb, quad_mul_def, quartic_add_def, quartic_smul_def, Quad4.mul, Quartic4.add,
    Quartic4.smul, QCL, Rt] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  rw [div_def' 1] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  rw [div_def' 1]
  generalize inv (4 * (t + 1)) = v at *
  have two := ne_of_pos (two_pos (K := K))
  have h01 : g01 = 0 := by
    apply cancel (mul_ne two (mul_ne (ne_of_pos hh) (ne_of_pos h1)))
    exact c1.symm.trans (ring_eq [t, u1, u2, u3, v])
  have h02 : g02 = 0 := by
    apply cancel (mul_ne two (mul_ne (ne_of_pos hh) (ne_of_pos h2)))
    exact c2.symm.trans (ring_eq [t, u1, u2, u3, v])
  have h03 : g03 = 0 := by
    apply cancel (mul_ne two (mul_ne (ne_of_pos hh) (ne_of_pos h3)))
    exact c3.symm.trans (ring_eq [t, u1, u2, u3, v])
  rw [h03] at c4
  rw [h02] at c5
  rw [h01] at c6
  have h12 : g12 = 0 := by
    apply cancel (mul_ne two (mul_ne (ne_of_pos h1) (ne_of_pos h2)))
    exact stepc (-1) c4 (ring_eq [t, u1, u2, u3, v, g12])
  have h13 : g13 = 0 := by
    apply cancel (mul_ne two (mul_ne (ne_of_pos h1) (ne_of_pos h3)))
    exact stepc (-1) c5 (ring_eq [t, u1, u2, u3, v, g13])
  have h23 : g23 = 0 := by
    apply cancel (mul_ne two (mul_ne (ne_of_pos h2) (ne_of_pos h3)))
    exact stepc (-1) c6 (ring_eq [t, u1, u2, u3, v, g23])
  have h00 : g00 = 1 * v := by
    apply cancel (mul_ne (ne_of_pos hh) (ne_of_pos hh))
    exact stepc (-1) c7 (stepc (-1) ev (ring_eq [t, v, g00]))
  rw [h00] at c8 c9 c10
  refine ⟨h00, h01, h02, h03, ?_, h12, h13, ?_, h23, ?_⟩
  · exact stepc (-1) c8 (ring_eq [t, u1, u2, u3, v, g11])
  · exact stepc (-1) c9 (ring_eq [t, u1, u2, u3, v, g22])
  · exact stepc (-1) c10 (ring_eq [t, u1, u2, u3, v, g33])

/-- Unique rank-4 Gram matrix: for any representation of the boundary form as a sum of squares, the
coordinate columns `a, b1, b2, b3` satisfy `A^T A = diag (1/(4(t+1)), 1, 1, 1)`. -/
theorem gram_rigidity {n : Nat} {f : Nat → Quad4 K} (hF : sqsum n f = Fb t u1 u2 u3) :
    ∃ a b1 b2 b3 : Nat → K,
      (∀ i, i < n → f i = span4 (t + 2) u1 u2 u3 (a i) (b1 i) (b2 i) (b3 i)) ∧
      dot n a a = 1 / (4 * (t + 1)) ∧ dot n a b1 = 0 ∧ dot n a b2 = 0 ∧ dot n a b3 = 0 ∧
      dot n b1 b1 = 1 ∧ dot n b1 b2 = 0 ∧ dot n b1 b3 = 0 ∧ dot n b2 b2 = 1 ∧ dot n b2 b3 = 0 ∧
      dot n b3 b3 = 1 := by
  have hsp := squares_in_span ht h1 h2 h3 hs hF
  refine ⟨_, _, _, _, hsp, ?_⟩
  apply gram_unique ht h1 h2 h3
  rw [← sqsum_gram, ← hF]
  exact (sqsum_congr n hsp).symm
end Boundary

/-! ### The 10x10 coefficient minors -/

/-- Determinant by Laplace expansion along the first row; `M i j` for `i, j < n`. -/
def det : Nat → (Nat → Nat → K) → K
  | 0, _ => 1
  | n + 1, M => sumN (n + 1) (fun j => npow (-1 : K) j * M 0 j *
      det n (fun i k => M (i + 1) (if k < j then k else k + 1)))

/-- Diagonal product. -/
def diagProd : Nat → (Nat → Nat → K) → K
  | 0, _ => 1
  | n + 1, M => M 0 0 * diagProd n (fun i k => M (i + 1) (k + 1))

theorem det_congr : ∀ (n : Nat) {M N : Nat → Nat → K}, (∀ i j, i < n → j < n → M i j = N i j) →
    det n M = det n N
  | 0, _, _, _ => rfl
  | n + 1, M, N, h => by
    refine sumN_congr (n + 1) (fun j hj => ?_)
    rw [h 0 j (Nat.succ_pos n) hj]
    refine congrArg _ (det_congr n (fun i k hi hk => h _ _ (Nat.succ_lt_succ hi) ?_))
    cases Nat.decLt k j with
    | isTrue _ => exact Nat.lt_succ_of_lt hk
    | isFalse _ => exact Nat.succ_lt_succ hk

/-- The determinant of a lower-triangular matrix is its diagonal product. -/
theorem det_lower : ∀ (n : Nat) (M : Nat → Nat → K), (∀ i j, i < j → j < n → M i j = 0) →
    det n M = diagProd n M
  | 0, _, _ => rfl
  | n + 1, M, h => by
    have ih := det_lower n (fun i k => M (i + 1) (k + 1))
      (fun i j hij hj => h _ _ (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj))
    have e0 : det n (fun i k => M (i + 1) (if k < 0 then k else k + 1)) =
        det n (fun i k => M (i + 1) (k + 1)) := rfl
    have ez : ∀ (m : Nat) (f : Nat → K), (∀ i, i < m → f i = 0) → sumN m f = 0 := by
      intro m
      induction m with
      | zero => intro f _; rfl
      | succ m ihm =>
        intro f hf
        show f 0 + sumN m (fun i => f (i + 1)) = 0
        rw [hf 0 (Nat.succ_pos m), ihm _ (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi))]
        exact ring_eq []
    show npow (-1 : K) 0 * M 0 0 * det n (fun i k => M (i + 1) (if k < 0 then k else k + 1)) +
      sumN n (fun j => npow (-1 : K) (j + 1) * M 0 (j + 1) *
        det n (fun i k => M (i + 1) (if k < j + 1 then k else k + 1))) = M 0 0 * diagProd n _
    rw [e0, ih, ez n _ (fun j hj => by
      rw [h 0 (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)]
      generalize npow (-1 : K) (j + 1) = p
      generalize det n (fun i k => M (i + 1) (if k < j + 1 then k else k + 1)) = q
      exact ring_eq [p, q])]
    generalize diagProd n (fun i k => M (i + 1) (k + 1)) = d
    show CSemi.nat 1 * M 0 0 * d + 0 = M 0 0 * d
    exact ring_eq [M 0 0, d]

/-- The ten products of generators, in the order
`HY1, HY2, HY3, Y1Y2, Y1Y3, Y2Y3, H^2, Y1^2, Y2^2, Y3^2`. -/
def gen (t u1 u2 u3 : K) : Nat → Quartic4 K
  | 0 => Hh (t + 2) u1 u2 u3 * Y1 u1
  | 1 => Hh (t + 2) u1 u2 u3 * Y2 u2
  | 2 => Hh (t + 2) u1 u2 u3 * Y3 u3
  | 3 => Y1 u1 * Y2 u2
  | 4 => Y1 u1 * Y3 u3
  | 5 => Y2 u2 * Y3 u3
  | 6 => Hh (t + 2) u1 u2 u3 * Hh (t + 2) u1 u2 u3
  | 7 => Y1 u1 * Y1 u1
  | 8 => Y2 u2 * Y2 u2
  | _ + 9 => Y3 u3 * Y3 u3

/-- Rows: coefficients of
`w^3 x, w^3 y, w^3 z, w^2 xy, w^2 xz, w^2 yz, w^4, y^2 z^2, z^2 x^2, x^2 y^2`. -/
def rowA (F : Quartic4 K) : Nat → K
  | 0 => F.q3100
  | 1 => F.q3010
  | 2 => F.q3001
  | 3 => F.q2110
  | 4 => F.q2101
  | 5 => F.q2011
  | 6 => F.q4000
  | 7 => F.q0022
  | 8 => F.q0202
  | _ + 9 => F.q0220

/-- Rows with the last three monomials replaced by `w^2 x^2, w^2 y^2, w^2 z^2`. -/
def rowB (F : Quartic4 K) : Nat → K
  | 0 => F.q3100
  | 1 => F.q3010
  | 2 => F.q3001
  | 3 => F.q2110
  | 4 => F.q2101
  | 5 => F.q2011
  | 6 => F.q4000
  | 7 => F.q2200
  | 8 => F.q2020
  | _ + 9 => F.q2002

/-- The first 10x10 coefficient matrix. -/
def matA (t u1 u2 u3 : K) (i j : Nat) : K := rowA (gen t u1 u2 u3 j) i
/-- The second 10x10 coefficient matrix. -/
def matB (t u1 u2 u3 : K) (i j : Nat) : K := rowB (gen t u1 u2 u3 j) i

/-- Case analysis below ten. -/
theorem lt_ten {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5)
    (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) : ∀ j, j < 10 → P j
  | 0, _ => h0
  | 1, _ => h1
  | 2, _ => h2
  | 3, _ => h3
  | 4, _ => h4
  | 5, _ => h5
  | 6, _ => h6
  | 7, _ => h7
  | 8, _ => h8
  | 9, _ => h9
  | n + 10, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 10 n))

set_option maxHeartbeats 4000000 in
theorem matA_lower (t u1 u2 u3 : K) : ∀ j, j < 10 → ∀ i, i < 10 → i < j → matA t u1 u2 u3 i j = 0 := by
  refine lt_ten ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt_ten ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first
    | exact fun h => absurd h (by decide)
    | (intro _
       dsimp only [matA, rowA, gen, quad_mul_def, Quad4.mul, Hh, Y1, Y2, Y3]
       exact ring_eq [t, u1, u2, u3])

set_option maxHeartbeats 4000000 in
theorem matB_lower (t u1 u2 u3 : K) : ∀ j, j < 10 → ∀ i, i < 10 → i < j → matB t u1 u2 u3 i j = 0 := by
  refine lt_ten ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt_ten ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first
    | exact fun h => absurd h (by decide)
    | (intro _
       dsimp only [matB, rowB, gen, quad_mul_def, Quad4.mul, Hh, Y1, Y2, Y3]
       exact ring_eq [t, u1, u2, u3])

/-- The first minor equals `(t+2)^5 (u1 u2 u3)^3`. -/
theorem minor_A (t u1 u2 u3 : K) : det 10 (matA t u1 u2 u3) = (t + 2) ^ 5 * (u1 * u2 * u3) ^ 3 := by
  rw [det_lower 10 _ (fun i j hij hj => matA_lower t u1 u2 u3 j hj i (Nat.lt_trans hij hj) hij)]
  dsimp only [diagProd, matA, rowA, gen, quad_mul_def, Quad4.mul, Hh, Y1, Y2, Y3]
  exact ring_eq [t, u1, u2, u3]

/-- The second minor equals `(t+2)^5 (u1 u2 u3)^5`. -/
theorem minor_B (t u1 u2 u3 : K) : det 10 (matB t u1 u2 u3) = (t + 2) ^ 5 * (u1 * u2 * u3) ^ 5 := by
  rw [det_lower 10 _ (fun i j hij hj => matB_lower t u1 u2 u3 j hj i (Nat.lt_trans hij hj) hij)]
  dsimp only [diagProd, matB, rowB, gen, quad_mul_def, Quad4.mul, Hh, Y1, Y2, Y3]
  exact ring_eq [t, u1, u2, u3]

theorem npow_pos {a : K} (h : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => one_pos
  | n + 1 => pos_mul (npow_pos h n) h

/-- Both minors are nonzero for `t > -1` and `u_i > 0`. -/
theorem minors_ne_zero {t u1 u2 u3 : K} (ht : -1 < t) (h1 : 0 < u1) (h2 : 0 < u2) (h3 : 0 < u3) :
    det 10 (matA t u1 u2 u3) ≠ 0 ∧ det 10 (matB t u1 u2 u3) ≠ 0 := by
  have hp := pos_mul (pos_mul h1 h2) h3
  rw [minor_A, minor_B]
  exact ⟨ne_of_pos (pos_mul (npow_pos (t2_pos ht) 5) (npow_pos hp 3)),
    ne_of_pos (pos_mul (npow_pos (t2_pos ht) 5) (npow_pos hp 5))⟩

end ChoiLam
