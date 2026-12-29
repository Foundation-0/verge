import ChoiLamPhase.DualObstruction
/-
Pillar 2, pointwise part: `Q_CL ≥ 0`, its exact zero locus, and strict positivity of
`Q_CL + eps R^2`.

The zero set of `Q_CL` is *not* only the eight rays `w^2 = x^2 = y^2 = z^2`, `wxyz > 0`: the form also
vanishes on the `x`, `y` and `z` coordinate axes. `zero_locus` is the exact statement and
`axis_zero` records the counterexample to the eight-ray-only version.
-/
universe u
set_option genInjectivity false
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 0

namespace ChoiLam

variable {K : Type u} [OField K]
open OField

/-- Value of the Choi-Lam form. -/
def qcl (w x y z : K) : K :=
  w * w * w * w + x * x * (y * y) + y * y * (z * z) + z * z * (x * x) - 4 * (w * x * y * z)

/-- Orthant identity for `x y ≥ 0`. -/
theorem orthant_pos (w x y z : K) : qcl w x y z =
    (w * w - x * y) * (w * w - x * y) + (z * (x - y)) * (z * (x - y)) +
      2 * (x * y) * ((w - z) * (w - z)) := by
  unfold qcl; exact ring_eq [w, x, y, z]

/-- Orthant identity for `x y ≤ 0`. -/
theorem orthant_neg (w x y z : K) : qcl w x y z =
    (w * w + x * y) * (w * w + x * y) + (z * (x + y)) * (z * (x + y)) +
      2 * -(x * y) * ((w + z) * (w + z)) := by
  unfold qcl; exact ring_eq [w, x, y, z]

theorem neg_nn {a : K} (h : a < 0) : 0 ≤ -a := .inl (neg_pos h)

/-- `Q_CL` is nonnegative everywhere. -/
theorem qcl_nonneg (w x y z : K) : 0 ≤ qcl w x y z := by
  cases lt_or_ge (x * y) 0 with
  | inl h =>
    rw [orthant_neg]
    exact nn_add (nn_add (sq_nn _) (sq_nn _)) (nn_mul (nn_mul (.inl two_pos) (neg_nn h)) (sq_nn _))
  | inr h =>
    rw [orthant_pos]
    exact nn_add (nn_add (sq_nn _) (sq_nn _)) (nn_mul (nn_mul (.inl two_pos) h) (sq_nn _))

/-- `Q_CL ≥ 0` for the coefficientwise form. -/
theorem QCL_nonneg (w x y z : K) : 0 ≤ (QCL : Quartic4 K).ev w x y z := by
  rw [ev_QCL]; exact qcl_nonneg w x y z

/-- The three coordinate axes `x`, `y`, `z` (including the origin). -/
def OnAxis (w x y z : K) : Prop :=
  w = 0 ∧ ((y = 0 ∧ z = 0) ∨ (x = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 0))

/-- The eight rays `w^2 = x^2 = y^2 = z^2` with `w x y z > 0`. -/
def OnRay (w x y z : K) : Prop :=
  w * w = x * x ∧ w * w = y * y ∧ w * w = z * z ∧ 0 < w * x * y * z

theorem zero_case (w x y z : K) (hP : 0 ≤ x * y) (h : qcl w x y z = 0) :
    OnAxis w x y z ∨ OnRay w x y z := by
  rw [orthant_pos] at h
  have n1 := sq_nn (w * w - x * y)
  have n2 := sq_nn (z * (x - y))
  have n3 := nn_mul (nn_mul (.inl two_pos) hP) (sq_nn (w - z))
  have z3 := right_zero (nn_add n1 n2) n3 h
  have h12 := left_zero (nn_add n1 n2) n3 h
  have z1 := sq_eq_zero (left_zero n1 n2 h12)
  have z2 := sq_eq_zero (right_zero n1 n2 h12)
  cases eq_or_ne (x * y) 0 with
  | inl e =>
    have hw : w = 0 := sq_eq_zero (stepc 1 z1 (stepc 1 e (ring_eq [w, x, y])))
    refine .inl ⟨hw, ?_⟩
    cases mul_eq_zero' z2 with
    | inl hz => cases mul_eq_zero' e with
      | inl hx => exact .inr (.inl ⟨hx, hz⟩)
      | inr hy => exact .inl ⟨hy, hz⟩
    | inr hxy =>
      have hx : x = y := lc1 [x, y] 1 hxy
      have hx0 : x = 0 := by
        rw [← hx] at e; exact sq_eq_zero e
      exact .inr (.inr ⟨hx0, hx.symm.trans hx0⟩)
  | inr e =>
    have hwz : w - z = 0 := (mul_eq_zero' z3).elim
      (fun e1 => absurd e1 (mul_ne (ne_of_pos two_pos) e)) sq_eq_zero
    have hzw : w = z := lc1 [w, z] 1 hwz
    have hz : z ≠ 0 := by
      intro hz
      rw [hzw, hz] at z1
      exact e (stepc (-1) z1 (ring_eq [x, y]))
    have hxy : x = y := lc1 [x, y] 1 ((mul_eq_zero' z2).elim (fun e1 => absurd e1 hz) id)
    refine .inr ?_
    subst hzw
    subst hxy
    have hsq : w * w = x * x := lc1 [w, x] 1 z1
    have hpos := pos_mul (sq_pos hz) (sq_pos hz)
    refine ⟨hsq, hsq, rfl, pos_of_eq hpos ?_⟩
    exact stepc (-(w * w)) hsq (ring_eq [w, x])

/-- The exact zero locus of `Q_CL`: the three axes together with the eight rays. -/
theorem zero_locus (w x y z : K) : qcl w x y z = 0 ↔ OnAxis w x y z ∨ OnRay w x y z := by
  constructor
  · intro h
    cases lt_or_ge (x * y) 0 with
    | inr hP => exact zero_case w x y z hP h
    | inl hP =>
      have h' : qcl w x (-y) (-z) = 0 := by
        rw [← h]; unfold qcl; exact ring_eq [w, x, y, z]
      have hP' : 0 ≤ x * -y := .inl (pos_of_eq (neg_pos hP) (ring_eq [x, y]))
      have nz : ∀ {a : K}, -a = 0 → a = 0 := fun {a} e => lc1 [a] (-1) e
      cases zero_case w x (-y) (-z) hP' h' with
      | inl h1 =>
        refine .inl ⟨h1.1, ?_⟩
        cases h1.2 with
        | inl h2 => exact .inl ⟨nz h2.1, nz h2.2⟩
        | inr h2 => cases h2 with
          | inl h2 => exact .inr (.inl ⟨h2.1, nz h2.2⟩)
          | inr h2 => exact .inr (.inr ⟨h2.1, nz h2.2⟩)
      | inr h1 =>
        exact .inr ⟨h1.1, h1.2.1.trans (ring_eq [y]), h1.2.2.1.trans (ring_eq [z]),
          pos_of_eq h1.2.2.2 (ring_eq [w, x, y, z])⟩
  · intro h
    cases h with
    | inl h =>
      obtain ⟨hw, h⟩ := h
      unfold qcl
      cases h with
      | inl h => rw [hw, h.1, h.2]; exact ring_eq [x]
      | inr h => cases h with
        | inl h => rw [hw, h.1, h.2]; exact ring_eq [y]
        | inr h => rw [hw, h.1, h.2]; exact ring_eq [z]
    | inr h =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      -- `(wxyz)^2 = (w^4)^2` and both are positive
      have hw : w ≠ 0 := by
        intro e; rw [e] at h4; exact ne_of_pos h4 (ring_eq [x, y, z])
      have hp : w * x * y * z = w * w * (w * w) := by
        refine sq_inj h4 (pos_mul (sq_pos hw) (sq_pos hw)) ?_
        refine stepc (-(w * w * (y * y) * (z * z))) h1 (stepc (-(w * w * (w * w) * (z * z))) h2
          (stepc (-(w * w * (w * w) * (w * w))) h3 (ring_eq [w, x, y, z])))
      unfold qcl
      rw [← h1, ← h2, ← h3, hp]
      exact ring_eq [w]

/-- Off the hyperplane `w = 0` the zeros are exactly the eight rays. -/
theorem zero_locus_off_hyperplane {w x y z : K} (hw : w ≠ 0) :
    qcl w x y z = 0 ↔ OnRay w x y z := by
  constructor
  · intro h
    exact ((zero_locus w x y z).1 h).elim (fun h1 => absurd h1.1 hw) id
  · intro h; exact (zero_locus w x y z).2 (.inr h)

/-- Counterexample to the eight-ray-only description: `(0, 1, 0, 0)` is a nonzero zero of `Q_CL`
which lies on none of the eight rays. -/
theorem axis_zero : qcl (0 : K) 1 0 0 = 0 ∧ ¬ OnRay (0 : K) 1 0 0 ∧ (1 : K) ≠ 0 := by
  refine ⟨?_, ?_, ne_of_pos one_pos⟩
  · unfold qcl; exact ring_eq []
  · intro h; exact ne_of_pos h.2.2.2 (ring_eq [])

/-- A sign is `1` or `-1`. -/
def IsSign (e : K) : Prop := e = 1 ∨ e = -1

/-- The set `OnRay` consists of the eight open rays through the sign vectors
`(e0, e1, e2, e0 e1 e2)`. -/
theorem eight_rays (w x y z : K) : OnRay w x y z ↔
    ∃ s e0 e1 e2 : K, 0 < s ∧ IsSign e0 ∧ IsSign e1 ∧ IsSign e2 ∧
      w = s * e0 ∧ x = s * e1 ∧ y = s * e2 ∧ z = s * (e0 * e1 * e2) := by
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    have hw : w ≠ 0 := by
      intro e; rw [e] at h4; exact ne_of_pos h4 (ring_eq [x, y, z])
    have absw : ∃ s e0 : K, 0 < s ∧ IsSign e0 ∧ w = s * e0 := by
      cases lt_or_ge 0 w with
      | inl h => exact ⟨w, 1, h, .inl rfl, ring_eq [w]⟩
      | inr h => cases h with
        | inl h => exact ⟨-w, -1, neg_pos h, .inr rfl, ring_eq [w]⟩
        | inr h => exact absurd h hw
    obtain ⟨s, e0, hs, he0, hws⟩ := absw
    have sq1 : ∀ {e : K}, IsSign e → e * e = 1 := fun he => by
      cases he with
      | inl h => rw [h]; exact ring_eq []
      | inr h => rw [h]; exact ring_eq []
    have root : ∀ {v : K}, w * w = v * v → ∃ e, IsSign e ∧ v = s * e := by
      intro v hv
      have h0 : (v - s) * (v + s) = 0 := by
        rw [hws] at hv
        exact stepc (-1) hv (stepc (s * s) (sq1 he0) (ring_eq [v, s, e0]))
      cases mul_eq_zero' h0 with
      | inl h => exact ⟨1, .inl rfl, lc1 [v, s] 1 h⟩
      | inr h => exact ⟨-1, .inr rfl, lc1 [v, s] 1 h⟩
    obtain ⟨e1, he1, hx⟩ := root h1
    obtain ⟨e2, he2, hy⟩ := root h2
    obtain ⟨e3, he3, hz⟩ := root h3
    refine ⟨s, e0, e1, e2, hs, he0, he1, he2, hws, hx, hy, ?_⟩
    rw [hz]
    rw [hws, hx, hy, hz] at h4
    have hs4 := pos_mul (pos_mul hs hs) (pos_mul hs hs)
    have h5 : 0 < e0 * e1 * e2 * e3 := pos_of_mul_pos hs4 (pos_of_eq h4 (ring_eq [s, e0, e1, e2, e3]))
    -- the product of the four signs is 1
    have h6 : e0 * e1 * e2 * e3 = 1 := by
      refine sq_inj h5 one_pos ?_
      refine stepc (e1 * e1 * (e2 * e2) * (e3 * e3)) (sq1 he0) (stepc (e2 * e2 * (e3 * e3)) (sq1 he1)
        (stepc (e3 * e3) (sq1 he2) (stepc 1 (sq1 he3) (ring_eq [e0, e1, e2, e3]))))
    refine stepc (s * (e0 * e1 * e2)) (sq1 he3) (stepc (-(s * e3)) h6 (ring_eq [s, e0, e1, e2, e3]))
  · intro ⟨s, e0, e1, e2, hs, he0, he1, he2, hw, hx, hy, hz⟩
    have sq1 : ∀ {e : K}, IsSign e → e * e = 1 := fun he => by
      cases he with
      | inl h => rw [h]; exact ring_eq []
      | inr h => rw [h]; exact ring_eq []
    have q0 := sq1 he0
    have q1 := sq1 he1
    have q2 := sq1 he2
    rw [hw, hx, hy, hz]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact stepc (s * s) q0 (stepc (-(s * s)) q1 (ring_eq [s, e0, e1]))
    · exact stepc (s * s) q0 (stepc (-(s * s)) q2 (ring_eq [s, e0, e2]))
    · refine stepc (s * s) q0 (stepc (-(s * s * (e1 * e1) * (e2 * e2))) q0
        (stepc (-(s * s * (e2 * e2))) q1 (stepc (-(s * s)) q2 (ring_eq [s, e0, e1, e2]))))
    · refine pos_of_eq (pos_mul (pos_mul hs hs) (pos_mul hs hs)) ?_
      refine stepc (s * s * (s * s) * (e1 * e1) * (e2 * e2)) q0
        (stepc (s * s * (s * s) * (e2 * e2)) q1 (stepc (s * s * (s * s)) q2 (ring_eq [s, e0, e1, e2])))

/-- Strict positivity: if `B, C, D > 0`, `A + B + C + D ≠ 0` and `eps > 0` then `Q_CL + eps R^2`
is positive at every nonzero point. -/
theorem strict_positivity {A B C D eps : K} (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hS : A + B + C + D ≠ 0) (he : 0 < eps) (w x y z : K)
    (hne : ¬ (w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < (QCL + eps • (Rgen A B C D * Rgen A B C D)).ev w x y z := by
  rw [ev_add, ev_smul, ev_mul, ev_QCL, ev_Rgen]
  have h0 := qcl_nonneg w x y z
  have hq : ∀ r : K, 0 ≤ eps * (r * r) := fun r => nn_mul (.inl he) (sq_nn r)
  show 0 < qcl w x y z + _
  cases h0 with
  | inl h0 => exact add_pos_nn h0 (hq _)
  | inr h0 =>
    refine add_nn_pos (.inr h0) (pos_mul he (sq_pos ?_))
    cases (zero_locus w x y z).1 h0.symm with
    | inl h =>
      obtain ⟨hw, h⟩ := h
      have key : ∀ {c v : K}, 0 < c → v ≠ 0 → c * (v * v) ≠ 0 := fun hc hv =>
        ne_of_pos (pos_mul hc (sq_pos hv))
      cases h with
      | inl h =>
        have hx : x ≠ 0 := fun e => hne ⟨hw, e, h.1, h.2⟩
        rw [hw, h.1, h.2]
        exact fun e => key hB hx (stepc 1 e (ring_eq [A, B, C, D, x]))
      | inr h => cases h with
        | inl h =>
          have hy : y ≠ 0 := fun e => hne ⟨hw, h.1, e, h.2⟩
          rw [hw, h.1, h.2]
          exact fun e => key hC hy (stepc 1 e (ring_eq [A, B, C, D, y]))
        | inr h =>
          have hz : z ≠ 0 := fun e => hne ⟨hw, h.1, h.2, e⟩
          rw [hw, h.1, h.2]
          exact fun e => key hD hz (stepc 1 e (ring_eq [A, B, C, D, z]))
    | inr h =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hw : w ≠ 0 := by
        intro e; rw [e] at h4; exact ne_of_pos h4 (ring_eq [x, y, z])
      rw [← h1, ← h2, ← h3]
      exact fun e => mul_ne hS (mul_ne hw hw) (stepc 1 e (ring_eq [A, B, C, D, w]))

/-- The explicit witness `A = -5/2`, `B = C = D = 1`: for *every* `eps > 0` the form
`Q_CL + eps R^2` is strictly positive away from the origin, yet it is not a sum of squares. -/
theorem persistent_witness (eps : K) (he : 0 < eps) :
    (∀ w x y z : K, ¬ (w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0) →
      0 < (QCL + eps • (Rgen (-(5 / 2) : K) 1 1 1 * Rgen (-(5 / 2) : K) 1 1 1)).ev w x y z) ∧
    ¬ IsSOS (QCL + eps • (Rgen (-(5 / 2) : K) 1 1 1 * Rgen (-(5 / 2) : K) 1 1 1)) := by
  have h2 := mul_inv' (ne_of_pos (two_pos (K := K)))
  constructor
  · refine strict_positivity one_pos one_pos one_pos ?_ he
    intro e
    exact ne_of_pos (inv_pos (two_pos (K := K))) (stepc 1 e (stepc 3 h2 (ring_eq [inv 2])))
  · have h := persistence_unnormalised (A := -(5 / 2)) (L := 3) one_pos one_pos one_pos
      (ring_eq [] : (3 : K) = 1 + 1 + 1) ?_ eps
    · have e : (1 : K) * 1 = 1 := ring_eq []
      rw [e] at h; exact h
    · apply le_of_sub_nonneg
      refine .inl (pos_of_eq one_pos ?_)
      exact stepc 10 h2 (ring_eq [inv 2])

/-- Unweighted form of the obstruction: no number of squares represents the witness, for any
`eps > 0`. -/
theorem persistent_witness_unweighted (eps : K) (he : 0 < eps) (k : Nat) :
    ¬ IsSqSum k (QCL + eps • (Rgen (-(5 / 2) : K) 1 1 1 * Rgen (-(5 / 2) : K) 1 1 1)) :=
  fun h => (persistent_witness eps he).2 h.isSOS

end ChoiLam
