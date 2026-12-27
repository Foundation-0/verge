import BlochSupercell.QuadratureAndThreshold
/-
Theorem Z1-B.3: the universal degree-2 gap bound, its attainment, and the exact benchmark depths.

Halves enter through an element `h` with `2 * h = 1`, and the golden ratio through `g` with
`g * g = g + 1`, `0 < g`. The gap certificates carry integer cofactors for these two relations.
-/
universe u

namespace BlochSupercell
open CSemi CRing ORing

section Identity
variable {K : Type u} [CRing K]

/-- The mean-one quadratic `1 + c_1 t + c_2 (2 t^2 - 1)`. -/
def quad (c1 c2 t : K) : K := 1 + c1 * t + c2 * (2 * t ^ 2 - 1)

theorem quad_eq_cosPolyEval (c1 c2 t : K) : cosPolyEval [c1, c2] t = quad c1 c2 t :=
  show 1 + (c1 * t + (c2 * (2 * t * t - 1) + 0)) = 1 + c1 * t + c2 * (2 * t ^ 2 - 1) from
    ring_eq [c1, c2, t]

/-- Every mean-one polynomial of degree `≤ 2` is a `quad`. -/
theorem cosPolyEval_deg2 : ∀ {c : List K}, c.length ≤ 2 →
    ∃ c1 c2 : K, ∀ t, cosPolyEval c t = quad c1 c2 t
  | [], _ => ⟨0, 0, fun t =>
      show (1 : K) + 0 = 1 + 0 * t + 0 * (2 * t ^ 2 - 1) from ring_eq [t]⟩
  | [a], _ => ⟨a, 0, fun t =>
      show 1 + (a * t + 0) = 1 + a * t + 0 * (2 * t ^ 2 - 1) from ring_eq [a, t]⟩
  | [a, b], _ => ⟨a, b, fun t => quad_eq_cosPolyEval a b t⟩
  | _ :: _ :: _ :: _, h =>
    absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) (Nat.not_succ_le_zero _)

/-- Universal degree-2 dual identity over any commutative ring. -/
theorem deg2_gap_dual_identity (c1 c2 a b t : K) :
    (b - a) * (2 * a * b + 1) * quad c1 c2 t + 2 * (b - a) * (b - t) * (t - a)
      = (b - t) * (2 * b * t + 1) * quad c1 c2 a + (t - a) * (2 * a * t + 1) * quad c1 c2 b := by
  unfold quad; exact ring_eq [a, b, t, c1, c2]
end Identity

section Bound
variable {K : Type u} [ORing K]

/-- `S` is a finite screen, `D` its exact worst blind-spot depth over mean-one polynomials of
degree `≤ d`: every passing curve stays `≥ -D` on `[-1, 1]`, and some passing curve reaches `-D`. -/
def IsWorstDepth (d : Nat) (S : List K) (D : K) : Prop :=
  (∀ c : List K, c.length ≤ d → (∀ x, x ∈ S → 0 ≤ cosPolyEval c x) →
    ∀ t, -1 ≤ t → t ≤ 1 → -D ≤ cosPolyEval c t) ∧
  ∃ (c : List K) (t : K), c.length ≤ d ∧ (∀ x, x ∈ S → 0 ≤ cosPolyEval c x) ∧
    -1 ≤ t ∧ t ≤ 1 ∧ cosPolyEval c t = -D

theorem half_pos {h : K} (hh : 2 * h = 1) : 0 < h :=
  pos_of_mul two_pos (by rw [hh]; exact zero_lt_one)

theorem pow_pos {a : K} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (pow_pos ha n) ha

theorem forall_mem_cons {α : Type u} {P : α → Prop} {a : α} {l : List α} (h : P a)
    (h' : ∀ x, x ∈ l → P x) : ∀ x, x ∈ a :: l → P x
  | _, .head _ => h
  | x, .tail _ hx => h' x hx

theorem forall_mem_nil {α : Type u} {P : α → Prop} : ∀ x, x ∈ ([] : List α) → P x :=
  fun _ h => nomatch h

/-- Membership survives appending a list. -/
theorem mem_append_left' {α : Type u} {x : α} (t : List α) : ∀ {l : List α}, x ∈ l → x ∈ l ++ t
  | _, .head _ => .head _
  | _, .tail _ h => .tail _ (mem_append_left' t h)

/-- Same-sign endpoints keep `a t` and `b t` nonnegative inside the gap. -/
theorem same_sign_gap {a b t : K} (hab : 0 ≤ a * b) (h1 : a ≤ t) (h2 : t ≤ b) :
    0 ≤ a * t ∧ 0 ≤ b * t := by
  cases lt_or_le a 0 with
  | inr ha =>
    have ht := le_trans ha h1
    exact ⟨mul_nonneg ha ht, mul_nonneg (le_trans ht h2) ht⟩
  | inl ha =>
    have hb : b ≤ 0 := by
      cases lt_or_le 0 b with
      | inr hb => exact hb
      | inl hb =>
        have h3 := mul_pos (sub_pos ha) hb
        exact absurd hab (not_le_of_lt (lt_shift [a, b] h3))
    have ht := sub_nonneg (le_trans h2 hb)
    exact ⟨le_shift [a, t] (mul_nonneg (le_of_lt (sub_pos ha)) ht),
      le_shift [b, t] (mul_nonneg (sub_nonneg hb) ht)⟩

/-- Universal degree-2 gap bound, `p(t) ≥ -(b - a)^2 / (2 (2 a b + 1))`, in cleared form. -/
theorem deg2_gap_lower_bound {c1 c2 a b t : K} (hlt : a < b) (h1 : a ≤ t) (h2 : t ≤ b)
    (hab : 0 ≤ a * b) (pa : 0 ≤ quad c1 c2 a) (pb : 0 ≤ quad c1 c2 b) :
    0 ≤ 2 * (2 * a * b + 1) * quad c1 c2 t + (b - a) ^ 2 := by
  obtain ⟨s1, s2⟩ := same_sign_gap hab h1 h2
  have u1 := sub_nonneg h1
  have u2 := sub_nonneg h2
  have v1 : 0 ≤ 2 * b * t + 1 := le_shift [b, t] (add_nonneg (add_nonneg s2 s2) zero_le_one)
  have v2 : 0 ≤ 2 * a * t + 1 := le_shift [a, t] (add_nonneg (add_nonneg s1 s1) zero_le_one)
  have e := deg2_gap_dual_identity c1 c2 a b t
  have r := add_nonneg (mul_nonneg (mul_nonneg u2 v1) pa) (mul_nonneg (mul_nonneg u1 v2) pb)
  rw [← e] at r
  have r2 : 0 ≤ (2 * a * b + 1) * quad c1 c2 t + 2 * (b - t) * (t - a) := by
    refine nonneg_of_mul (sub_pos hlt) ?_
    exact le_shift [a, b, t, quad c1 c2 t] r
  exact le_shift [a, b, t, quad c1 c2 t]
    (add_nonneg (add_nonneg r2 r2) (sq_nonneg (2 * t - a - b)))

/-- The gap bound with a named depth `D ≥ (b - a)^2 / (2 (2 a b + 1))`. -/
theorem deg2_gap_depth {c1 c2 a b t D : K} (hlt : a < b) (hab : 0 ≤ a * b) (h1 : a ≤ t)
    (h2 : t ≤ b) (hD : (b - a) ^ 2 ≤ 2 * (2 * a * b + 1) * D) (pa : 0 ≤ quad c1 c2 a)
    (pb : 0 ≤ quad c1 c2 b) : -D ≤ quad c1 c2 t := by
  have h3 := deg2_gap_lower_bound hlt h1 h2 hab pa pb
  have h4 : 0 < 2 * (2 * a * b + 1) :=
    mul_pos two_pos (lt_shift [a, b] (add_pos zero_lt_one (add_nonneg hab hab)))
  refine le_of_mul_le h4 ?_
  exact le_shift [a, b, D, quad c1 c2 t] (add_nonneg h3 (sub_nonneg hD))

/-- Exact attainment: with `w = 1 / (2 a b + 1) > 0`, the mean-one quadratic
`q = quad (-2 w (a + b)) w = 2 w (t - a)(t - b)` is nonnegative off `(a, b)` and reaches
`-(b - a)^2 / (2 (2 a b + 1))` at the midpoint. -/
theorem deg2_gap_attained {a b w : K} (hlt : a < b) (hpos : 0 < 2 * a * b + 1)
    (hw : w * (2 * a * b + 1) = 1) :
    (∀ t, quad (-(2 * w * (a + b))) w t = 2 * w * (t - a) * (t - b)) ∧
    (∀ x, x ≤ a ∨ b ≤ x → 0 ≤ quad (-(2 * w * (a + b))) w x) ∧
    (∀ m, 2 * m = a + b →
      2 * (2 * a * b + 1) * quad (-(2 * w * (a + b))) w m = -((b - a) ^ 2)) := by
  have e1 : ∀ t, quad (-(2 * w * (a + b))) w t = 2 * w * (t - a) * (t - b) := by
    intro t; unfold quad; exact lc1 [a, b, w, t] (-1) hw
  have hw0 : 0 < w := by
    refine pos_of_mul hpos ?_
    rw [show (2 * a * b + 1) * w = w * (2 * a * b + 1) from mul_comm _ _, hw]; exact zero_lt_one
  refine ⟨e1, fun x hx => ?_, fun m hm => ?_⟩
  · rw [e1]
    have hw2 := mul_nonneg (le_of_lt (two_pos (K := K))) (le_of_lt hw0)
    cases hx with
    | inl hx =>
      have h1 := sub_nonneg hx
      have h2 := sub_nonneg (le_trans hx (le_of_lt hlt))
      exact le_shift [a, b, w, x] (mul_nonneg (mul_nonneg hw2 h1) h2)
    | inr hx =>
      have h1 := sub_nonneg hx
      have h2 := sub_nonneg (le_trans (le_of_lt hlt) hx)
      exact mul_nonneg (mul_nonneg hw2 h2) h1
  · rw [e1]
    have e2 : 2 * (2 * a * b + 1) * (2 * w * (m - a) * (m - b))
        = (w * (2 * a * b + 1)) * ((2 * m - 2 * a) * (2 * m - 2 * b)) := ring_eq [a, b, w, m]
    rw [e2, hw, hm]; exact ring_eq [a, b]

/-- The same attainment over any commutative ring, cleared by `2 a b + 1`. -/
theorem deg2_gap_attained_cleared {K : Type u} [CRing K] (a b t : K) :
    (2 * a * b + 1) * 1 + (-(2 * (a + b))) * t + 1 * (2 * t ^ 2 - 1) = 2 * (t - a) * (t - b) :=
  ring_eq [a, b, t]

/-! ### `d = 2`, `P = 4`: depth `1/2` -/

/-- `{4}` (hence also `{1, 2, 3, 4}`): every passing quadratic is `≥ -1/2`. -/
theorem deg2_P4_upper {h : K} (hh : 2 * h = 1) {c : List K} (hc : c.length ≤ 2)
    (hS : ∀ x, x ∈ [1, 0, (-1)] → 0 ≤ cosPolyEval c x) {t : K} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    -(h) ≤ cosPolyEval c t := by
  obtain ⟨c1, c2, e⟩ := cosPolyEval_deg2 hc
  rw [e]
  have hh0 := half_pos hh
  have n0 : 0 ≤ quad c1 c2 (-1) := by rw [← e]; exact hS _ (.tail _ (.tail _ (.head _)))
  have n1 : 0 ≤ quad c1 c2 0 := by rw [← e]; exact hS _ (.tail _ (.head _))
  have n2 : 0 ≤ quad c1 c2 1 := by rw [← e]; exact hS _ (.head _)
  cases lt_or_le t 0 with
  | inl k =>
    exact deg2_gap_depth (a := (-1)) (b := 0)
      (lt_lcx1 [h] (0) hh (nat_pos 0))
      (le_lcx1 [h] (0) hh (le_refl 0))
      h1 (le_of_lt k)
      (le_lcx1 [h] (1) hh (le_refl 0)) n0 n1
  | inr k1 =>
    exact deg2_gap_depth (a := 0) (b := 1)
        (lt_lcx1 [h] (0) hh (nat_pos 0))
        (le_lcx1 [h] (0) hh (le_refl 0))
        k1 h2
        (le_lcx1 [h] (1) hh (le_refl 0)) n1 n2

/-- `1 - 2 T_1 + T_2 = 2 t (t - 1)` passes `{1, 2, 3, 4}` and equals `-1/2` at `t = 1/2`. -/
theorem deg2_P4_attained {h : K} (hh : 2 * h = 1) :
    (∀ t : K, cosPolyEval [-2, 1] t = 2 * t * (t - 1)) ∧
    (∀ x, x ∈ [1, 0, -1, -h] → 0 ≤ cosPolyEval [-2, 1] x) ∧ cosPolyEval [-2, 1] h = -h := by
  have e : ∀ t : K, cosPolyEval [-2, 1] t = 2 * t * (t - 1) := fun t => by
    rw [quad_eq_cosPolyEval]; unfold quad; exact ring_eq [t]
  have hh0 := half_pos hh
  refine ⟨e, forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_
    (forall_mem_cons ?_ forall_mem_nil))), ?_⟩
  · rw [e]; exact le_shift [] (le_refl (0 : K))
  · rw [e]; exact le_shift [] (le_refl (0 : K))
  · rw [e]; exact le_shift [] (nat_nonneg (K := K) 4)
  · rw [e]; exact le_shift [h] (le_of_lt (add_pos (mul_pos two_pos (mul_pos hh0 hh0))
      (add_nonneg (le_of_lt hh0) (le_of_lt hh0))))
  · rw [e]; exact lc1 [h] h hh

/-- Exact depth `1/2` for `{1, 2, 3, 4}` (nodes `1, 0, -1, -1/2`) and for `{4}` alone. -/
theorem deg2_P4_depth {h : K} (hh : 2 * h = 1) :
    IsWorstDepth 2 [1, 0, -1, -h] h ∧ IsWorstDepth 2 [1, 0, -1] h := by
  obtain ⟨_, a2, a3⟩ := deg2_P4_attained hh
  have hh0 := half_pos hh
  have r1 : (-1 : K) ≤ h := le_shift [h] (le_of_lt (add_pos hh0 zero_le_one))
  have r2 : h ≤ 1 := le_lcx1 [h] (-1) hh (le_of_lt hh0)
  have sub : ∀ x, x ∈ [1, 0, -1] → x ∈ [1, 0, -1, -h] := fun x hx =>
    mem_append_left' [-h] hx
  exact ⟨⟨fun c hc hS t h1 h2 => deg2_P4_upper hh hc (fun x hx => hS x (sub x hx)) h1 h2,
      [-2, 1], h, Nat.le_refl 2, a2, r1, r2, a3⟩,
    ⟨fun c hc hS t h1 h2 => deg2_P4_upper hh hc hS h1 h2,
      [-2, 1], h, Nat.le_refl 2, fun x hx => a2 x (sub x hx), r1, r2, a3⟩⟩

/-! ### `d = 2`, `{1, ..., 6}`: depth `1/8` -/

/-- `{1, ..., 6}`: every passing quadratic is `≥ -1/8`. Only the nodes `-1, -1/2, 0, 1/2, 1` are used. -/
theorem deg2_P6_upper {h : K} (hh : 2 * h = 1) {c : List K} (hc : c.length ≤ 2)
    (hS : ∀ x, x ∈ [1, 0, (-1), (-h), h] → 0 ≤ cosPolyEval c x) {t : K} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    -(h ^ 3) ≤ cosPolyEval c t := by
  obtain ⟨c1, c2, e⟩ := cosPolyEval_deg2 hc
  rw [e]
  have hh0 := half_pos hh
  have n0 : 0 ≤ quad c1 c2 (-1) := by rw [← e]; exact hS _ (.tail _ (.tail _ (.head _)))
  have n1 : 0 ≤ quad c1 c2 (-h) := by rw [← e]; exact hS _ (.tail _ (.tail _ (.tail _ (.head _))))
  have n2 : 0 ≤ quad c1 c2 0 := by rw [← e]; exact hS _ (.tail _ (.head _))
  have n3 : 0 ≤ quad c1 c2 h := by rw [← e]; exact hS _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have n4 : 0 ≤ quad c1 c2 1 := by rw [← e]; exact hS _ (.head _)
  cases lt_or_le t (-h) with
  | inl k =>
    exact deg2_gap_depth (a := (-1)) (b := (-h))
      (lt_lcx1 [h] (-1) hh (mul_pos hh0 (nat_pos 0)))
      (le_lcx1 [h] (0) hh (le_of_lt (mul_pos hh0 (nat_pos 0))))
      h1 (le_of_lt k)
      (le_lcx1 [h] (X 0^2 + 1) hh (le_of_lt (mul_pos (pow_pos hh0 4) (nat_pos 3)))) n0 n1
  | inr k1 =>
    cases lt_or_le t 0 with
    | inl k =>
      exact deg2_gap_depth (a := (-h)) (b := 0)
        (lt_lcx1 [h] (0) hh (mul_pos hh0 (nat_pos 0)))
        (le_lcx1 [h] (0) hh (le_refl 0))
        k1 (le_of_lt k)
        (le_lcx1 [h] (X 0^2) hh (le_refl 0)) n1 n2
    | inr k2 =>
      cases lt_or_le t h with
      | inl k =>
        exact deg2_gap_depth (a := 0) (b := h)
          (lt_lcx1 [h] (0) hh (mul_pos hh0 (nat_pos 0)))
          (le_lcx1 [h] (0) hh (le_refl 0))
          k2 (le_of_lt k)
          (le_lcx1 [h] (X 0^2) hh (le_refl 0)) n2 n3
      | inr k3 =>
        exact deg2_gap_depth (a := h) (b := 1)
            (lt_lcx1 [h] (-1) hh (mul_pos hh0 (nat_pos 0)))
            (le_lcx1 [h] (0) hh (le_of_lt (mul_pos hh0 (nat_pos 0))))
            k3 h2
            (le_lcx1 [h] (X 0^2 + 1) hh (le_of_lt (mul_pos (pow_pos hh0 4) (nat_pos 3)))) n3 n4

/-- `1 + T_1 + T_2 = 2 t (t + 1/2)` passes `{1, ..., 6}` and equals `-1/8` at `t = -1/4`. -/
theorem deg2_P6_attained {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    (∀ t : K, cosPolyEval [1, 1] t = 2 * t * (t + h)) ∧
    (∀ x, x ∈ [1, 0, -1, -h, h, (g - 1) * h, -(g * h)] → 0 ≤ cosPolyEval [1, 1] x) ∧
    cosPolyEval [1, 1] (-(h * h)) = -(h ^ 3) := by
  have e : ∀ t : K, cosPolyEval [1, 1] t = 2 * t * (t + h) := fun t => by
    rw [quad_eq_cosPolyEval]; unfold quad; exact lc1 [t, h] (-t) hh
  have hh0 := half_pos hh
  have hg1 := golden_one_lt hg h0
  have right : ∀ x : K, 0 ≤ x → 0 ≤ 2 * x * (x + h) := fun x hx =>
    mul_nonneg (mul_nonneg (le_of_lt two_pos) hx) (add_nonneg hx (le_of_lt hh0))
  have left : ∀ x : K, 0 ≤ -x - h → 0 ≤ 2 * x * (x + h) := fun x hx =>
    le_shift [x, h] (mul_nonneg (mul_nonneg (le_of_lt two_pos) (add_nonneg hx (le_of_lt hh0))) hx)
  refine ⟨e, forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_
    (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ forall_mem_nil)))))), ?_⟩
  · rw [e]; exact right _ zero_le_one
  · rw [e]; exact right _ (le_refl 0)
  · rw [e]; exact left _ (le_lcx1 [h] (-1) hh (le_of_lt hh0))
  · rw [e]; exact left _ (le_shift [h] (le_refl (0 : K)))
  · rw [e]; exact right _ (le_of_lt hh0)
  · rw [e]; exact right _ (le_of_lt (mul_pos (sub_pos hg1) hh0))
  · rw [e]; exact left _ (le_shift [g, h] (le_of_lt (mul_pos (sub_pos hg1) hh0)))
  · rw [e]; exact lc1 [h] (h ^ 3) hh

/-- Exact depth `1/8` for the six-period cumulative screen. -/
theorem deg2_P6_depth {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    IsWorstDepth 2 [1, 0, -1, -h, h, (g - 1) * h, -(g * h)] (h ^ 3) := by
  obtain ⟨_, a2, a3⟩ := deg2_P6_attained hg h0 hh
  have hh0 := half_pos hh
  have hq := mul_pos hh0 hh0
  refine ⟨fun c hc hS t h1 h2 => deg2_P6_upper hh hc (fun x hx => hS x
      (mem_append_left' [(g - 1) * h, -(g * h)] hx)) h1 h2,
    [1, 1], -(h * h), Nat.le_refl 2, a2, ?_, ?_, a3⟩
  · exact le_lcx1 [h] (-(X 0 + 1)) hh (le_of_lt (add_pos hh0 (le_of_lt (mul_pos hh0 hh0))))
  · exact le_shift [h] (le_of_lt (add_pos hq zero_le_one))

/-! ### `d = 2`, `{1, ..., 5}`: depth `5 (sqrt 5 - 2) / 8 = 5 (2 phi - 3) / 8` -/

/-- `{1, ..., 5}`: every passing quadratic is `≥ -5 (2 phi - 3) / 8`. -/
theorem deg2_P5_cum_upper {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {c : List K} (hc : c.length ≤ 2)
    (hS : ∀ x, x ∈ [1, 0, (-1), (-h), ((g - 1) * h), (-(g * h))] → 0 ≤ cosPolyEval c x) {t : K} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    -(5 * (2 * g - 3) * h ^ 3) ≤ cosPolyEval c t := by
  obtain ⟨c1, c2, e⟩ := cosPolyEval_deg2 hc
  rw [e]
  have hh0 := half_pos hh
  have n0 : 0 ≤ quad c1 c2 (-1) := by rw [← e]; exact hS _ (.tail _ (.tail _ (.head _)))
  have n1 : 0 ≤ quad c1 c2 (-(g * h)) := by rw [← e]; exact hS _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have n2 : 0 ≤ quad c1 c2 (-h) := by rw [← e]; exact hS _ (.tail _ (.tail _ (.tail _ (.head _))))
  have n3 : 0 ≤ quad c1 c2 0 := by rw [← e]; exact hS _ (.tail _ (.head _))
  have n4 : 0 ≤ quad c1 c2 ((g - 1) * h) := by rw [← e]; exact hS _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have n5 : 0 ≤ quad c1 c2 1 := by rw [← e]; exact hS _ (.head _)
  cases lt_or_le t (-(g * h)) with
  | inl k =>
    exact deg2_gap_depth (a := (-1)) (b := (-(g * h)))
      (lt_lcx2 [g, h] (0) (-1) hg hh
        (mul_pos hh0 (sub_pos (golden_lt_nat hg h0 1 2))))
      (le_lcx2 [g, h] (0) (0) hg hh
        (mul_nonneg (le_of_lt hh0) (le_of_lt (mul_pos (nat_pos 0) h0))))
      h1 (le_of_lt k)
      (le_lcx2 [g, h] (36*X 1^4) (2*X 0^2*X 1^3 + X 0^2*X 1^2 - 28*X 0*X 1^3 - 4*X 0*X 1^2 - 2*X 0*X 1 + 38*X 1^3 + 4*X 1^2 + 2*X 1 + 1) hg hh
        (mul_nonneg (le_of_lt (pow_pos hh0 4)) (le_of_lt (sub_pos (nat_lt_golden hg h0 32 40))))) n0 n1
  | inr k1 =>
    cases lt_or_le t (-h) with
    | inl k =>
      exact deg2_gap_depth (a := (-(g * h))) (b := (-h))
        (lt_lcx2 [g, h] (0) (0) hg hh
          (mul_pos hh0 (sub_pos (nat_lt_golden hg h0 1 1))))
        (le_lcx2 [g, h] (0) (0) hg hh
          (mul_nonneg (le_of_lt (pow_pos hh0 2)) (le_of_lt (mul_pos (nat_pos 0) h0))))
        k1 (le_of_lt k)
        (le_lcx2 [g, h] (32*X 1^5) (4*X 0^2*X 1^4 + 2*X 0^2*X 1^3 + X 0^2*X 1^2 - 48*X 0*X 1^4 - 24*X 0*X 1^3 - 2*X 0*X 1^2 + 64*X 1^4 + 32*X 1^3 + X 1^2) hg hh
          (mul_nonneg (le_of_lt (pow_pos hh0 5)) (le_of_lt (sub_pos (nat_lt_golden hg h0 68 96))))) n1 n2
    | inr k2 =>
      cases lt_or_le t 0 with
      | inl k =>
        exact deg2_gap_depth (a := (-h)) (b := 0)
          (lt_lcx2 [g, h] (0) (0) hg hh
            (mul_pos hh0 (nat_pos 0)))
          (le_lcx2 [g, h] (0) (0) hg hh
            (le_refl 0))
          k2 (le_of_lt k)
          (le_lcx2 [g, h] (0) (X 1^2) hg hh
            (mul_nonneg (le_of_lt (pow_pos hh0 3)) (le_of_lt (sub_pos (nat_lt_golden hg h0 20 32))))) n2 n3
      | inr k3 =>
        cases lt_or_le t ((g - 1) * h) with
        | inl k =>
          exact deg2_gap_depth (a := 0) (b := ((g - 1) * h))
            (lt_lcx2 [g, h] (0) (0) hg hh
              (mul_pos hh0 (sub_pos (nat_lt_golden hg h0 1 1))))
            (le_lcx2 [g, h] (0) (0) hg hh
              (le_refl 0))
            k3 (le_of_lt k)
            (le_lcx2 [g, h] (-2*X 1^3) (X 0^2*X 1^2 - 2*X 0*X 1^2 + X 1^2) hg hh
              (mul_nonneg (le_of_lt (pow_pos hh0 3)) (le_of_lt (sub_pos (nat_lt_golden hg h0 22 34))))) n3 n4
        | inr k4 =>
          exact deg2_gap_depth (a := ((g - 1) * h)) (b := 1)
              (lt_lcx2 [g, h] (0) (-1) hg hh
                (mul_pos hh0 (sub_pos (golden_lt_nat hg h0 1 3))))
              (le_lcx2 [g, h] (0) (0) hg hh
                (mul_nonneg (le_of_lt hh0) (le_of_lt (sub_pos (nat_lt_golden hg h0 1 1)))))
              k4 h2
              (le_lcx2 [g, h] (36*X 1^4) (2*X 0^2*X 1^3 + X 0^2*X 1^2 - 32*X 0*X 1^3 - 6*X 0*X 1^2 - 2*X 0*X 1 + 48*X 1^3 + 9*X 1^2 + 4*X 1 + 1) hg hh
                (le_refl 0)) n4 n5

/-- `1 - phi T_1 + (phi - 1) T_2` passes `{1, ..., 5}` and reaches `-5 (2 phi - 3) / 8` at
`t = (3 + sqrt 5) / 8 = (1 + phi) / 4`. -/
theorem deg2_P5_cum_attained {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    (∀ x, x ∈ [1, 0, (-1), (-h), ((g - 1) * h), (-(g * h))] → 0 ≤ cosPolyEval [-g, g - 1] x) ∧
    cosPolyEval [-g, g - 1] ((1 + g) * h ^ 2) = -(5 * (2 * g - 3) * h ^ 3) := by
  have hh0 := half_pos hh
  refine ⟨forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_nil)))))), ?_⟩
  · rw [quad_eq_cosPolyEval]; unfold quad
    exact le_lcx2 [g, h] (0) (0) hg hh
          (le_refl 0)
  · rw [quad_eq_cosPolyEval]; unfold quad
    exact le_lcx2 [g, h] (0) (0) hg hh
          (le_of_lt (sub_pos (golden_lt_nat hg h0 1 2)))
  · rw [quad_eq_cosPolyEval]; unfold quad
    exact le_lcx2 [g, h] (0) (0) hg hh
          (le_of_lt (mul_pos (nat_pos 1) h0))
  · rw [quad_eq_cosPolyEval]; unfold quad
    exact le_lcx2 [g, h] (0) (X 0*X 1 + X 0 - 4*X 1 - 2) hg hh
          (mul_nonneg (le_of_lt (pow_pos hh0 2)) (le_of_lt (nat_pos 5)))
  · rw [quad_eq_cosPolyEval]; unfold quad
    exact le_lcx2 [g, h] (2*X 0*X 1^2 - 6*X 1^2) (X 0^2*X 1 + X 0*X 1 + X 0 - 4*X 1 - 2) hg hh
          (le_refl 0)
  · rw [quad_eq_cosPolyEval]; unfold quad
    exact le_lcx2 [g, h] (2*X 0*X 1^2 + 2*X 1^2) (-X 0^2*X 1 + 2*X 0*X 1 + X 0 - 4*X 1 - 2) hg hh
          (mul_nonneg (le_of_lt (pow_pos hh0 2)) (le_of_lt (nat_pos 9)))
  · rw [quad_eq_cosPolyEval]; unfold quad
    exact lcx2 [g, h] (2*X 0*X 1^4) (2*X 0^2*X 1^3 + X 0^2*X 1^2 + 5*X 0*X 1^2 + 2*X 0*X 1 + X 0 - X 1^3 - 8*X 1^2 - 4*X 1 - 2) hg hh

/-- Exact depth `5 (sqrt 5 - 2) / 8` for `{1, ..., 5}`. -/
theorem deg2_P5_cum_depth {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    IsWorstDepth 2 [1, 0, -1, -h, (g - 1) * h, -(g * h)] (5 * (2 * g - 3) * h ^ 3) := by
  obtain ⟨a1, a2⟩ := deg2_P5_cum_attained hg h0 hh
  have hh0 := half_pos hh
  exact ⟨fun c hc hS t h1 h2 => deg2_P5_cum_upper hg h0 hh hc hS h1 h2,
    [-g, g - 1], (1 + g) * h ^ 2, Nat.le_refl 2, a1,
    le_lcx2 [g, h] (0) (-2*X 1 - 1) hg hh
      (mul_nonneg (le_of_lt (pow_pos hh0 2)) (le_of_lt (add_pos (mul_pos (nat_pos 0) h0) (nat_nonneg 5)))),
    le_lcx2 [g, h] (0) (-2*X 1 - 1) hg hh
      (mul_nonneg (le_of_lt (pow_pos hh0 2)) (le_of_lt (sub_pos (golden_lt_nat hg h0 1 3)))), a2⟩

/-! ### `d = 2`, `{4, 5}`: depth `phi^2 / 8 = (3 + sqrt 5) / 16` -/

/-- `{4, 5}`: every passing quadratic is `≥ -phi^2 / 8`. -/
theorem deg2_P5_adj_upper {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {c : List K} (hc : c.length ≤ 2)
    (hS : ∀ x, x ∈ [1, 0, (-1), ((g - 1) * h), (-(g * h))] → 0 ≤ cosPolyEval c x) {t : K} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    -(g ^ 2 * h ^ 3) ≤ cosPolyEval c t := by
  obtain ⟨c1, c2, e⟩ := cosPolyEval_deg2 hc
  rw [e]
  have hh0 := half_pos hh
  have n0 : 0 ≤ quad c1 c2 (-1) := by rw [← e]; exact hS _ (.tail _ (.tail _ (.head _)))
  have n1 : 0 ≤ quad c1 c2 (-(g * h)) := by rw [← e]; exact hS _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have n2 : 0 ≤ quad c1 c2 0 := by rw [← e]; exact hS _ (.tail _ (.head _))
  have n3 : 0 ≤ quad c1 c2 ((g - 1) * h) := by rw [← e]; exact hS _ (.tail _ (.tail _ (.tail _ (.head _))))
  have n4 : 0 ≤ quad c1 c2 1 := by rw [← e]; exact hS _ (.head _)
  cases lt_or_le t (-(g * h)) with
  | inl k =>
    exact deg2_gap_depth (a := (-1)) (b := (-(g * h)))
      (lt_lcx2 [g, h] (0) (-1) hg hh
        (mul_pos hh0 (sub_pos (golden_lt_nat hg h0 1 2))))
      (le_lcx2 [g, h] (0) (0) hg hh
        (mul_nonneg (le_of_lt hh0) (le_of_lt (mul_pos (nat_pos 0) h0))))
      h1 (le_of_lt k)
      (le_lcx2 [g, h] (4*X 0*X 1^4 + 4*X 1^4) (X 0^2*X 1^2 - 8*X 0*X 1^3 - 4*X 0*X 1^2 - 2*X 0*X 1 + 8*X 1^3 + 4*X 1^2 + 2*X 1 + 1) hg hh
        (mul_nonneg (le_of_lt (pow_pos hh0 4)) (le_of_lt (sub_pos (nat_lt_golden hg h0 24 12))))) n0 n1
  | inr k1 =>
    cases lt_or_le t 0 with
    | inl k =>
      exact deg2_gap_depth (a := (-(g * h))) (b := 0)
        (lt_lcx2 [g, h] (0) (0) hg hh
          (mul_pos hh0 (mul_pos (nat_pos 0) h0)))
        (le_lcx2 [g, h] (0) (0) hg hh
          (le_refl 0))
        k1 (le_of_lt k)
        (le_lcx2 [g, h] (0) (X 0^2*X 1^2) hg hh
          (le_refl 0)) n1 n2
    | inr k2 =>
      cases lt_or_le t ((g - 1) * h) with
      | inl k =>
        exact deg2_gap_depth (a := 0) (b := ((g - 1) * h))
          (lt_lcx2 [g, h] (0) (0) hg hh
            (mul_pos hh0 (sub_pos (nat_lt_golden hg h0 1 1))))
          (le_lcx2 [g, h] (0) (0) hg hh
            (le_refl 0))
          k2 (le_of_lt k)
          (le_lcx2 [g, h] (0) (X 0^2*X 1^2 - 2*X 0*X 1^2 + X 1^2) hg hh
            (mul_nonneg (le_of_lt (pow_pos hh0 3)) (le_of_lt (sub_pos (nat_lt_golden hg h0 4 2))))) n2 n3
      | inr k3 =>
        exact deg2_gap_depth (a := ((g - 1) * h)) (b := 1)
            (lt_lcx2 [g, h] (0) (-1) hg hh
              (mul_pos hh0 (sub_pos (golden_lt_nat hg h0 1 3))))
            (le_lcx2 [g, h] (0) (0) hg hh
              (mul_nonneg (le_of_lt hh0) (le_of_lt (sub_pos (nat_lt_golden hg h0 1 1)))))
            k3 h2
            (le_lcx2 [g, h] (4*X 0*X 1^4) (X 0^2*X 1^2 - 12*X 0*X 1^3 - 6*X 0*X 1^2 - 2*X 0*X 1 + 18*X 1^3 + 9*X 1^2 + 4*X 1 + 1) hg hh
              (mul_nonneg (le_of_lt (pow_pos hh0 4)) (le_of_lt (sub_pos (nat_lt_golden hg h0 28 36))))) n3 n4

/-- `1 + phi T_1 + T_2 = 2 t^2 + phi t` passes `{4, 5}` and reaches `-phi^2 / 8` at `t = -phi / 4`. -/
theorem deg2_P5_adj_attained {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    (∀ x, x ∈ [1, 0, (-1), ((g - 1) * h), (-(g * h))] → 0 ≤ cosPolyEval [g, 1] x) ∧
    cosPolyEval [g, 1] (-(g * h ^ 2)) = -(g ^ 2 * h ^ 3) := by
  have hh0 := half_pos hh
  refine ⟨forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_nil))))), ?_⟩
  · rw [quad_eq_cosPolyEval]; unfold quad
    exact le_lcx2 [g, h] (0) (0) hg hh
          (le_of_lt (add_pos (mul_pos (nat_pos 0) h0) (nat_nonneg 2)))
  · rw [quad_eq_cosPolyEval]; unfold quad
    exact le_lcx2 [g, h] (0) (0) hg hh
          (le_refl 0)
  · rw [quad_eq_cosPolyEval]; unfold quad
    exact le_lcx2 [g, h] (0) (0) hg hh
          (le_of_lt (sub_pos (golden_lt_nat hg h0 1 2)))
  · rw [quad_eq_cosPolyEval]; unfold quad
    exact le_lcx2 [g, h] (4*X 1^2) (-X 0^2*X 1 + X 0*X 1) hg hh
          (mul_nonneg (le_of_lt (pow_pos hh0 2)) (le_of_lt (sub_pos (golden_lt_nat hg h0 2 6))))
  · rw [quad_eq_cosPolyEval]; unfold quad
    exact le_lcx2 [g, h] (0) (X 0^2*X 1) hg hh
          (le_refl 0)
  · rw [quad_eq_cosPolyEval]; unfold quad
    exact lcx2 [g, h] (0) (X 0^2*X 1^3 + X 0^2*X 1^2) hg hh

/-- Exact depth `phi^2 / 8` for the adjacent pair `{4, 5}`. -/
theorem deg2_P5_adj_depth {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    IsWorstDepth 2 [1, 0, -1, (g - 1) * h, -(g * h)] (g ^ 2 * h ^ 3) := by
  obtain ⟨a1, a2⟩ := deg2_P5_adj_attained hg h0 hh
  have hh0 := half_pos hh
  exact ⟨fun c hc hS t h1 h2 => deg2_P5_adj_upper hg h0 hh hc hS h1 h2,
    [g, 1], -(g * h ^ 2), Nat.le_refl 2, a1,
    le_lcx2 [g, h] (0) (-2*X 1 - 1) hg hh
      (mul_nonneg (le_of_lt (pow_pos hh0 2)) (le_of_lt (sub_pos (golden_lt_nat hg h0 1 4)))),
    le_lcx2 [g, h] (0) (-2*X 1 - 1) hg hh
      (mul_nonneg (le_of_lt (pow_pos hh0 2)) (le_of_lt (add_pos (mul_pos (nat_pos 0) h0) (nat_nonneg 4)))), a2⟩

/-- Strict separation of the two exact depths: `{1, ..., 5}` is strictly better than `{4, 5}`. -/
theorem deg2_P5_separation {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    5 * (2 * g - 3) * h ^ 3 < g ^ 2 * h ^ 3 := by
  have hh0 := half_pos hh
  exact lt_lcx2 [g, h] (X 1^3) (0) hg hh
      (mul_pos (pow_pos hh0 3) (sub_pos (golden_lt_nat hg h0 9 16)))
end Bound

/-! ### The `Verge` Bloch curve -/

section Verge
variable {K : Type u} [OField K]

/-- `K(q) = (cos q - 3/5)^2 - 1/50`, as a function of `t = cos q`. -/
def vergeK (t : K) : K := (t - 3 * 5⁻¹) ^ 2 - 50⁻¹

/-- The mean-one normalisation `1 - (10/7) T_1 + (25/42) T_2`. -/
def vergeCoef : List K := [-(10 * 7⁻¹), 25 * 42⁻¹]

theorem lit_inv (n : Nat) : (nat (n + 1) : K) * (nat (n + 1))⁻¹ = 1 :=
  OField.mul_inv _ (ne_of_gt (nat_pos n))

/-- `42 p_verge(t) = 50 t^2 - 60 t + 17`. -/
theorem verge_cleared (t : K) :
    42 * cosPolyEval vergeCoef t = 50 * t ^ 2 - 60 * t + 17 := by
  have h7 : (7 : K) * 7⁻¹ = 1 := lit_inv 6
  have h42 : (42 : K) * 42⁻¹ = 1 := lit_inv 41
  show 42 * cosPolyEval [-(10 * 7⁻¹), 25 * 42⁻¹] t = _
  rw [quad_eq_cosPolyEval]; unfold quad
  generalize (7 : K)⁻¹ = a at *
  generalize (42 : K)⁻¹ = b at *
  exact lcx2 [t, a, b] (-60 * X 0) (50 * X 0 ^ 2 - 25) h7 h42

/-- Exact mean `21/25`: `K = 21/25 - (6/5) T_1 + (1/2) T_2 = (21/25) p_verge`. -/
theorem verge_mean (t : K) :
    vergeK t = 21 * 25⁻¹ + meanZeroEval [-(6 * 5⁻¹), 2⁻¹] t ∧
    vergeK t = 21 * 25⁻¹ * cosPolyEval vergeCoef t := by
  have h5 : (5 : K) * 5⁻¹ = 1 := lit_inv 4
  have h50 : (50 : K) * 50⁻¹ = 1 := lit_inv 49
  have h25 : (25 : K) * 25⁻¹ = 1 := lit_inv 24
  have h2 : (2 : K) * 2⁻¹ = 1 := lit_inv 1
  have hv := verge_cleared t
  have hK : 50 * vergeK t = 50 * t ^ 2 - 60 * t + 17 := by
    unfold vergeK
    generalize (5 : K)⁻¹ = a at *
    generalize (50 : K)⁻¹ = b at *
    exact lcx2 [t, a, b] (-60 * X 0 + 90 * X 1 + 18) (-1) h5 h50
  have h50p : (50 : K) ≠ 0 := ne_of_gt (nat_pos 49)
  constructor
  · refine mul_cancel h50p ?_
    rw [hK]
    show _ = 50 * (21 * 25⁻¹ + (-(6 * 5⁻¹) * t + (2⁻¹ * (2 * t * t - 1) + 0)))
    generalize (5 : K)⁻¹ = a at *
    generalize (25 : K)⁻¹ = b at *
    generalize (2 : K)⁻¹ = d at *
    exact lc3 [t, a, b, d] (60 * t) h5 (-42) h25 (-(50 * t * t) + 25) h2
  · refine mul_cancel h50p ?_
    rw [hK, ← hv]
    generalize cosPolyEval vergeCoef t = p
    generalize (25 : K)⁻¹ = b at *
    exact lc1 [b, p] (-(42 * p)) h25

/-- `p_verge` passes every node of `{1, ..., 5}`. -/
theorem verge_curve_passes_1_to_5 {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    ∀ x, x ∈ [1, 0, -1, -h, (g - 1) * h, -(g * h)] → 0 ≤ cosPolyEval vergeCoef x := by
  have hh0 := half_pos hh
  have key : ∀ x : K, 0 ≤ 50 * x ^ 2 - 60 * x + 17 → 0 ≤ cosPolyEval vergeCoef x := fun x hx =>
    nonneg_of_mul (nat_pos 41) (by rw [← verge_cleared x] at hx; exact hx)
  refine forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_
    (forall_mem_cons ?_ (forall_mem_cons ?_ forall_mem_nil)))))
  · refine key _ ?_
    exact le_lcx2 [g, h] (0) (0) hg hh
          (le_of_lt (nat_pos 6))
  · refine key _ ?_
    exact le_lcx2 [g, h] (0) (0) hg hh
          (le_of_lt (nat_pos 16))
  · refine key _ ?_
    exact le_lcx2 [g, h] (0) (0) hg hh
          (le_of_lt (nat_pos 126))
  · refine key _ ?_
    exact le_lcx2 [g, h] (0) (-94*X 1 - 17) hg hh
          (mul_nonneg (le_of_lt (pow_pos hh0 2)) (le_of_lt (nat_pos 237)))
  · refine key _ ?_
    exact le_lcx2 [g, h] (50*X 1^2) (60*X 0*X 1 - 94*X 1 - 17) hg hh
          (mul_nonneg (le_of_lt (pow_pos hh0 2)) (le_of_lt (sub_pos (golden_lt_nat hg h0 170 288))))
  · refine key _ ?_
    exact le_lcx2 [g, h] (50*X 1^2) (-60*X 0*X 1 - 34*X 1 - 17) hg hh
          (mul_nonneg (le_of_lt (pow_pos hh0 2)) (le_of_lt (add_pos (mul_pos (nat_pos 169) h0) (nat_nonneg 118))))

/-- `p_verge` buckles at period `6`: `p_verge(1/2) = -1/84 < 0`. -/
theorem verge_curve_buckles_at_6 {h : K} (hh : 2 * h = 1) :
    84 * cosPolyEval vergeCoef h = -1 ∧ cosPolyEval vergeCoef h < 0 := by
  have h1 := verge_cleared h
  have h2 : 84 * cosPolyEval vergeCoef h = -1 := by
    generalize cosPolyEval vergeCoef h = p at *
    exact lcx2 [h, p] 2 (50 * X 0 - 35) h1 hh
  refine ⟨h2, ?_⟩
  have h3 : 0 < 84 * -(cosPolyEval vergeCoef h) := by
    generalize cosPolyEval vergeCoef h = p at *
    exact lt_shift1 [p] (zero_lt_one (K := K)) (-1) (p := 84 * p) (q := -1) h2
  exact lt_shift [cosPolyEval vergeCoef h] (pos_of_mul (nat_pos 83) h3)

/-- The global minimum of `p_verge` is `-1/42`, at `t = 3/5`, and `1/42 < 5 (sqrt 5 - 2) / 8`. -/
theorem verge_curve_within_envelope {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    (∀ t : K, -(42⁻¹) ≤ cosPolyEval vergeCoef t) ∧
    cosPolyEval vergeCoef (3 * 5⁻¹) = -((42 : K)⁻¹) ∧ 42⁻¹ < 5 * (2 * g - 3) * h ^ 3 := by
  have h5 : (5 : K) * 5⁻¹ = 1 := lit_inv 4
  have h42 : (42 : K) * 42⁻¹ = 1 := lit_inv 41
  have p42 : (0 : K) < 42 := nat_pos 41
  have hh0 := half_pos hh
  refine ⟨fun t => ?_, ?_, ?_⟩
  · refine le_of_mul_le p42 ?_
    rw [verge_cleared]
    generalize (42 : K)⁻¹ = b at *
    refine nonneg_of_mul (c := 2) two_pos ?_ |> le_of_sub
    exact le_lcx1 [t, b] 2 h42 (sq_nonneg (10 * t - 6))
  · refine mul_cancel (ne_of_gt p42) ?_
    rw [verge_cleared]
    generalize (42 : K)⁻¹ = b at *
    generalize (5 : K)⁻¹ = a at *
    exact lcx2 [a, b] (90 * X 0 - 18) 1 h5 h42
  · refine lt_of_mul_lt p42 ?_
    rw [h42]
    exact lt_lcx2 [g, h] (0) (4*X 1^2 + 2*X 1 + 1) hg hh
          (mul_pos (pow_pos hh0 3) (sub_pos (nat_lt_golden hg h0 420 638)))
end Verge

end BlochSupercell
