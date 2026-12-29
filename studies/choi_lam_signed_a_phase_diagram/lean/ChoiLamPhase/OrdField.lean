import ChoiLamPhase.Arith
/-
Abstract ordered fields (no quotients, no classical logic). Trichotomy is an axiom of the
structure, stated as a disjunction, so the reals (classically) and the rationals are models.
-/
universe u
set_option genInjectivity false

namespace ChoiLam

/-- An ordered field. `inv` is only constrained on nonzero elements. -/
class OField (K : Type u) extends CRing K, LT K where
  inv : K → K
  mul_inv : ∀ a : K, a ≠ CSemi.nat 0 → a * inv a = CSemi.nat 1
  zero_lt_one : (CSemi.nat 0 : K) < CSemi.nat 1
  lt_irrefl : ∀ a : K, ¬ a < a
  lt_trans : ∀ a b c : K, a < b → b < c → a < c
  lt_tri : ∀ a b : K, a < b ∨ a = b ∨ b < a
  add_lt : ∀ a b c : K, a < b → a + c < b + c
  mul_pos : ∀ a b : K, CSemi.nat 0 < a → CSemi.nat 0 < b → CSemi.nat 0 < a * b

instance (priority := low) instLEOField {K : Type u} [OField K] : LE K := ⟨fun a b => a < b ∨ a = b⟩
instance (priority := low) instDivOField {K : Type u} [OField K] : Div K := ⟨fun a b => a * OField.inv b⟩

section
variable {K : Type u} [OField K]
open OField

theorem mul_inv' {a : K} (h : a ≠ 0) : a * inv a = 1 := mul_inv a h
theorem div_def' (a b : K) : a / b = a * inv b := rfl
theorem one_pos : (0 : K) < 1 := zero_lt_one
theorem ne_of_pos {a : K} (h : 0 < a) : a ≠ 0 := fun e => lt_irrefl a (by rw [e] at h ⊢; exact h)
theorem ne_of_neg {a : K} (h : a < 0) : a ≠ 0 := fun e => lt_irrefl a (by rw [e] at h ⊢; exact h)
theorem lt_asymm {a b : K} (h : a < b) (h' : b < a) : False := lt_irrefl a (lt_trans a b a h h')
theorem le_refl' (a : K) : a ≤ a := .inr rfl
theorem le_of_lt {a b : K} (h : a < b) : a ≤ b := .inl h
theorem not_lt_of_le {a b : K} (h : a ≤ b) (h' : b < a) : False := by
  cases h with
  | inl h => exact lt_asymm h h'
  | inr h => rw [h] at h'; exact lt_irrefl b h'
theorem lt_or_ge (a b : K) : a < b ∨ b ≤ a := by
  cases lt_tri a b with
  | inl h => exact .inl h
  | inr h => cases h with
    | inl h => exact .inr (.inr h.symm)
    | inr h => exact .inr (.inl h)
theorem eq_or_ne (a b : K) : a = b ∨ a ≠ b := by
  cases lt_tri a b with
  | inl h => exact .inr (fun e => lt_irrefl b (by rw [e] at h; exact h))
  | inr h => cases h with
    | inl h => exact .inl h
    | inr h => exact .inr (fun e => lt_irrefl b (by rw [e] at h; exact h))
theorem lt_of_lt_of_le {a b c : K} (h : a < b) (h' : b ≤ c) : a < c := by
  cases h' with
  | inl h' => exact lt_trans _ _ _ h h'
  | inr h' => rw [← h']; exact h
theorem lt_of_le_of_lt {a b c : K} (h : a ≤ b) (h' : b < c) : a < c := by
  cases h with
  | inl h => exact lt_trans _ _ _ h h'
  | inr h => rw [h]; exact h'
theorem le_trans {a b c : K} (h : a ≤ b) (h' : b ≤ c) : a ≤ c := by
  cases h with
  | inl h => exact .inl (lt_of_lt_of_le h h')
  | inr h => rw [h]; exact h'
theorem le_antisymm {a b : K} (h : a ≤ b) (h' : b ≤ a) : a = b := by
  cases h with
  | inl h => exact (not_lt_of_le h' h).elim
  | inr h => exact h

theorem sub_pos {a b : K} (h : a < b) : 0 < b - a := by
  have h1 := add_lt a b (-a) h
  have e1 : a + -a = 0 := ring_eq [a]
  have e2 : b + -a = b - a := ring_eq [a, b]
  rw [e1, e2] at h1; exact h1
theorem lt_of_sub_pos {a b : K} (h : 0 < b - a) : a < b := by
  have h1 := add_lt 0 (b - a) a h
  have e1 : 0 + a = a := ring_eq [a]
  have e2 : b - a + a = b := ring_eq [a, b]
  rw [e1, e2] at h1; exact h1
theorem sub_nonneg {a b : K} (h : a ≤ b) : 0 ≤ b - a := by
  cases h with
  | inl h => exact .inl (sub_pos h)
  | inr h => rw [h]; exact .inr (ring_eq [b])
theorem le_of_sub_nonneg {a b : K} (h : 0 ≤ b - a) : a ≤ b := by
  cases h with
  | inl h => exact .inl (lt_of_sub_pos h)
  | inr h => exact .inr (lc1 [a, b] 1 h)
theorem add_pos {a b : K} (h : 0 < a) (h' : 0 < b) : 0 < a + b := by
  have h1 := add_lt 0 a b h
  have e1 : 0 + b = b := ring_eq [b]
  rw [e1] at h1; exact lt_trans _ _ _ h' h1
theorem pos_mul {a b : K} (h : 0 < a) (h' : 0 < b) : 0 < a * b := mul_pos a b h h'
theorem add_pos_nn {a b : K} (h : 0 < a) (h' : 0 ≤ b) : 0 < a + b := by
  cases h' with
  | inl h' => exact add_pos h h'
  | inr h' => rw [← h']; have e : a + 0 = a := ring_eq [a]
              rw [e]; exact h
theorem add_nn_pos {a b : K} (h : 0 ≤ a) (h' : 0 < b) : 0 < a + b := by
  rw [CSemi.add_comm]; exact add_pos_nn h' h
theorem nn_add {a b : K} (h : 0 ≤ a) (h' : 0 ≤ b) : 0 ≤ a + b := by
  cases h with
  | inl h => exact .inl (add_pos_nn h h')
  | inr h => rw [← h]; have e : 0 + b = b := ring_eq [b]
             rw [e]; exact h'
theorem nn_mul {a b : K} (h : 0 ≤ a) (h' : 0 ≤ b) : 0 ≤ a * b := by
  cases h with
  | inr h => rw [← h]; exact .inr (ring_eq [b])
  | inl h => cases h' with
    | inl h' => exact .inl (pos_mul h h')
    | inr h' => rw [← h']; exact .inr (ring_eq [a])
theorem pos_of_eq {a b : K} (h : 0 < b) (e : a = b) : 0 < a := by rw [e]; exact h
theorem nn_of_eq {a b : K} (h : 0 ≤ b) (e : a = b) : 0 ≤ a := by rw [e]; exact h
theorem neg_pos {a : K} (h : a < 0) : 0 < -a := pos_of_eq (sub_pos h) (ring_eq [a])
theorem neg_of_neg_pos {a : K} (h : 0 < -a) : a < 0 := lt_of_sub_pos (pos_of_eq h (ring_eq [a]))
theorem sq_pos {a : K} (h : a ≠ 0) : 0 < a * a := by
  cases lt_tri a 0 with
  | inl h1 => exact pos_of_eq (pos_mul (neg_pos h1) (neg_pos h1)) (ring_eq [a])
  | inr h1 => cases h1 with
    | inl h1 => exact absurd h1 h
    | inr h1 => exact pos_mul h1 h1
theorem sq_nn (a : K) : 0 ≤ a * a := by
  cases eq_or_ne a 0 with
  | inl h => rw [h]; exact .inr (ring_eq [])
  | inr h => exact .inl (sq_pos h)
theorem mul_eq_zero' {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases eq_or_ne a 0 with
  | inl h1 => exact .inl h1
  | inr h1 => exact .inr (lc2 [a, b, inv a] (inv a) h (-b) (mul_inv' h1))
theorem mul_ne {a b : K} (h : a ≠ 0) (h' : b ≠ 0) : a * b ≠ 0 := fun e =>
  (mul_eq_zero' e).elim h h'
theorem cancel {a b c : K} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h0 : c * (a - b) = 0 := lc1 [a, b, c] 1 h
  cases mul_eq_zero' h0 with
  | inl h1 => exact absurd h1 hc
  | inr h1 => exact lc1 [a, b] 1 h1
theorem sq_eq_zero {a : K} (h : a * a = 0) : a = 0 := (mul_eq_zero' h).elim id id
theorem inv_pos {a : K} (h : 0 < a) : 0 < inv a := by
  have hn := ne_of_pos h
  have hi := mul_inv' hn
  have h2 : inv a ≠ 0 := by
    intro e; rw [e] at hi
    exact ne_of_pos one_pos (lc1 [a] (-1) hi)
  exact pos_of_eq (pos_mul h (sq_pos h2)) (lc1 [a, inv a] (-inv a) hi)
theorem inv_unique {a b : K} (h : a * b = 1) : b = inv a := by
  have hn : a ≠ 0 := by
    intro e; rw [e] at h; exact ne_of_pos one_pos (lc1 [b] (-1) h)
  exact lc2 [a, b, inv a] (inv a) h (-b) (mul_inv' hn)
theorem pos_of_mul_pos {a b : K} (ha : 0 < a) (h : 0 < a * b) : 0 < b :=
  pos_of_eq (pos_mul (inv_pos ha) h) (lc1 [a, b, inv a] (-b) (mul_inv' (ne_of_pos ha)))
theorem nn_of_mul_nn {a b : K} (ha : 0 < a) (h : 0 ≤ a * b) : 0 ≤ b :=
  nn_of_eq (nn_mul (.inl (inv_pos ha)) h) (lc1 [a, b, inv a] (-b) (mul_inv' (ne_of_pos ha)))
/-- If two nonnegative terms sum to zero, the first vanishes. -/
theorem left_zero {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) : a = 0 := by
  cases ha with
  | inr ha => exact ha.symm
  | inl ha => exact absurd h (ne_of_pos (add_pos_nn ha hb))
theorem right_zero {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) : b = 0 :=
  left_zero hb ha (by rw [CSemi.add_comm]; exact h)
theorem nat_pos : ∀ n : Nat, (0 : K) < CSemi.nat (n + 1)
  | 0 => one_pos
  | n + 1 => by rw [CSemi.nat_succ]; exact add_pos (nat_pos n) one_pos
theorem lit_pos (n : Nat) (h : 0 < n) : (0 : K) < OfNat.ofNat n := by
  cases n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ n => exact nat_pos n
theorem two_pos : (0 : K) < 2 := nat_pos 1
theorem four_pos : (0 : K) < 4 := nat_pos 3
/-- Equal squares of nonnegative elements have equal roots. -/
theorem sq_inj {a b : K} (ha : 0 < a) (hb : 0 < b) (h : a * a = b * b) : a = b := by
  have h0 : (a - b) * (a + b) = 0 := lc1 [a, b] 1 h
  cases mul_eq_zero' h0 with
  | inl h1 => exact lc1 [a, b] 1 h1
  | inr h1 => exact absurd h1 (ne_of_pos (add_pos ha hb))

instance rfDiv (l : List K) (a b : K) (x y : Ex) [h : Rf l x a] [h' : Rf l y (inv b)] :
    Rf l (.mul x y) (a / b) := ⟨by rw [div_def', ← h.eq, ← h'.eq]; rfl⟩

/-- Finite sums `f 0 + ... + f (n-1)`, peeled from the front. -/
def sumN : Nat → (Nat → K) → K
  | 0, _ => 0
  | n + 1, f => f 0 + sumN n (fun i => f (i + 1))

theorem sumN_congr : ∀ (n : Nat) {f g : Nat → K}, (∀ i, i < n → f i = g i) → sumN n f = sumN n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show f 0 + _ = g 0 + _
    rw [h 0 (Nat.succ_pos n),
      sumN_congr n (f := fun i => f (i + 1)) (g := fun i => g (i + 1))
        (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

theorem sumN_add : ∀ (n : Nat) (f g : Nat → K), sumN n (fun i => f i + g i) = sumN n f + sumN n g
  | 0, _, _ => (ring_eq [] : (0 : K) = 0 + 0)
  | n + 1, f, g => by
    show f 0 + g 0 + sumN n (fun i => f (i + 1) + g (i + 1)) =
      (f 0 + sumN n (fun i => f (i + 1))) + (g 0 + sumN n (fun i => g (i + 1)))
    rw [sumN_add n (fun i => f (i + 1)) (fun i => g (i + 1))]
    generalize sumN n (fun i => f (i + 1)) = x
    generalize sumN n (fun i => g (i + 1)) = y
    exact ring_eq [f 0, g 0, x, y]

theorem sumN_mul (c : K) : ∀ (n : Nat) (f : Nat → K), sumN n (fun i => c * f i) = c * sumN n f
  | 0, _ => (ring_eq [c] : (0 : K) = c * 0)
  | n + 1, f => by
    show c * f 0 + sumN n (fun i => c * f (i + 1)) = c * (f 0 + sumN n (fun i => f (i + 1)))
    rw [sumN_mul c n (fun i => f (i + 1))]
    generalize sumN n (fun i => f (i + 1)) = x
    exact ring_eq [c, f 0, x]

theorem sumN_nn : ∀ (n : Nat) (f : Nat → K), (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumN n f
  | 0, _, _ => .inr rfl
  | n + 1, f, h => nn_add (h 0 (Nat.succ_pos n))
      (sumN_nn n (fun i => f (i + 1)) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)))

theorem sumN_zero : ∀ (n : Nat) (f : Nat → K), (∀ i, i < n → 0 ≤ f i) → sumN n f = 0 →
    ∀ i, i < n → f i = 0
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, f, h, h0, i, hi => by
    have hr := sumN_nn n (fun i => f (i + 1)) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
    have h1 := left_zero (h 0 (Nat.succ_pos n)) hr h0
    have h2 := right_zero (h 0 (Nat.succ_pos n)) hr h0
    cases i with
    | zero => exact h1
    | succ i =>
      exact sumN_zero n (fun i => f (i + 1))
        (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)) h2 i (Nat.lt_of_succ_lt_succ hi)

/-- `c` is a sum of `k` squares of elements of `K`. -/
def SumSq (k : Nat) (c : K) : Prop := ∃ g : Nat → K, sumN k (fun i => g i * g i) = c
end

end ChoiLam
