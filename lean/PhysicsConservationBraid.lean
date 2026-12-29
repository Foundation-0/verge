/-
  PhysicsConservationBraid.lean
  Pure-Init Lean 4.36.0 Exact Conservation & Obstruction Braiding Library (`[]` Axioms)

  Zero Mathlib, zero sorry, zero axiom, zero propext, zero Quot.sound,
  zero Classical.choice, zero native_decide, zero unused Prop hypotheses.

  Braids three exact physical conservation and obstruction laws over constructive
  signed integers `Z` and exact rationals `RatQ`:
    1. Kepler-Coulomb Laplace-Runge-Lenz & Pauli so(4) shell algebra vs 1/r^2
       inverse-square perturbation precession obstruction.
    2. Belanger hydraulic-jump conjugate-depth law, Lax cubic specific-energy
       dissipation, subcritical inflow jump impossibility, and KdV Hirota
       2-soliton scattering phase-shift bounds.
    3. Wintner-Wielandt finite-dimensional canonical commutation trace
       obstruction in d = 2, 3, 4 (and truncated bosonic boundary defect).
-/

namespace PhysicsConservationBraid

/-! ## Private Constructive `Nat` Foundations (Zero `propext`) -/

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change a * b * c + a * b = a * (b * c + b)
    rw [Nat.mul_add, nat_mul_assoc a b c]

private theorem nat_add_right_cancel {a b : Nat} : ∀ {k}, a + k = b + k → a = b
  | 0, h => h
  | _ + 1, h => nat_add_right_cancel (Nat.succ.inj h)

private theorem nat_add4_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]

private theorem nat_add_congr {a b c d : Nat} (h1 : a = b) (h2 : c = d) : a + c = b + d := by
  rw [h1, h2]

private theorem nat_exists_eq_add_of_le {a b : Nat} (h : a ≤ b) : ∃ d, b = a + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, congrArg Nat.succ hd⟩

private theorem nat_exists_succ_of_lt {a b : Nat} (h : a < b) : ∃ d, b = a + (d + 1) := by
  obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le h
  have h1 : (a + 1) + d = a + (d + 1) := by
    rw [Nat.add_assoc, Nat.add_comm 1 d]
  rw [h1] at hd
  exact ⟨d, hd⟩

private theorem nat_le_of_add_le_add_right {a b k : Nat} (h : a + k ≤ b + k) : a ≤ b := by
  obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le h
  have hre : (a + k) + d = (a + d) + k := by
    rw [Nat.add_assoc a k d, Nat.add_comm k d, ← Nat.add_assoc a d k]
  rw [hre] at hd
  have hba : b = a + d := nat_add_right_cancel hd
  rw [hba]
  exact Nat.le_add_right a d

private theorem nat_trichotomy : ∀ (a b : Nat), a < b ∨ a = b ∨ b < a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, _ + 1 => Or.inl (Nat.zero_lt_succ _)
  | _ + 1, 0 => Or.inr (Or.inr (Nat.zero_lt_succ _))
  | a + 1, b + 1 =>
    match nat_trichotomy a b with
    | Or.inl hlt => Or.inl (Nat.succ_le_succ hlt)
    | Or.inr (Or.inl heq) => Or.inr (Or.inl (congrArg Nat.succ heq))
    | Or.inr (Or.inr hgt) => Or.inr (Or.inr (Nat.succ_le_succ hgt))

private theorem nat_beq_true : ∀ {x y : Nat}, Nat.beq x y = true → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_beq_true h)

private theorem nat_beq_false : ∀ {x y : Nat}, Nat.beq x y = false → x ≠ y
  | 0, 0, h => Bool.noConfusion h
  | 0, Nat.succ _, _ => fun h => Nat.noConfusion h
  | Nat.succ _, 0, _ => fun h => Nat.noConfusion h
  | Nat.succ a, Nat.succ b, h => fun heq => @nat_beq_false a b h (Nat.succ.inj heq)

private theorem nat_ble_true : ∀ {x y : Nat}, Nat.ble x y = true → x ≤ y
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (nat_ble_true h)

private theorem nat_mul_diff_identity (n1 k1 n2 k2 : Nat) :
    (n1 + k1) * (n2 + k2) + n1 * n2 = ((n1 + k1) * n2 + n1 * (n2 + k2)) + k1 * k2 := by
  rw [nat_add_mul n1 k1 (n2 + k2), nat_add_mul n1 k1 n2,
      Nat.mul_add n1 n2 k2, Nat.mul_add k1 n2 k2]
  rw [← Nat.add_assoc (n1 * n2 + n1 * k2) (k1 * n2) (k1 * k2),
      Nat.add_assoc (n1 * n2) (n1 * k2) (k1 * n2),
      Nat.add_comm (n1 * k2) (k1 * n2),
      ← Nat.add_assoc (n1 * n2) (k1 * n2) (n1 * k2),
      Nat.add_assoc ((n1 * n2 + k1 * n2) + n1 * k2) (k1 * k2) (n1 * n2),
      Nat.add_comm (k1 * k2) (n1 * n2),
      ← Nat.add_assoc ((n1 * n2 + k1 * n2) + n1 * k2) (n1 * n2) (k1 * k2),
      Nat.add_assoc (n1 * n2 + k1 * n2) (n1 * k2) (n1 * n2),
      Nat.add_comm (n1 * k2) (n1 * n2)]

/-! ## Section 1: Constructive Signed Integers `Z` & Exact Rationals `RatQ` -/

/-- Constructive signed integer `p - n` avoiding `Quot.sound` and `propext`. -/
structure Z where
  p : Nat
  n : Nat
  deriving DecidableEq, Repr

namespace Z

def ofNat (k : Nat) : Z := ⟨k, 0⟩
def negOfNat (k : Nat) : Z := ⟨0, k⟩
def zero : Z := ⟨0, 0⟩
def one : Z := ⟨1, 0⟩
def two : Z := ⟨2, 0⟩
def three : Z := ⟨3, 0⟩
def four : Z := ⟨4, 0⟩
def eight : Z := ⟨8, 0⟩
def negOne : Z := ⟨0, 1⟩

def add (a b : Z) : Z := ⟨a.p + b.p, a.n + b.n⟩
def neg (a : Z) : Z := ⟨a.n, a.p⟩
def sub (a b : Z) : Z := add a (neg b)
def mul (a b : Z) : Z := ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩
def sq (a : Z) : Z := mul a a
def cube (a : Z) : Z := mul a (mul a a)

structure eq (a b : Z) : Prop where
  out : a.p + b.n = b.p + a.n

def ne (a b : Z) : Prop := ¬ eq a b

structure le (a b : Z) : Prop where
  out : a.p + b.n ≤ b.p + a.n

structure lt (a b : Z) : Prop where
  out : a.p + b.n < b.p + a.n

def eqBool (a b : Z) : Bool := Nat.beq (a.p + b.n) (b.p + a.n)
def leBool (a b : Z) : Bool := Nat.ble (a.p + b.n) (b.p + a.n)
def ltBool (a b : Z) : Bool := Nat.ble (a.p + b.n + 1) (b.p + a.n)

-- [T001]
theorem eq_of_eqBool {a b : Z} (h : eqBool a b = true) : eq a b := ⟨nat_beq_true h⟩
-- [T002]
theorem ne_of_eqBool_false {a b : Z} (h : eqBool a b = false) : ne a b :=
  fun heq => nat_beq_false h heq.out
-- [T003]
theorem le_of_leBool {a b : Z} (h : leBool a b = true) : le a b := ⟨nat_ble_true h⟩
-- [T004]
theorem lt_of_ltBool {a b : Z} (h : ltBool a b = true) : lt a b := ⟨nat_ble_true h⟩
-- [T005]
theorem eq_refl (a : Z) : eq a a := ⟨rfl⟩
-- [T006]
theorem eq_symm {a b : Z} (h : eq a b) : eq b a := ⟨h.out.symm⟩

-- [T007]
theorem eq_trans {a b c : Z} (h1 : eq a b) (h2 : eq b c) : eq a c := by
  have hsum : (a.p + b.n) + (b.p + c.n) = (b.p + a.n) + (c.p + b.n) := nat_add_congr h1.out h2.out
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact ⟨nat_add_right_cancel hsum⟩

-- [T008]
theorem eq_add {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (add a c) (add b d) := ⟨by
  change (a.p + c.p) + (b.n + d.n) = (b.p + d.p) + (a.n + c.n)
  rw [nat_add4_swap a.p c.p b.n d.n, nat_add4_swap b.p d.p a.n c.n, h1.out, h2.out]⟩

-- [T009]
theorem eq_neg {a b : Z} (h : eq a b) : eq (neg a) (neg b) := ⟨by
  change a.n + b.p = b.n + a.p
  rw [Nat.add_comm a.n b.p, Nat.add_comm b.n a.p]
  exact h.out.symm⟩

-- [T010]
theorem eq_sub {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (sub a c) (sub b d) :=
  eq_add h1 (eq_neg h2)

-- [T011]
theorem add_comm (a b : Z) : eq (add a b) (add b a) := ⟨by
  change (a.p + b.p) + (b.n + a.n) = (b.p + a.p) + (a.n + b.n)
  rw [Nat.add_comm a.p b.p, Nat.add_comm a.n b.n]⟩

-- [T012]
theorem add_assoc (a b c : Z) : eq (add (add a b) c) (add a (add b c)) := ⟨by
  change ((a.p + b.p) + c.p) + (a.n + (b.n + c.n)) = (a.p + (b.p + c.p)) + ((a.n + b.n) + c.n)
  rw [Nat.add_assoc a.p b.p c.p, Nat.add_assoc a.n b.n c.n]⟩

-- [T013]
theorem add4_swap (a b c d : Z) : eq (add (add a b) (add c d)) (add (add a c) (add b d)) := ⟨by
  change ((a.p + b.p) + (c.p + d.p)) + ((a.n + c.n) + (b.n + d.n))
       = ((a.p + c.p) + (b.p + d.p)) + ((a.n + b.n) + (c.n + d.n))
  rw [nat_add4_swap a.p b.p c.p d.p, nat_add4_swap a.n b.n c.n d.n]⟩

-- [T014]
theorem add_zero (a : Z) : eq (add a zero) a := ⟨by
  change (a.p + 0) + a.n = a.p + (a.n + 0)
  rw [Nat.add_zero, Nat.add_zero]⟩

-- [T015]
theorem zero_add (a : Z) : eq (add zero a) a :=
  eq_trans (add_comm zero a) (add_zero a)

-- [T016]
theorem add_neg_cancel (a : Z) : eq (add a (neg a)) zero := ⟨by
  change (a.p + a.n) + 0 = 0 + (a.n + a.p)
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]⟩

-- [T017]
theorem neg_add_cancel (a : Z) : eq (add (neg a) a) zero :=
  eq_trans (add_comm (neg a) a) (add_neg_cancel a)

-- [T018]
theorem sub_self (a : Z) : eq (sub a a) zero := add_neg_cancel a

-- [T019]
theorem sub_eq_zero_iff {a b : Z} : eq (sub a b) zero ↔ eq a b := by
  constructor
  · intro h
    have ho := h.out
    change (a.p + b.n) + 0 = 0 + (a.n + b.p) at ho
    rw [Nat.add_zero, Nat.zero_add, Nat.add_comm a.n b.p] at ho
    exact ⟨ho⟩
  · intro h
    refine ⟨?_⟩
    change (a.p + b.n) + 0 = 0 + (a.n + b.p)
    rw [Nat.add_zero, Nat.zero_add, Nat.add_comm a.n b.p]
    exact h.out

theorem neg_add (a b : Z) : eq (neg (add a b)) (add (neg a) (neg b)) := ⟨rfl⟩
theorem neg_neg (a : Z) : eq (neg (neg a)) a := ⟨rfl⟩
theorem neg_sub (a b : Z) : eq (neg (sub a b)) (sub b a) := add_comm (neg a) b

-- [T020]
theorem sub_telescope3 (a b c : Z) :
    eq (add (add (sub a b) (sub b c)) (sub c a)) zero := by
  have h1 : eq (add (sub a b) (sub b c)) (sub a c) := by
    have s1 := add4_swap a (neg b) b (neg c)
    have s2 := eq_add (eq_refl (add a b)) (add_comm (neg b) (neg c))
    have s3 := add4_swap a b (neg c) (neg b)
    have s4 := eq_add (eq_refl (sub a c)) (add_neg_cancel b)
    exact eq_trans s1 (eq_trans s2 (eq_trans s3 (eq_trans s4 (add_zero (sub a c)))))
  have h2 : eq (add (sub a c) (sub c a)) zero := by
    have s0 := eq_add (eq_refl (sub a c)) (add_comm c (neg a))
    have s1 := add4_swap a (neg c) (neg a) c
    have s2 := eq_add (add_neg_cancel a) (neg_add_cancel c)
    exact eq_trans s0 (eq_trans s1 (eq_trans s2 (add_zero zero)))
  exact eq_trans (eq_add h1 (eq_refl (sub c a))) h2

-- [T021]
theorem mul_comm (a b : Z) : eq (mul a b) (mul b a) := ⟨by
  change (a.p * b.p + a.n * b.n) + (b.p * a.n + b.n * a.p)
       = (b.p * a.p + b.n * a.n) + (a.p * b.n + a.n * b.p)
  rw [Nat.mul_comm a.p b.p, Nat.mul_comm a.n b.n,
      Nat.mul_comm a.p b.n, Nat.mul_comm a.n b.p,
      Nat.add_comm (b.n * a.p) (b.p * a.n)]⟩

-- [T022]
theorem mul_zero (a : Z) : eq (mul a zero) zero := ⟨by
  change (a.p * 0 + a.n * 0) + 0 = 0 + (a.p * 0 + a.n * 0)
  rw [Nat.mul_zero, Nat.mul_zero]⟩

theorem zero_mul (a : Z) : eq (mul zero a) zero :=
  eq_trans (mul_comm zero a) (mul_zero a)

-- [T023]
theorem mul_one (a : Z) : eq (mul a one) a := ⟨by
  change (a.p * 1 + a.n * 0) + a.n = a.p + (a.p * 0 + a.n * 1)
  rw [Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]⟩

theorem one_mul (a : Z) : eq (mul one a) a :=
  eq_trans (mul_comm one a) (mul_one a)

theorem mul_neg_right (a b : Z) : eq (mul a (neg b)) (neg (mul a b)) := ⟨rfl⟩

theorem mul_neg_left (a b : Z) : eq (mul (neg a) b) (neg (mul a b)) :=
  eq_trans (mul_comm (neg a) b)
    (eq_trans (mul_neg_right b a) (eq_neg (mul_comm b a)))

-- [T024]
theorem mul_add (a b c : Z) : eq (mul a (add b c)) (add (mul a b) (mul a c)) := ⟨by
  change (a.p * (b.p + c.p) + a.n * (b.n + c.n)) + ((a.p * b.n + a.n * b.p) + (a.p * c.n + a.n * c.p))
       = ((a.p * b.p + a.n * b.n) + (a.p * c.p + a.n * c.n)) + (a.p * (b.n + c.n) + a.n * (b.p + c.p))
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      nat_add4_swap (a.p * b.p) (a.p * c.p) (a.n * b.n) (a.n * c.n),
      nat_add4_swap (a.p * b.n) (a.p * c.n) (a.n * b.p) (a.n * c.p)]⟩

theorem add_mul (a b c : Z) : eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  eq_trans (mul_comm (add a b) c)
    (eq_trans (mul_add c a b) (eq_add (mul_comm c a) (mul_comm c b)))

theorem mul_sub (a b c : Z) : eq (mul a (sub b c)) (sub (mul a b) (mul a c)) :=
  eq_trans (mul_add a b (neg c)) (eq_add (eq_refl (mul a b)) (mul_neg_right a c))

theorem sub_mul (a b c : Z) : eq (mul (sub a b) c) (sub (mul a c) (mul b c)) :=
  eq_trans (add_mul a (neg b) c) (eq_add (eq_refl (mul a c)) (mul_neg_left b c))

theorem eq_mul_right {a b : Z} (c : Z) (h : eq a b) : eq (mul a c) (mul b c) := ⟨by
  change (a.p * c.p + a.n * c.n) + (b.p * c.n + b.n * c.p)
       = (b.p * c.p + b.n * c.n) + (a.p * c.n + a.n * c.p)
  have h1 : (a.p + b.n) * c.p = (b.p + a.n) * c.p := congrArg (· * c.p) h.out
  have h2 : (b.p + a.n) * c.n = (a.p + b.n) * c.n := congrArg (· * c.n) h.out.symm
  rw [nat_add_mul, nat_add_mul] at h1 h2
  have hsum := nat_add_congr h1 h2
  have hl : (a.p * c.p + b.n * c.p) + (b.p * c.n + a.n * c.n)
          = (a.p * c.p + a.n * c.n) + (b.p * c.n + b.n * c.p) := by
    rw [Nat.add_comm (b.p * c.n) (a.n * c.n),
        nat_add4_swap (a.p * c.p) (b.n * c.p) (a.n * c.n) (b.p * c.n),
        Nat.add_comm (b.n * c.p) (b.p * c.n)]
  have hr : (b.p * c.p + a.n * c.p) + (a.p * c.n + b.n * c.n)
          = (b.p * c.p + b.n * c.n) + (a.p * c.n + a.n * c.p) := by
    rw [Nat.add_comm (a.p * c.n) (b.n * c.n),
        nat_add4_swap (b.p * c.p) (a.n * c.p) (b.n * c.n) (a.p * c.n),
        Nat.add_comm (a.n * c.p) (a.p * c.n)]
  rw [hl, hr] at hsum
  exact hsum⟩

theorem eq_mul_left (a : Z) {b c : Z} (h : eq b c) : eq (mul a b) (mul a c) :=
  eq_trans (mul_comm a b) (eq_trans (eq_mul_right a h) (mul_comm c a))

-- [T025]
theorem eq_mul {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (mul a c) (mul b d) :=
  eq_trans (eq_mul_right c h1) (eq_mul_left b h2)

theorem eq_sq {a b : Z} (h : eq a b) : eq (sq a) (sq b) := eq_mul h h

-- [T026]
theorem mul_assoc (a b c : Z) : eq (mul (mul a b) c) (mul a (mul b c)) := ⟨by
  change ((a.p * b.p + a.n * b.n) * c.p + (a.p * b.n + a.n * b.p) * c.n) +
           (a.p * (b.p * c.n + b.n * c.p) + a.n * (b.p * c.p + b.n * c.n))
       = (a.p * (b.p * c.p + b.n * c.n) + a.n * (b.p * c.n + b.n * c.p)) +
           ((a.p * b.p + a.n * b.n) * c.n + (a.p * b.n + a.n * b.p) * c.p)
  have hp :
      (a.p * b.p + a.n * b.n) * c.p + (a.p * b.n + a.n * b.p) * c.n
      = a.p * (b.p * c.p + b.n * c.n) + a.n * (b.p * c.n + b.n * c.p) := by
    rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add,
        nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
        nat_add4_swap, Nat.add_comm (a.n * (b.n * c.p)) (a.n * (b.p * c.n))]
  have hn :
      (a.p * b.p + a.n * b.n) * c.n + (a.p * b.n + a.n * b.p) * c.p
      = a.p * (b.p * c.n + b.n * c.p) + a.n * (b.p * c.p + b.n * c.n) := by
    rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add,
        nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
        nat_add4_swap, Nat.add_comm (a.n * (b.n * c.n)) (a.n * (b.p * c.p))]
  rw [hp, hn]⟩

theorem mul_left_comm (a b c : Z) : eq (mul a (mul b c)) (mul b (mul a c)) :=
  eq_trans (eq_symm (mul_assoc a b c))
    (eq_trans (eq_mul_right c (mul_comm a b)) (mul_assoc b a c))

theorem mul_four_swap (a b c d : Z) : eq (mul (mul a b) (mul c d)) (mul (mul a c) (mul b d)) := by
  have s1 := mul_assoc a b (mul c d)
  have s2 := eq_mul_left a (eq_symm (mul_assoc b c d))
  have s3 := eq_mul_left a (eq_mul_right d (mul_comm b c))
  have s4 := eq_mul_left a (mul_assoc c b d)
  have s5 := eq_symm (mul_assoc a c (mul b d))
  exact eq_trans s1 (eq_trans s2 (eq_trans s3 (eq_trans s4 s5)))

theorem add_self_eq_two_mul (a : Z) : eq (add a a) (mul two a) := by
  have h2 : eq two (add one one) := ⟨rfl⟩
  exact eq_symm (eq_trans (eq_mul_right a h2)
    (eq_trans (add_mul one one a) (eq_add (one_mul a) (one_mul a))))

theorem sq_neg (a : Z) : eq (sq (neg a)) (sq a) :=
  eq_trans (mul_neg_left a (neg a)) (eq_trans (eq_neg (mul_neg_right a a)) (neg_neg (sq a)))

theorem sq_mul (a b : Z) : eq (sq (mul a b)) (mul (sq a) (sq b)) :=
  mul_four_swap a b a b

-- [T027]
theorem sq_add (a b : Z) :
    eq (sq (add a b)) (add (add (sq a) (mul two (mul a b))) (sq b)) := by
  have s1 : eq (sq (add a b)) (add (mul (add a b) a) (mul (add a b) b)) :=
    mul_add (add a b) a b
  have s2 : eq (mul (add a b) a) (add (sq a) (mul a b)) :=
    eq_trans (add_mul a b a) (eq_add (eq_refl (sq a)) (mul_comm b a))
  have s3 : eq (mul (add a b) b) (add (mul a b) (sq b)) :=
    add_mul a b b
  have s4 : eq (add (add (sq a) (mul a b)) (add (mul a b) (sq b)))
               (add (add (sq a) (add (mul a b) (mul a b))) (sq b)) :=
    eq_trans (eq_symm (add_assoc (add (sq a) (mul a b)) (mul a b) (sq b)))
      (eq_add (add_assoc (sq a) (mul a b) (mul a b)) (eq_refl (sq b)))
  exact eq_trans s1 (eq_trans (eq_add s2 s3)
    (eq_trans s4 (eq_add (eq_add (eq_refl (sq a)) (add_self_eq_two_mul (mul a b))) (eq_refl (sq b)))))

-- [T028]
theorem sq_sub (a b : Z) :
    eq (sq (sub a b)) (add (sub (sq a) (mul two (mul a b))) (sq b)) := by
  have s1 := sq_add a (neg b)
  have s2 : eq (mul two (mul a (neg b))) (neg (mul two (mul a b))) :=
    eq_trans (eq_mul_left two (mul_neg_right a b)) (mul_neg_right two (mul a b))
  exact eq_trans s1 (eq_add (eq_add (eq_refl (sq a)) s2) (sq_neg b))

-- [T029]
theorem diff_sq (a b : Z) :
    eq (mul (add a b) (sub a b)) (sub (sq a) (sq b)) := by
  have s1 := mul_sub (add a b) a b
  have s2 := add_mul a b a
  have s3 := add_mul a b b
  have s4 : eq (sub (add (sq a) (mul b a)) (add (mul a b) (sq b)))
               (add (sub (sq a) (sq b)) (sub (mul b a) (mul a b))) := by
    have t1 := eq_add (eq_refl (add (sq a) (mul b a))) (neg_add (mul a b) (sq b))
    have t2 := add4_swap (sq a) (mul b a) (neg (mul a b)) (neg (sq b))
    have t3 := eq_add (eq_refl (add (sq a) (neg (mul a b)))) (add_comm (mul b a) (neg (sq b)))
    have t4 := add4_swap (sq a) (neg (mul a b)) (neg (sq b)) (mul b a)
    exact eq_trans t1 (eq_trans t2 (eq_trans t3 (eq_trans t4
      (eq_add (eq_refl (sub (sq a) (sq b))) (add_comm (neg (mul a b)) (mul b a))))))
  have s5 : eq (sub (mul b a) (mul a b)) zero :=
    sub_eq_zero_iff.mpr (mul_comm b a)
  exact eq_trans s1 (eq_trans (eq_sub s2 s3)
    (eq_trans s4 (eq_trans (eq_add (eq_refl _) s5) (add_zero _))))

-- [T030]
theorem trichotomy (a b : Z) : lt a b ∨ eq a b ∨ lt b a :=
  match nat_trichotomy (a.p + b.n) (b.p + a.n) with
  | Or.inl h => Or.inl ⟨h⟩
  | Or.inr (Or.inl h) => Or.inr (Or.inl ⟨h⟩)
  | Or.inr (Or.inr h) => Or.inr (Or.inr ⟨h⟩)

theorem le_refl (a : Z) : le a a := ⟨Nat.le_refl _⟩

theorem le_trans {a b c : Z} (h1 : le a b) (h2 : le b c) : le a c := ⟨by
  have hsum : (a.p + b.n) + (b.p + c.n) ≤ (b.p + a.n) + (c.p + b.n) := Nat.add_le_add h1.out h2.out
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_le_of_add_le_add_right hsum⟩

theorem lt_of_lt_of_le {a b c : Z} (h1 : lt a b) (h2 : le b c) : lt a c := ⟨by
  have hsum : (a.p + b.n + 1) + (b.p + c.n) ≤ (b.p + a.n) + (c.p + b.n) := Nat.add_le_add h1.out h2.out
  have hl : (a.p + b.n + 1) + (b.p + c.n) = (a.p + c.n + 1) + (b.p + b.n) := by
    rw [Nat.add_assoc (a.p + b.n) 1 (b.p + c.n), Nat.add_comm 1 (b.p + c.n),
        ← Nat.add_assoc (a.p + b.n) (b.p + c.n) 1,
        Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p,
        Nat.add_assoc (a.p + c.n) (b.p + b.n) 1, Nat.add_comm (b.p + b.n) 1,
        ← Nat.add_assoc (a.p + c.n) 1 (b.p + b.n)]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_le_of_add_le_add_right hsum⟩

theorem lt_of_le_of_lt {a b c : Z} (h1 : le a b) (h2 : lt b c) : lt a c := ⟨by
  have hsum : (a.p + b.n) + (b.p + c.n + 1) ≤ (b.p + a.n) + (c.p + b.n) := Nat.add_le_add h1.out h2.out
  have hl : (a.p + b.n) + (b.p + c.n + 1) = (a.p + c.n + 1) + (b.p + b.n) := by
    rw [← Nat.add_assoc (a.p + b.n) (b.p + c.n) 1,
        Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p,
        Nat.add_assoc (a.p + c.n) (b.p + b.n) 1, Nat.add_comm (b.p + b.n) 1,
        ← Nat.add_assoc (a.p + c.n) 1 (b.p + b.n)]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_le_of_add_le_add_right hsum⟩

theorem lt_trans {a b c : Z} (h1 : lt a b) (h2 : lt b c) : lt a c :=
  lt_of_lt_of_le h1 ⟨Nat.le_of_lt h2.out⟩

theorem le_of_lt {a b : Z} (h : lt a b) : le a b := ⟨Nat.le_of_lt h.out⟩

theorem le_of_eq_left {a b c : Z} (heq : eq a b) (hle : le b c) : le a c :=
  le_trans ⟨Nat.le_of_eq heq.out⟩ hle

theorem le_of_eq_right {a b c : Z} (hle : le a b) (heq : eq b c) : le a c :=
  le_trans hle ⟨Nat.le_of_eq heq.out⟩

theorem lt_of_eq_left {a b c : Z} (heq : eq a b) (hlt : lt b c) : lt a c :=
  lt_of_le_of_lt ⟨Nat.le_of_eq heq.out⟩ hlt

theorem lt_of_eq_right {a b c : Z} (hlt : lt a b) (heq : eq b c) : lt a c :=
  lt_of_lt_of_le hlt ⟨Nat.le_of_eq heq.out⟩

theorem not_le_of_lt {a b : Z} (hlt : lt a b) : ¬ le b a :=
  fun hle => Nat.lt_irrefl _ (lt_of_lt_of_le hlt hle).out

theorem lt_irrefl (a : Z) : ¬ lt a a := fun h => Nat.lt_irrefl _ h.out

theorem ne_of_lt {a b : Z} (hlt : lt a b) : ne a b :=
  fun heq => lt_irrefl b (lt_of_eq_left (eq_symm heq) hlt)

theorem ne_of_gt {a b : Z} (hlt : lt b a) : ne a b :=
  fun heq => lt_irrefl b (lt_of_eq_right hlt heq)

theorem le_add_nonneg {a b : Z} (ha : le zero a) (hb : le zero b) : le zero (add a b) := ⟨by
  have hoa := ha.out; have hob := hb.out
  change 0 + a.n ≤ a.p + 0 at hoa
  change 0 + b.n ≤ b.p + 0 at hob
  change 0 + (a.n + b.n) ≤ (a.p + b.p) + 0
  rw [Nat.zero_add, Nat.add_zero] at hoa hob ⊢
  exact Nat.add_le_add hoa hob⟩

theorem lt_add_of_pos_of_nonneg {a b : Z} (ha : lt zero a) (hb : le zero b) : lt zero (add a b) := ⟨by
  have hoa := ha.out; have hob := hb.out
  change 0 + a.n < a.p + 0 at hoa
  change 0 + b.n ≤ b.p + 0 at hob
  change 0 + (a.n + b.n) < (a.p + b.p) + 0
  rw [Nat.zero_add, Nat.add_zero] at hoa hob ⊢
  have hsum : (a.n + 1) + b.n ≤ a.p + b.p := Nat.add_le_add hoa hob
  have hre : (a.n + 1) + b.n = (a.n + b.n) + 1 := by
    rw [Nat.add_assoc a.n 1 b.n, Nat.add_comm 1 b.n, ← Nat.add_assoc a.n b.n 1]
  rw [hre] at hsum
  exact hsum⟩

theorem neg_pos_iff_neg {a : Z} : lt zero (neg a) ↔ lt a zero := by
  constructor
  · intro h
    have ho := h.out
    change 0 + a.p < a.n + 0 at ho
    rw [Nat.zero_add, Nat.add_zero] at ho
    refine ⟨?_⟩
    change a.p + 0 < 0 + a.n
    rw [Nat.add_zero, Nat.zero_add]
    exact ho
  · intro h
    have ho := h.out
    change a.p + 0 < 0 + a.n at ho
    rw [Nat.add_zero, Nat.zero_add] at ho
    refine ⟨?_⟩
    change 0 + a.p < a.n + 0
    rw [Nat.zero_add, Nat.add_zero]
    exact ho

-- [T031]
theorem sub_pos_iff_lt {a b : Z} : lt zero (sub b a) ↔ lt a b := by
  constructor
  · intro h
    have ho := h.out
    change 0 + (b.n + a.p) < (b.p + a.n) + 0 at ho
    rw [Nat.zero_add, Nat.add_zero, Nat.add_comm b.n a.p] at ho
    exact ⟨ho⟩
  · intro h
    refine ⟨?_⟩
    change 0 + (b.n + a.p) < (b.p + a.n) + 0
    rw [Nat.zero_add, Nat.add_zero, Nat.add_comm b.n a.p]
    exact h.out

theorem sub_nonneg_iff_le {a b : Z} : le zero (sub b a) ↔ le a b := by
  constructor
  · intro h
    have ho := h.out
    change 0 + (b.n + a.p) ≤ (b.p + a.n) + 0 at ho
    rw [Nat.zero_add, Nat.add_zero, Nat.add_comm b.n a.p] at ho
    exact ⟨ho⟩
  · intro h
    refine ⟨?_⟩
    change 0 + (b.n + a.p) ≤ (b.p + a.n) + 0
    rw [Nat.zero_add, Nat.add_zero, Nat.add_comm b.n a.p]
    exact h.out

theorem le_mul_nonneg {a b : Z} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := ⟨by
  have hoa := ha.out; have hob := hb.out
  change 0 + a.n ≤ a.p + 0 at hoa
  change 0 + b.n ≤ b.p + 0 at hob
  change 0 + (a.p * b.n + a.n * b.p) ≤ (a.p * b.p + a.n * b.n) + 0
  rw [Nat.zero_add, Nat.add_zero] at hoa hob ⊢
  obtain ⟨k1, hk1⟩ := nat_exists_eq_add_of_le hoa
  obtain ⟨k2, hk2⟩ := nat_exists_eq_add_of_le hob
  rw [hk1, hk2, nat_mul_diff_identity a.n k1 b.n k2]
  exact Nat.le_add_right _ (k1 * k2)⟩

-- [T032]
theorem mul_pos {a b : Z} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) := ⟨by
  have hoa := ha.out; have hob := hb.out
  change 0 + a.n < a.p + 0 at hoa
  change 0 + b.n < b.p + 0 at hob
  change 0 + (a.p * b.n + a.n * b.p) < (a.p * b.p + a.n * b.n) + 0
  rw [Nat.zero_add, Nat.add_zero] at hoa hob ⊢
  obtain ⟨d1, hd1⟩ := nat_exists_succ_of_lt hoa
  obtain ⟨d2, hd2⟩ := nat_exists_succ_of_lt hob
  rw [hd1, hd2, nat_mul_diff_identity a.n (d1 + 1) b.n (d2 + 1)]
  have hprod : (d1 + 1) * (d2 + 1) = 1 + ((d1 + 1) * d2 + d1) := by
    rw [Nat.mul_succ, ← Nat.add_assoc ((d1 + 1) * d2) d1 1, Nat.add_comm ((d1 + 1) * d2 + d1) 1]
  rw [hprod]
  let base := (a.n + (d1 + 1)) * b.n + a.n * (b.n + (d2 + 1))
  change base + 1 ≤ base + (1 + ((d1 + 1) * d2 + d1))
  rw [← Nat.add_assoc base 1 ((d1 + 1) * d2 + d1)]
  exact Nat.le_add_right (base + 1) ((d1 + 1) * d2 + d1)⟩

theorem mul_pos_of_neg_of_neg {a b : Z} (ha : lt a zero) (hb : lt b zero) : lt zero (mul a b) := by
  have hna : lt zero (neg a) := neg_pos_iff_neg.mpr ha
  have hnb : lt zero (neg b) := neg_pos_iff_neg.mpr hb
  have hp : lt zero (mul (neg a) (neg b)) := mul_pos hna hnb
  have heq : eq (mul (neg a) (neg b)) (mul a b) :=
    eq_trans (mul_neg_left a (neg b)) (eq_trans (eq_neg (mul_neg_right a b)) (neg_neg (mul a b)))
  exact lt_of_eq_right hp heq

theorem mul_neg_of_pos_of_neg {a b : Z} (ha : lt zero a) (hb : lt b zero) : lt (mul a b) zero := by
  have hnb : lt zero (neg b) := neg_pos_iff_neg.mpr hb
  have hp : lt zero (mul a (neg b)) := mul_pos ha hnb
  have hp2 : lt zero (neg (mul a b)) := lt_of_eq_right hp (mul_neg_right a b)
  exact neg_pos_iff_neg.mp hp2

-- [T033]
theorem sq_nonneg (a : Z) : le zero (sq a) := by
  match trichotomy zero a with
  | Or.inl hpos => exact le_of_lt (mul_pos hpos hpos)
  | Or.inr (Or.inl hzero) =>
    have h0 : eq (sq a) zero := eq_trans (eq_mul (eq_symm hzero) (eq_symm hzero)) (mul_zero zero)
    exact le_of_eq_right (le_refl zero) (eq_symm h0)
  | Or.inr (Or.inr hneg) => exact le_of_lt (mul_pos_of_neg_of_neg hneg hneg)

-- [T034]
theorem sq_pos_of_ne_zero {a : Z} (hne : ne a zero) : lt zero (sq a) := by
  match trichotomy zero a with
  | Or.inl hpos => exact mul_pos hpos hpos
  | Or.inr (Or.inl hzero) => exact False.elim (hne (eq_symm hzero))
  | Or.inr (Or.inr hneg) => exact mul_pos_of_neg_of_neg hneg hneg

-- [T035]
theorem cube_pos_iff {a : Z} : lt zero (cube a) ↔ lt zero a := by
  constructor
  · intro hcube
    match trichotomy zero a with
    | Or.inl hpos => exact hpos
    | Or.inr (Or.inl hzero) =>
      have h0 : eq (cube a) zero :=
        eq_trans (eq_mul_right (sq a) (eq_symm hzero)) (zero_mul (sq a))
      exact False.elim (lt_irrefl zero (lt_of_eq_right hcube h0))
    | Or.inr (Or.inr hneg) =>
      have hsq : lt zero (sq a) := mul_pos_of_neg_of_neg hneg hneg
      have hcneg : lt (cube a) zero :=
        lt_of_eq_left (mul_comm a (sq a)) (mul_neg_of_pos_of_neg hsq hneg)
      exact False.elim (lt_irrefl zero (lt_trans hcube hcneg))
  · intro hpos
    exact mul_pos hpos (mul_pos hpos hpos)

-- [T036]
theorem mul_eq_zero {a b : Z} (h : eq (mul a b) zero) : eq a zero ∨ eq b zero := by
  match trichotomy zero a, trichotomy zero b with
  | _, Or.inr (Or.inl hb0) => exact Or.inr (eq_symm hb0)
  | Or.inr (Or.inl ha0), _ => exact Or.inl (eq_symm ha0)
  | Or.inl ha, Or.inl hb =>
    exact False.elim (lt_irrefl zero (lt_of_eq_right (mul_pos ha hb) h))
  | Or.inl ha, Or.inr (Or.inr hb) =>
    exact False.elim (lt_irrefl zero (lt_of_eq_left (eq_symm h) (mul_neg_of_pos_of_neg ha hb)))
  | Or.inr (Or.inr ha), Or.inl hb =>
    have hneg : lt (mul a b) zero :=
      lt_of_eq_left (mul_comm a b) (mul_neg_of_pos_of_neg hb ha)
    exact False.elim (lt_irrefl zero (lt_of_eq_left (eq_symm h) hneg))
  | Or.inr (Or.inr ha), Or.inr (Or.inr hb) =>
    exact False.elim (lt_irrefl zero (lt_of_eq_right (mul_pos_of_neg_of_neg ha hb) h))

-- [T037]
theorem mul_cancel_left {c a b : Z} (hc : ne c zero) (h : eq (mul c a) (mul c b)) : eq a b := by
  have hsub : eq (mul c (sub a b)) zero :=
    eq_trans (mul_sub c a b) (sub_eq_zero_iff.mpr h)
  match mul_eq_zero hsub with
  | Or.inl hc0 => exact False.elim (hc hc0)
  | Or.inr hab0 => exact sub_eq_zero_iff.mp hab0

-- [T038]
theorem lt_of_sq_le_sq_pos {a b : Z} (hb : lt zero b) (hsq : le (sq a) (sq b)) : le a b := by
  match trichotomy a b with
  | Or.inl hlt => exact le_of_lt hlt
  | Or.inr (Or.inl heq) => exact le_of_eq_left heq (le_refl b)
  | Or.inr (Or.inr hgt) =>
    have hdiff : lt zero (sub a b) := sub_pos_iff_lt.mpr hgt
    have ha : lt zero a := lt_trans hb hgt
    have hsum : lt zero (add a b) := lt_add_of_pos_of_nonneg ha (le_of_lt hb)
    have hprod : lt zero (mul (add a b) (sub a b)) := mul_pos hsum hdiff
    have hsq_pos : lt zero (sub (sq a) (sq b)) := lt_of_eq_right hprod (diff_sq a b)
    have hsq_gt : lt (sq b) (sq a) := sub_pos_iff_lt.mp hsq_pos
    exact False.elim (not_le_of_lt hsq_gt hsq)

end Z

/-- Constructive exact rational `num / (denPred + 1)` with strictly positive denominator. -/
structure RatQ where
  num : Z
  denPred : Nat
  deriving DecidableEq, Repr

namespace RatQ

def den (q : RatQ) : Nat := q.denPred + 1
def denZ (q : RatQ) : Z := Z.ofNat q.den
def ofZ (z : Z) : RatQ := ⟨z, 0⟩
def zero : RatQ := ⟨Z.zero, 0⟩
def one : RatQ := ⟨Z.one, 0⟩

def eq (a b : RatQ) : Prop := Z.eq (Z.mul a.num b.denZ) (Z.mul b.num a.denZ)
def lt (a b : RatQ) : Prop := Z.lt (Z.mul a.num b.denZ) (Z.mul b.num a.denZ)
def le (a b : RatQ) : Prop := Z.le (Z.mul a.num b.denZ) (Z.mul b.num a.denZ)

def add (a b : RatQ) : RatQ :=
  ⟨Z.add (Z.mul a.num b.denZ) (Z.mul b.num a.denZ), a.denPred * b.denPred + a.denPred + b.denPred⟩

def sub (a b : RatQ) : RatQ :=
  ⟨Z.sub (Z.mul a.num b.denZ) (Z.mul b.num a.denZ), a.denPred * b.denPred + a.denPred + b.denPred⟩

def mul (a b : RatQ) : RatQ :=
  ⟨Z.mul a.num b.num, a.denPred * b.denPred + a.denPred + b.denPred⟩

-- [T039]
theorem denZ_pos (q : RatQ) : Z.lt Z.zero q.denZ := ⟨by
  change 0 + 0 < (q.denPred + 1) + 0
  rw [Nat.add_zero, Nat.add_zero]
  exact Nat.zero_lt_succ q.denPred⟩

-- [T040]
theorem denZ_ne_zero (q : RatQ) : Z.ne q.denZ Z.zero :=
  Z.ne_of_gt (denZ_pos q)

private theorem den_mul_eq (p1 p2 : Nat) :
    (p1 * p2 + p1 + p2) + 1 = (p1 + 1) * (p2 + 1) := by
  rw [Nat.mul_succ, nat_add_mul p1 1 p2, Nat.one_mul, Nat.add_assoc (p1 * p2) p2 (p1 + 1),
      ← Nat.add_assoc p2 p1 1, Nat.add_comm p2 p1, ← Nat.add_assoc (p1 * p2) (p1 + p2) 1,
      ← Nat.add_assoc (p1 * p2) p1 p2]

theorem denZ_mul (a b : RatQ) :
    Z.eq (RatQ.denZ ⟨Z.zero, a.denPred * b.denPred + a.denPred + b.denPred⟩)
         (Z.mul a.denZ b.denZ) := ⟨by
  change ((a.denPred * b.denPred + a.denPred + b.denPred) + 1) + ((a.denPred + 1) * 0 + 0 * (b.denPred + 1))
       = ((a.denPred + 1) * (b.denPred + 1) + 0 * 0) + 0
  rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.add_zero, Nat.add_zero]
  exact den_mul_eq a.denPred b.denPred⟩

-- [T041]
theorem eq_refl (a : RatQ) : eq a a := Z.eq_refl _
-- [T042]
theorem eq_symm {a b : RatQ} (h : eq a b) : eq b a := Z.eq_symm h

-- [T043]
theorem eq_trans {a b c : RatQ} (h1 : eq a b) (h2 : eq b c) : eq a c := by
  have m1 : Z.eq (Z.mul b.denZ (Z.mul a.num c.denZ))
                 (Z.mul b.denZ (Z.mul c.num a.denZ)) := by
    have l1 : Z.eq (Z.mul b.denZ (Z.mul a.num c.denZ))
                   (Z.mul (Z.mul a.num b.denZ) c.denZ) :=
      Z.eq_trans (Z.mul_left_comm b.denZ a.num c.denZ)
        (Z.eq_symm (Z.mul_assoc a.num b.denZ c.denZ))
    have l2 : Z.eq (Z.mul (Z.mul a.num b.denZ) c.denZ)
                   (Z.mul b.num (Z.mul a.denZ c.denZ)) :=
      Z.eq_trans (Z.eq_mul_right c.denZ h1)
        (Z.eq_trans (Z.mul_assoc b.num a.denZ c.denZ)
          (Z.eq_mul_left b.num (Z.eq_refl _)))
    have l3 : Z.eq (Z.mul b.num (Z.mul a.denZ c.denZ))
                   (Z.mul (Z.mul b.num c.denZ) a.denZ) :=
      Z.eq_trans (Z.eq_mul_left b.num (Z.mul_comm a.denZ c.denZ))
        (Z.eq_symm (Z.mul_assoc b.num c.denZ a.denZ))
    have l4 : Z.eq (Z.mul (Z.mul b.num c.denZ) a.denZ)
                   (Z.mul b.denZ (Z.mul c.num a.denZ)) :=
      Z.eq_trans (Z.eq_mul_right a.denZ h2)
        (Z.eq_trans (Z.mul_assoc c.num b.denZ a.denZ)
          (Z.mul_left_comm c.num b.denZ a.denZ))
    exact Z.eq_trans l1 (Z.eq_trans l2 (Z.eq_trans l3 l4))
  exact Z.mul_cancel_left (denZ_ne_zero b) m1

end RatQ

/-! ## Section 2: Law I — Kepler-Coulomb Laplace-Runge-Lenz, Pauli `so(4)` & `1/r^2` Obstruction -/

/-- Exact 3D Cartesian vector over `Z`. -/
structure Vec3 where
  x : Z
  y : Z
  z : Z
  deriving DecidableEq, Repr

namespace Vec3

def zero : Vec3 := ⟨Z.zero, Z.zero, Z.zero⟩
def add (u v : Vec3) : Vec3 := ⟨Z.add u.x v.x, Z.add u.y v.y, Z.add u.z v.z⟩
def neg (u : Vec3) : Vec3 := ⟨Z.neg u.x, Z.neg u.y, Z.neg u.z⟩
def sub (u v : Vec3) : Vec3 := ⟨Z.sub u.x v.x, Z.sub u.y v.y, Z.sub u.z v.z⟩
def scale (s : Z) (u : Vec3) : Vec3 := ⟨Z.mul s u.x, Z.mul s u.y, Z.mul s u.z⟩

def dot (u v : Vec3) : Z :=
  Z.add (Z.add (Z.mul u.x v.x) (Z.mul u.y v.y)) (Z.mul u.z v.z)

def normSq (u : Vec3) : Z := dot u u

def cross (u v : Vec3) : Vec3 :=
  ⟨Z.sub (Z.mul u.y v.z) (Z.mul u.z v.y),
   Z.sub (Z.mul u.z v.x) (Z.mul u.x v.z),
   Z.sub (Z.mul u.x v.y) (Z.mul u.y v.x)⟩

structure eq (u v : Vec3) : Prop where
  hx : Z.eq u.x v.x
  hy : Z.eq u.y v.y
  hz : Z.eq u.z v.z

def ne (u v : Vec3) : Prop := ¬ eq u v

-- [T044]
theorem eq_refl (u : Vec3) : eq u u := ⟨Z.eq_refl _, Z.eq_refl _, Z.eq_refl _⟩
-- [T045]
theorem eq_symm {u v : Vec3} (h : eq u v) : eq v u :=
  ⟨Z.eq_symm h.hx, Z.eq_symm h.hy, Z.eq_symm h.hz⟩
-- [T046]
theorem eq_trans {u v w : Vec3} (h1 : eq u v) (h2 : eq v w) : eq u w :=
  ⟨Z.eq_trans h1.hx h2.hx, Z.eq_trans h1.hy h2.hy, Z.eq_trans h1.hz h2.hz⟩

-- [T047]
theorem dot_comm (u v : Vec3) : Z.eq (dot u v) (dot v u) :=
  Z.eq_add (Z.eq_add (Z.mul_comm u.x v.x) (Z.mul_comm u.y v.y)) (Z.mul_comm u.z v.z)

-- [T048]
theorem dot_congr {u1 u2 v1 v2 : Vec3} (hu : eq u1 u2) (hv : eq v1 v2) :
    Z.eq (dot u1 v1) (dot u2 v2) :=
  Z.eq_add (Z.eq_add (Z.eq_mul hu.hx hv.hx) (Z.eq_mul hu.hy hv.hy)) (Z.eq_mul hu.hz hv.hz)

-- [T049]
theorem dot_scale_left (s : Z) (u v : Vec3) :
    Z.eq (dot (scale s u) v) (Z.mul s (dot u v)) := by
  have hx := Z.mul_assoc s u.x v.x
  have hy := Z.mul_assoc s u.y v.y
  have hz := Z.mul_assoc s u.z v.z
  have hxy : Z.eq (Z.add (Z.mul (Z.mul s u.x) v.x) (Z.mul (Z.mul s u.y) v.y))
                  (Z.mul s (Z.add (Z.mul u.x v.x) (Z.mul u.y v.y))) :=
    Z.eq_trans (Z.eq_add hx hy) (Z.eq_symm (Z.mul_add s _ _))
  exact Z.eq_trans (Z.eq_add hxy hz) (Z.eq_symm (Z.mul_add s _ _))

-- [T050]
theorem dot_sub_left (u v w : Vec3) :
    Z.eq (dot (sub u v) w) (Z.sub (dot u w) (dot v w)) := by
  have hx := Z.sub_mul u.x v.x w.x
  have hy := Z.sub_mul u.y v.y w.y
  have hz := Z.sub_mul u.z v.z w.z
  have hxy : Z.eq (Z.add (Z.sub (Z.mul u.x w.x) (Z.mul v.x w.x))
                         (Z.sub (Z.mul u.y w.y) (Z.mul v.y w.y)))
                  (Z.sub (Z.add (Z.mul u.x w.x) (Z.mul u.y w.y))
                         (Z.add (Z.mul v.x w.x) (Z.mul v.y w.y))) :=
    Z.eq_trans (Z.add4_swap _ _ _ _)
      (Z.eq_add (Z.eq_refl _) (Z.eq_symm (Z.neg_add _ _)))
  have hxyz : Z.eq (Z.add (Z.sub (Z.add (Z.mul u.x w.x) (Z.mul u.y w.y))
                                 (Z.add (Z.mul v.x w.x) (Z.mul v.y w.y)))
                          (Z.sub (Z.mul u.z w.z) (Z.mul v.z w.z)))
                   (Z.sub (dot u w) (dot v w)) :=
    Z.eq_trans (Z.add4_swap _ _ _ _)
      (Z.eq_add (Z.eq_refl _) (Z.eq_symm (Z.neg_add _ _)))
  exact Z.eq_trans (Z.eq_add (Z.eq_trans (Z.eq_add hx hy) hxy) hz) hxyz

-- [T051]
theorem normSq_nonneg (u : Vec3) : Z.le Z.zero (normSq u) :=
  Z.le_add_nonneg (Z.le_add_nonneg (Z.sq_nonneg u.x) (Z.sq_nonneg u.y)) (Z.sq_nonneg u.z)

-- [T052]
theorem normSq_pos_of_ne_zero {u : Vec3} (hne : ne u zero) : Z.lt Z.zero (normSq u) := by
  match Z.trichotomy Z.zero u.x, Z.trichotomy Z.zero u.y, Z.trichotomy Z.zero u.z with
  | Or.inr (Or.inl hx0), Or.inr (Or.inl hy0), Or.inr (Or.inl hz0) =>
    exact False.elim (hne ⟨Z.eq_symm hx0, Z.eq_symm hy0, Z.eq_symm hz0⟩)
  | Or.inl hx, _, _ =>
    have h1 := Z.lt_add_of_pos_of_nonneg (Z.mul_pos hx hx) (Z.sq_nonneg u.y)
    exact Z.lt_add_of_pos_of_nonneg h1 (Z.sq_nonneg u.z)
  | Or.inr (Or.inr hx), _, _ =>
    have h1 := Z.lt_add_of_pos_of_nonneg (Z.mul_pos_of_neg_of_neg hx hx) (Z.sq_nonneg u.y)
    exact Z.lt_add_of_pos_of_nonneg h1 (Z.sq_nonneg u.z)
  | _, Or.inl hy, _ =>
    have h1 := Z.lt_of_eq_right
      (Z.lt_add_of_pos_of_nonneg (Z.mul_pos hy hy) (Z.sq_nonneg u.x))
      (Z.add_comm (Z.sq u.y) (Z.sq u.x))
    exact Z.lt_add_of_pos_of_nonneg h1 (Z.sq_nonneg u.z)
  | _, Or.inr (Or.inr hy), _ =>
    have h1 := Z.lt_of_eq_right
      (Z.lt_add_of_pos_of_nonneg (Z.mul_pos_of_neg_of_neg hy hy) (Z.sq_nonneg u.x))
      (Z.add_comm (Z.sq u.y) (Z.sq u.x))
    exact Z.lt_add_of_pos_of_nonneg h1 (Z.sq_nonneg u.z)
  | _, _, Or.inl hz =>
    have hxy := Z.le_add_nonneg (Z.sq_nonneg u.x) (Z.sq_nonneg u.y)
    exact Z.lt_of_eq_right
      (Z.lt_add_of_pos_of_nonneg (Z.mul_pos hz hz) hxy)
      (Z.add_comm (Z.sq u.z) _)
  | _, _, Or.inr (Or.inr hz) =>
    have hxy := Z.le_add_nonneg (Z.sq_nonneg u.x) (Z.sq_nonneg u.y)
    exact Z.lt_of_eq_right
      (Z.lt_add_of_pos_of_nonneg (Z.mul_pos_of_neg_of_neg hz hz) hxy)
      (Z.add_comm (Z.sq u.z) _)

-- [T053]
theorem cross_self_zero (u : Vec3) : eq (cross u u) zero :=
  ⟨Z.sub_eq_zero_iff.mpr (Z.mul_comm u.y u.z),
   Z.sub_eq_zero_iff.mpr (Z.mul_comm u.z u.x),
   Z.sub_eq_zero_iff.mpr (Z.mul_comm u.x u.y)⟩

-- [T054]
theorem cross_anticomm (u v : Vec3) : eq (cross u v) (neg (cross v u)) :=
  ⟨Z.eq_trans (Z.eq_sub (Z.mul_comm u.y v.z) (Z.mul_comm u.z v.y)) (Z.eq_symm (Z.neg_sub _ _)),
   Z.eq_trans (Z.eq_sub (Z.mul_comm u.z v.x) (Z.mul_comm u.x v.z)) (Z.eq_symm (Z.neg_sub _ _)),
   Z.eq_trans (Z.eq_sub (Z.mul_comm u.x v.y) (Z.mul_comm u.y v.x)) (Z.eq_symm (Z.neg_sub _ _))⟩

-- [T055]
theorem cross_scale_left (s : Z) (u v : Vec3) :
    eq (cross (scale s u) v) (scale s (cross u v)) :=
  ⟨Z.eq_trans (Z.eq_sub (Z.mul_assoc s u.y v.z) (Z.mul_assoc s u.z v.y)) (Z.eq_symm (Z.mul_sub s _ _)),
   Z.eq_trans (Z.eq_sub (Z.mul_assoc s u.z v.x) (Z.mul_assoc s u.x v.z)) (Z.eq_symm (Z.mul_sub s _ _)),
   Z.eq_trans (Z.eq_sub (Z.mul_assoc s u.x v.y) (Z.mul_assoc s u.y v.x)) (Z.eq_symm (Z.mul_sub s _ _))⟩

-- [T056]
theorem dot_cross_right_zero (u v : Vec3) : Z.eq (dot (cross u v) v) Z.zero := by
  let A := Z.mul (Z.mul u.y v.z) v.x
  let B := Z.mul (Z.mul u.z v.x) v.y
  let C := Z.mul (Z.mul u.x v.y) v.z
  have t1 : Z.eq (Z.mul (Z.sub (Z.mul u.y v.z) (Z.mul u.z v.y)) v.x) (Z.sub A B) := by
    have p2 : Z.eq (Z.mul (Z.mul u.z v.y) v.x) B :=
      Z.eq_trans (Z.mul_assoc u.z v.y v.x)
        (Z.eq_trans (Z.eq_mul_left u.z (Z.mul_comm v.y v.x)) (Z.eq_symm (Z.mul_assoc u.z v.x v.y)))
    exact Z.eq_trans (Z.sub_mul _ _ v.x) (Z.eq_sub (Z.eq_refl A) p2)
  have t2 : Z.eq (Z.mul (Z.sub (Z.mul u.z v.x) (Z.mul u.x v.z)) v.y) (Z.sub B C) := by
    have p2 : Z.eq (Z.mul (Z.mul u.x v.z) v.y) C :=
      Z.eq_trans (Z.mul_assoc u.x v.z v.y)
        (Z.eq_trans (Z.eq_mul_left u.x (Z.mul_comm v.z v.y)) (Z.eq_symm (Z.mul_assoc u.x v.y v.z)))
    exact Z.eq_trans (Z.sub_mul _ _ v.y) (Z.eq_sub (Z.eq_refl B) p2)
  have t3 : Z.eq (Z.mul (Z.sub (Z.mul u.x v.y) (Z.mul u.y v.x)) v.z) (Z.sub C A) := by
    have p2 : Z.eq (Z.mul (Z.mul u.y v.x) v.z) A :=
      Z.eq_trans (Z.mul_assoc u.y v.x v.z)
        (Z.eq_trans (Z.eq_mul_left u.y (Z.mul_comm v.x v.z)) (Z.eq_symm (Z.mul_assoc u.y v.z v.x)))
    exact Z.eq_trans (Z.sub_mul _ _ v.z) (Z.eq_sub (Z.eq_refl C) p2)
  exact Z.eq_trans (Z.eq_add (Z.eq_add t1 t2) t3) (Z.sub_telescope3 A B C)

-- [T057]
theorem dot_cross_left_zero (u v : Vec3) : Z.eq (dot (cross u v) u) Z.zero := by
  have hneg : eq (cross u v) (scale Z.negOne (cross v u)) := by
    have h1 := cross_anticomm u v
    have h2 : eq (neg (cross v u)) (scale Z.negOne (cross v u)) :=
      ⟨Z.eq_symm (Z.eq_trans (Z.mul_neg_left Z.one _) (Z.eq_neg (Z.one_mul _))),
       Z.eq_symm (Z.eq_trans (Z.mul_neg_left Z.one _) (Z.eq_neg (Z.one_mul _))),
       Z.eq_symm (Z.eq_trans (Z.mul_neg_left Z.one _) (Z.eq_neg (Z.one_mul _)))⟩
    exact eq_trans h1 h2
  exact Z.eq_trans (dot_congr hneg (eq_refl u))
    (Z.eq_trans (dot_scale_left Z.negOne (cross v u) u)
      (Z.eq_trans (Z.eq_mul_left Z.negOne (dot_cross_right_zero v u)) (Z.mul_zero Z.negOne)))

-- [T058]
theorem scalar_triple_cyclic (a b c : Vec3) :
    Z.eq (dot a (cross b c)) (dot (cross a b) c) := ⟨by
  -- Direct 3-term Nat ring rearrangement on `(a . (b x c))` vs `((a x b) . c)`
  -- Better: prove over Z via explicit 6-product commutation!
  have h : Z.eq (dot a (cross b c)) (dot (cross a b) c) := by
    have ax : Z.eq (Z.mul a.x (Z.sub (Z.mul b.y c.z) (Z.mul b.z c.y)))
                   (Z.sub (Z.mul (Z.mul a.x b.y) c.z) (Z.mul (Z.mul a.x b.z) c.y)) :=
      Z.eq_trans (Z.mul_sub a.x _ _)
        (Z.eq_sub (Z.eq_symm (Z.mul_assoc a.x b.y c.z)) (Z.eq_symm (Z.mul_assoc a.x b.z c.y)))
    have ay : Z.eq (Z.mul a.y (Z.sub (Z.mul b.z c.x) (Z.mul b.x c.z)))
                   (Z.sub (Z.mul (Z.mul a.y b.z) c.x) (Z.mul (Z.mul a.y b.x) c.z)) :=
      Z.eq_trans (Z.mul_sub a.y _ _)
        (Z.eq_sub (Z.eq_symm (Z.mul_assoc a.y b.z c.x)) (Z.eq_symm (Z.mul_assoc a.y b.x c.z)))
    have az : Z.eq (Z.mul a.z (Z.sub (Z.mul b.x c.y) (Z.mul b.y c.x)))
                   (Z.sub (Z.mul (Z.mul a.z b.x) c.y) (Z.mul (Z.mul a.z b.y) c.x)) :=
      Z.eq_trans (Z.mul_sub a.z _ _)
        (Z.eq_sub (Z.eq_symm (Z.mul_assoc a.z b.x c.y)) (Z.eq_symm (Z.mul_assoc a.z b.y c.x)))
    have cx : Z.eq (Z.mul (Z.sub (Z.mul a.y b.z) (Z.mul a.z b.y)) c.x)
                   (Z.sub (Z.mul (Z.mul a.y b.z) c.x) (Z.mul (Z.mul a.z b.y) c.x)) :=
      Z.sub_mul _ _ c.x
    have cy : Z.eq (Z.mul (Z.sub (Z.mul a.z b.x) (Z.mul a.x b.z)) c.y)
                   (Z.sub (Z.mul (Z.mul a.z b.x) c.y) (Z.mul (Z.mul a.x b.z) c.y)) :=
      Z.sub_mul _ _ c.y
    have cz : Z.eq (Z.mul (Z.sub (Z.mul a.x b.y) (Z.mul a.y b.x)) c.z)
                   (Z.sub (Z.mul (Z.mul a.x b.y) c.z) (Z.mul (Z.mul a.y b.x) c.z)) :=
      Z.sub_mul _ _ c.z
    let p1 := Z.mul (Z.mul a.x b.y) c.z
    let n1 := Z.mul (Z.mul a.x b.z) c.y
    let p2 := Z.mul (Z.mul a.y b.z) c.x
    let n2 := Z.mul (Z.mul a.y b.x) c.z
    let p3 := Z.mul (Z.mul a.z b.x) c.y
    let n3 := Z.mul (Z.mul a.z b.y) c.x
    have lhs1 := Z.eq_add (Z.eq_add ax ay) az
    have rhs1 := Z.eq_add (Z.eq_add cx cy) cz
    -- Show ((p1 - n1) + (p2 - n2)) + (p3 - n3) = ((p2 - n3) + (p3 - n1)) + (p1 - n2)
    have mid : Z.eq (Z.add (Z.add (Z.sub p1 n1) (Z.sub p2 n2)) (Z.sub p3 n3))
                    (Z.add (Z.add (Z.sub p2 n3) (Z.sub p3 n1)) (Z.sub p1 n2)) := by
      have u1 : Z.eq (Z.add (Z.sub p1 n1) (Z.sub p2 n2)) (Z.add (Z.sub p2 n1) (Z.sub p1 n2)) :=
        Z.eq_trans (Z.add4_swap p1 (Z.neg n1) p2 (Z.neg n2))
          (Z.eq_trans (Z.eq_add (Z.add_comm p1 p2) (Z.eq_refl _))
            (Z.add4_swap p2 p1 (Z.neg n1) (Z.neg n2)))
      have u2 : Z.eq (Z.add (Z.add (Z.sub p2 n1) (Z.sub p1 n2)) (Z.sub p3 n3))
                     (Z.add (Z.add (Z.sub p2 n1) (Z.sub p3 n3)) (Z.sub p1 n2)) :=
        Z.eq_trans (Z.add_assoc _ _ _)
          (Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.add_comm (Z.sub p1 n2) (Z.sub p3 n3)))
            (Z.eq_symm (Z.add_assoc _ _ _)))
      have u3 : Z.eq (Z.add (Z.sub p2 n1) (Z.sub p3 n3)) (Z.add (Z.sub p2 n3) (Z.sub p3 n1)) :=
        Z.eq_trans (Z.add4_swap p2 (Z.neg n1) p3 (Z.neg n3))
          (Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.add_comm (Z.neg n1) (Z.neg n3)))
            (Z.add4_swap p2 p3 (Z.neg n3) (Z.neg n1)))
      exact Z.eq_trans (Z.eq_add u1 (Z.eq_refl _))
        (Z.eq_trans u2 (Z.eq_add u3 (Z.eq_refl _)))
    exact Z.eq_trans lhs1 (Z.eq_trans mid (Z.eq_symm rhs1))
  exact h.out⟩

private theorem bac_cab_coord (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Z) :
    Z.eq (Z.sub (Z.mul a2 (Z.sub (Z.mul b1 c2) (Z.mul b2 c1)))
                (Z.mul a3 (Z.sub (Z.mul b3 c1) (Z.mul b1 c3))))
         (Z.sub (Z.mul (Z.add (Z.add (Z.mul a1 c1) (Z.mul a2 c2)) (Z.mul a3 c3)) b1)
                (Z.mul (Z.add (Z.add (Z.mul a1 b1) (Z.mul a2 b2)) (Z.mul a3 b3)) c1)) := by
  let t22 := Z.mul (Z.mul a2 c2) b1
  let s22 := Z.mul (Z.mul a2 b2) c1
  let t33 := Z.mul (Z.mul a3 c3) b1
  let s33 := Z.mul (Z.mul a3 b3) c1
  let d11 := Z.mul (Z.mul a1 c1) b1
  have e1 : Z.eq (Z.mul a2 (Z.sub (Z.mul b1 c2) (Z.mul b2 c1))) (Z.sub t22 s22) := by
    have p1 : Z.eq (Z.mul a2 (Z.mul b1 c2)) t22 :=
      Z.eq_trans (Z.eq_mul_left a2 (Z.mul_comm b1 c2)) (Z.eq_symm (Z.mul_assoc a2 c2 b1))
    have p2 : Z.eq (Z.mul a2 (Z.mul b2 c1)) s22 := Z.eq_symm (Z.mul_assoc a2 b2 c1)
    exact Z.eq_trans (Z.mul_sub a2 _ _) (Z.eq_sub p1 p2)
  have e2 : Z.eq (Z.mul a3 (Z.sub (Z.mul b3 c1) (Z.mul b1 c3))) (Z.sub s33 t33) := by
    have p1 : Z.eq (Z.mul a3 (Z.mul b3 c1)) s33 := Z.eq_symm (Z.mul_assoc a3 b3 c1)
    have p2 : Z.eq (Z.mul a3 (Z.mul b1 c3)) t33 :=
      Z.eq_trans (Z.eq_mul_left a3 (Z.mul_comm b1 c3)) (Z.eq_symm (Z.mul_assoc a3 c3 b1))
    exact Z.eq_trans (Z.mul_sub a3 _ _) (Z.eq_sub p1 p2)
  have elhs : Z.eq (Z.sub (Z.sub t22 s22) (Z.sub s33 t33))
                   (Z.sub (Z.add t22 t33) (Z.add s22 s33)) := by
    have q1 : Z.eq (Z.neg (Z.sub s33 t33)) (Z.add t33 (Z.neg s33)) :=
      Z.eq_trans (Z.neg_add s33 (Z.neg t33))
        (Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.neg_neg t33)) (Z.add_comm _ t33))
    exact Z.eq_trans (Z.eq_add (Z.eq_refl _) q1)
      (Z.eq_trans (Z.add4_swap t22 (Z.neg s22) t33 (Z.neg s33))
        (Z.eq_add (Z.eq_refl _) (Z.eq_symm (Z.neg_add s22 s33))))
  have er1 : Z.eq (Z.mul (Z.add (Z.add (Z.mul a1 c1) (Z.mul a2 c2)) (Z.mul a3 c3)) b1)
                  (Z.add d11 (Z.add t22 t33)) :=
    Z.eq_trans (Z.add_mul _ _ b1)
      (Z.eq_trans (Z.eq_add (Z.add_mul _ _ b1) (Z.eq_refl t33)) (Z.add_assoc d11 t22 t33))
  have d11_eq : Z.eq (Z.mul (Z.mul a1 b1) c1) d11 :=
    Z.eq_trans (Z.mul_assoc a1 b1 c1)
      (Z.eq_trans (Z.eq_mul_left a1 (Z.mul_comm b1 c1)) (Z.eq_symm (Z.mul_assoc a1 c1 b1)))
  have er2 : Z.eq (Z.mul (Z.add (Z.add (Z.mul a1 b1) (Z.mul a2 b2)) (Z.mul a3 b3)) c1)
                  (Z.add d11 (Z.add s22 s33)) :=
    Z.eq_trans (Z.add_mul _ _ c1)
      (Z.eq_trans (Z.eq_add (Z.eq_trans (Z.add_mul _ _ c1) (Z.eq_add d11_eq (Z.eq_refl s22))) (Z.eq_refl s33))
        (Z.add_assoc d11 s22 s33))
  have cancel_d11 : Z.eq (Z.sub (Z.add d11 (Z.add t22 t33)) (Z.add d11 (Z.add s22 s33)))
                         (Z.sub (Z.add t22 t33) (Z.add s22 s33)) := by
    have c1 := Z.eq_add (Z.eq_refl (Z.add d11 (Z.add t22 t33))) (Z.neg_add d11 (Z.add s22 s33))
    have c2 := Z.add4_swap d11 (Z.add t22 t33) (Z.neg d11) (Z.neg (Z.add s22 s33))
    have c3 := Z.eq_add (Z.add_neg_cancel d11) (Z.eq_refl (Z.sub (Z.add t22 t33) (Z.add s22 s33)))
    exact Z.eq_trans c1 (Z.eq_trans c2 (Z.eq_trans c3 (Z.zero_add _)))
  exact Z.eq_trans (Z.eq_sub e1 e2)
    (Z.eq_trans elhs (Z.eq_symm (Z.eq_trans (Z.eq_sub er1 er2) cancel_d11)))

-- [T059]
theorem bac_cab (a b c : Vec3) :
    eq (cross a (cross b c)) (sub (scale (dot a c) b) (scale (dot a b) c)) := by
  have hx := bac_cab_coord a.x a.y a.z b.x b.y b.z c.x c.y c.z
  have hy0 := bac_cab_coord a.y a.z a.x b.y b.z b.x c.y c.z c.x
  have hdot_ac_y : Z.eq (Z.add (Z.add (Z.mul a.y c.y) (Z.mul a.z c.z)) (Z.mul a.x c.x)) (dot a c) :=
    Z.eq_trans (Z.add_comm _ (Z.mul a.x c.x)) (Z.eq_symm (Z.add_assoc _ _ _))
  have hdot_ab_y : Z.eq (Z.add (Z.add (Z.mul a.y b.y) (Z.mul a.z b.z)) (Z.mul a.x b.x)) (dot a b) :=
    Z.eq_trans (Z.add_comm _ (Z.mul a.x b.x)) (Z.eq_symm (Z.add_assoc _ _ _))
  have hy := Z.eq_trans hy0
    (Z.eq_sub (Z.eq_mul_right b.y hdot_ac_y) (Z.eq_mul_right c.y hdot_ab_y))
  have hz0 := bac_cab_coord a.z a.x a.y b.z b.x b.y c.z c.x c.y
  have hdot_ac_z : Z.eq (Z.add (Z.add (Z.mul a.z c.z) (Z.mul a.x c.x)) (Z.mul a.y c.y)) (dot a c) :=
    Z.eq_trans (Z.add_assoc (Z.mul a.z c.z) (Z.mul a.x c.x) (Z.mul a.y c.y))
      (Z.add_comm (Z.mul a.z c.z) _)
  have hdot_ab_z : Z.eq (Z.add (Z.add (Z.mul a.z b.z) (Z.mul a.x b.x)) (Z.mul a.y b.y)) (dot a b) :=
    Z.eq_trans (Z.add_assoc (Z.mul a.z b.z) (Z.mul a.x b.x) (Z.mul a.y b.y))
      (Z.add_comm (Z.mul a.z b.z) _)
  have hz := Z.eq_trans hz0
    (Z.eq_sub (Z.eq_mul_right b.z hdot_ac_z) (Z.eq_mul_right c.z hdot_ab_z))
  exact ⟨hx, hy, hz⟩

-- [T060]
theorem lagrange_3d (a b : Vec3) :
    Z.eq (normSq (cross a b)) (Z.sub (Z.mul (normSq a) (normSq b)) (Z.sq (dot a b))) := by
  -- (a x b) . (a x b) = a . (b x (a x b)) = a . ((b.b) a - (b.a) b) = (b.b)(a.a) - (b.a)(a.b)
  have s1 : Z.eq (dot (cross a b) (cross a b)) (dot a (cross b (cross a b))) :=
    Z.eq_symm (scalar_triple_cyclic a b (cross a b))
  have s2 : Z.eq (dot a (cross b (cross a b)))
                 (dot (sub (scale (dot b b) a) (scale (dot b a) b)) a) :=
    Z.eq_trans (dot_congr (eq_refl a) (bac_cab b a b))
      (dot_comm a (sub (scale (dot b b) a) (scale (dot b a) b)))
  have s3 : Z.eq (dot (sub (scale (dot b b) a) (scale (dot b a) b)) a)
                 (Z.sub (Z.mul (normSq b) (normSq a)) (Z.mul (dot b a) (dot b a))) :=
    Z.eq_trans (dot_sub_left (scale (dot b b) a) (scale (dot b a) b) a)
      (Z.eq_sub (dot_scale_left (dot b b) a a) (dot_scale_left (dot b a) b a))
  have s4 : Z.eq (Z.sub (Z.mul (normSq b) (normSq a)) (Z.sq (dot b a)))
                 (Z.sub (Z.mul (normSq a) (normSq b)) (Z.sq (dot a b))) :=
    Z.eq_sub (Z.mul_comm (normSq b) (normSq a)) (Z.eq_sq (dot_comm b a))
  exact Z.eq_trans s1 (Z.eq_trans s2 (Z.eq_trans s3 s4))

-- [T061]
theorem normSq_sub (u v : Vec3) :
    Z.eq (normSq (sub u v))
         (Z.add (Z.sub (normSq u) (Z.mul Z.two (dot u v))) (normSq v)) := by
  have hx := Z.sq_sub u.x v.x
  have hy := Z.sq_sub u.y v.y
  have hz := Z.sq_sub u.z v.z
  -- Combine 3 coordinates via Z.add4_swap
  have h2xy : Z.eq (Z.add (Z.neg (Z.mul Z.two (Z.mul u.x v.x))) (Z.neg (Z.mul Z.two (Z.mul u.y v.y))))
                   (Z.neg (Z.mul Z.two (Z.add (Z.mul u.x v.x) (Z.mul u.y v.y)))) :=
    Z.eq_trans (Z.eq_symm (Z.neg_add _ _))
      (Z.eq_neg (Z.eq_symm (Z.mul_add Z.two _ _)))
  have hxy : Z.eq (Z.add (Z.add (Z.sub (Z.sq u.x) (Z.mul Z.two (Z.mul u.x v.x))) (Z.sq v.x))
                         (Z.add (Z.sub (Z.sq u.y) (Z.mul Z.two (Z.mul u.y v.y))) (Z.sq v.y)))
                  (Z.add (Z.sub (Z.add (Z.sq u.x) (Z.sq u.y))
                                (Z.mul Z.two (Z.add (Z.mul u.x v.x) (Z.mul u.y v.y))))
                         (Z.add (Z.sq v.x) (Z.sq v.y))) := by
    have a1 := Z.add4_swap (Z.sub (Z.sq u.x) (Z.mul Z.two (Z.mul u.x v.x))) (Z.sq v.x)
                           (Z.sub (Z.sq u.y) (Z.mul Z.two (Z.mul u.y v.y))) (Z.sq v.y)
    have a2 := Z.add4_swap (Z.sq u.x) (Z.neg (Z.mul Z.two (Z.mul u.x v.x)))
                           (Z.sq u.y) (Z.neg (Z.mul Z.two (Z.mul u.y v.y)))
    exact Z.eq_trans a1 (Z.eq_add (Z.eq_trans a2 (Z.eq_add (Z.eq_refl _) h2xy)) (Z.eq_refl _))
  have h2xyz : Z.eq (Z.add (Z.neg (Z.mul Z.two (Z.add (Z.mul u.x v.x) (Z.mul u.y v.y))))
                           (Z.neg (Z.mul Z.two (Z.mul u.z v.z))))
                    (Z.neg (Z.mul Z.two (dot u v))) :=
    Z.eq_trans (Z.eq_symm (Z.neg_add _ _))
      (Z.eq_neg (Z.eq_symm (Z.mul_add Z.two _ _)))
  have hxyz : Z.eq (Z.add (Z.add (Z.sub (Z.add (Z.sq u.x) (Z.sq u.y))
                                        (Z.mul Z.two (Z.add (Z.mul u.x v.x) (Z.mul u.y v.y))))
                                 (Z.add (Z.sq v.x) (Z.sq v.y)))
                          (Z.add (Z.sub (Z.sq u.z) (Z.mul Z.two (Z.mul u.z v.z))) (Z.sq v.z)))
                   (Z.add (Z.sub (normSq u) (Z.mul Z.two (dot u v))) (normSq v)) := by
    have a1 := Z.add4_swap (Z.sub (Z.add (Z.sq u.x) (Z.sq u.y))
                                  (Z.mul Z.two (Z.add (Z.mul u.x v.x) (Z.mul u.y v.y))))
                           (Z.add (Z.sq v.x) (Z.sq v.y))
                           (Z.sub (Z.sq u.z) (Z.mul Z.two (Z.mul u.z v.z)))
                           (Z.sq v.z)
    have a2 := Z.add4_swap (Z.add (Z.sq u.x) (Z.sq u.y))
                           (Z.neg (Z.mul Z.two (Z.add (Z.mul u.x v.x) (Z.mul u.y v.y))))
                           (Z.sq u.z)
                           (Z.neg (Z.mul Z.two (Z.mul u.z v.z)))
    exact Z.eq_trans a1 (Z.eq_add (Z.eq_trans a2 (Z.eq_add (Z.eq_refl _) h2xyz)) (Z.eq_refl _))
  exact Z.eq_trans (Z.eq_add (Z.eq_trans (Z.eq_add hx hy) hxy) hz) hxyz

end Vec3

/-- Orbital angular momentum `L = r x p`. -/
def angMom (r p : Vec3) : Vec3 := Vec3.cross r p

/-- Radius-scaled Laplace-Runge-Lenz vector `A_tilde = r (p x L) - m k r_vec`. -/
def lrlScaled (m k rScalar : Z) (r p : Vec3) : Vec3 :=
  Vec3.sub (Vec3.scale rScalar (Vec3.cross p (angMom r p))) (Vec3.scale (Z.mul m k) r)

-- [T062]
theorem angMom_perp_pos (r p : Vec3) : Z.eq (Vec3.dot (angMom r p) r) Z.zero :=
  Vec3.dot_cross_left_zero r p

-- [T063]
theorem angMom_perp_mom (r p : Vec3) : Z.eq (Vec3.dot (angMom r p) p) Z.zero :=
  Vec3.dot_cross_right_zero r p

-- [T064]
theorem lrl_orthog_angMom (m k rScalar : Z) (r p : Vec3) :
    Z.eq (Vec3.dot (lrlScaled m k rScalar r p) (angMom r p)) Z.zero := by
  let L := angMom r p
  have h1 := Vec3.dot_sub_left (Vec3.scale rScalar (Vec3.cross p L)) (Vec3.scale (Z.mul m k) r) L
  have h2 : Z.eq (Vec3.dot (Vec3.scale rScalar (Vec3.cross p L)) L) Z.zero :=
    Z.eq_trans (Vec3.dot_scale_left rScalar (Vec3.cross p L) L)
      (Z.eq_trans (Z.eq_mul_left rScalar (Vec3.dot_cross_right_zero p L)) (Z.mul_zero rScalar))
  have h3 : Z.eq (Vec3.dot (Vec3.scale (Z.mul m k) r) L) Z.zero :=
    Z.eq_trans (Vec3.dot_scale_left (Z.mul m k) r L)
      (Z.eq_trans (Z.eq_mul_left (Z.mul m k) (Z.eq_trans (Vec3.dot_comm r L) (angMom_perp_pos r p)))
        (Z.mul_zero (Z.mul m k)))
  exact Z.eq_trans h1 (Z.eq_trans (Z.eq_sub h2 h3) (Z.sub_self Z.zero))

-- [T065]
theorem cross_mom_angMom_dot_pos (r p : Vec3) :
    Z.eq (Vec3.dot (Vec3.cross p (angMom r p)) r) (Vec3.normSq (angMom r p)) := by
  let L := angMom r p
  have s1 : Z.eq (Vec3.dot (Vec3.cross p L) r) (Vec3.dot r (Vec3.cross p L)) :=
    Vec3.dot_comm (Vec3.cross p L) r
  have s2 : Z.eq (Vec3.dot r (Vec3.cross p L)) (Vec3.dot (Vec3.cross r p) L) :=
    Vec3.scalar_triple_cyclic r p L
  exact Z.eq_trans s1 s2

-- [T066] Kepler conic-section orbit identity: `A_tilde . r = r (||L||^2 - m k r)` when `||r||^2 = r^2`.
theorem lrl_conic_orbit_identity (m k rScalar : Z) (r p : Vec3)
    (hshell : Z.eq (Vec3.normSq r) (Z.sq rScalar)) :
    Z.eq (Vec3.dot (lrlScaled m k rScalar r p) r)
         (Z.mul rScalar (Z.sub (Vec3.normSq (angMom r p)) (Z.mul (Z.mul m k) rScalar))) := by
  let L := angMom r p
  have s1 := Vec3.dot_sub_left (Vec3.scale rScalar (Vec3.cross p L)) (Vec3.scale (Z.mul m k) r) r
  have s2 : Z.eq (Vec3.dot (Vec3.scale rScalar (Vec3.cross p L)) r)
                 (Z.mul rScalar (Vec3.normSq L)) :=
    Z.eq_trans (Vec3.dot_scale_left rScalar (Vec3.cross p L) r)
      (Z.eq_mul_left rScalar (cross_mom_angMom_dot_pos r p))
  have s3 : Z.eq (Vec3.dot (Vec3.scale (Z.mul m k) r) r)
                 (Z.mul rScalar (Z.mul (Z.mul m k) rScalar)) :=
    Z.eq_trans (Vec3.dot_scale_left (Z.mul m k) r r)
      (Z.eq_trans (Z.eq_mul_left (Z.mul m k) hshell)
        (Z.mul_left_comm (Z.mul m k) rScalar rScalar))
  exact Z.eq_trans s1 (Z.eq_trans (Z.eq_sub s2 s3) (Z.eq_symm (Z.mul_sub rScalar _ _)))

-- [T067]
theorem cross_mom_angMom_normSq (r p : Vec3) :
    Z.eq (Vec3.normSq (Vec3.cross p (angMom r p)))
         (Z.mul (Vec3.normSq p) (Vec3.normSq (angMom r p))) := by
  let L := angMom r p
  have hlag := Vec3.lagrange_3d p L
  have h0 : Z.eq (Z.sq (Vec3.dot p L)) Z.zero :=
    Z.eq_trans (Z.eq_sq (Z.eq_trans (Vec3.dot_comm p L) (angMom_perp_mom r p)))
      (Z.mul_zero Z.zero)
  exact Z.eq_trans hlag
    (Z.eq_trans (Z.eq_sub (Z.eq_refl _) h0)
      (Z.eq_trans (Z.eq_add (Z.eq_refl _) ⟨rfl⟩) (Z.add_zero _)))

private theorem vec3_normSq_scale (s : Z) (u : Vec3) :
    Z.eq (Vec3.normSq (Vec3.scale s u)) (Z.mul (Z.sq s) (Vec3.normSq u)) :=
  Z.eq_trans (Vec3.dot_scale_left s u (Vec3.scale s u))
    (Z.eq_trans (Z.eq_mul_left s (Z.eq_trans (Vec3.dot_comm u (Vec3.scale s u)) (Vec3.dot_scale_left s u u)))
      (Z.eq_symm (Z.mul_assoc s s (Vec3.normSq u))))

-- [T068] Exact LRL eccentricity-energy quadratic `||A_tilde||^2 = r^2 (m^2 k^2 + 2 m E ||L||^2)`.
theorem lrl_normSq_energy_identity (m k rScalar energy : Z) (r p : Vec3)
    (hshell : Z.eq (Vec3.normSq r) (Z.sq rScalar))
    (henergy : Z.eq (Z.sub (Z.mul rScalar (Vec3.normSq p)) (Z.mul Z.two (Z.mul m k)))
                    (Z.mul (Z.mul Z.two m) (Z.mul rScalar energy))) :
    Z.eq (Vec3.normSq (lrlScaled m k rScalar r p))
         (Z.mul (Z.sq rScalar)
                (Z.add (Z.sq (Z.mul m k))
                       (Z.mul (Z.mul (Z.mul Z.two m) energy) (Vec3.normSq (angMom r p))))) := by
  let L := angMom r p
  let u := Vec3.scale rScalar (Vec3.cross p L)
  let v := Vec3.scale (Z.mul m k) r
  have s1 := Vec3.normSq_sub u v
  have hu : Z.eq (Vec3.normSq u) (Z.mul (Z.sq rScalar) (Z.mul (Vec3.normSq p) (Vec3.normSq L))) :=
    Z.eq_trans (vec3_normSq_scale rScalar (Vec3.cross p L))
      (Z.eq_mul_left (Z.sq rScalar) (cross_mom_angMom_normSq r p))
  have hv : Z.eq (Vec3.normSq v) (Z.mul (Z.sq rScalar) (Z.sq (Z.mul m k))) :=
    Z.eq_trans (vec3_normSq_scale (Z.mul m k) r)
      (Z.eq_trans (Z.eq_mul_left (Z.sq (Z.mul m k)) hshell)
        (Z.mul_comm (Z.sq (Z.mul m k)) (Z.sq rScalar)))
  have huv : Z.eq (Z.mul Z.two (Vec3.dot u v))
                  (Z.mul rScalar (Z.mul (Z.mul Z.two (Z.mul m k)) (Vec3.normSq L))) := by
    have d1 : Z.eq (Vec3.dot u v) (Z.mul rScalar (Z.mul (Z.mul m k) (Vec3.normSq L))) :=
      Z.eq_trans (Vec3.dot_scale_left rScalar (Vec3.cross p L) v)
        (Z.eq_mul_left rScalar
          (Z.eq_trans (Vec3.dot_comm (Vec3.cross p L) v)
            (Z.eq_trans (Vec3.dot_scale_left (Z.mul m k) r (Vec3.cross p L))
              (Z.eq_mul_left (Z.mul m k)
                (Z.eq_trans (Vec3.dot_comm r (Vec3.cross p L)) (cross_mom_angMom_dot_pos r p))))))
    exact Z.eq_trans (Z.eq_mul_left Z.two d1)
      (Z.eq_trans (Z.mul_left_comm Z.two rScalar _)
        (Z.eq_mul_left rScalar (Z.eq_symm (Z.mul_assoc Z.two (Z.mul m k) (Vec3.normSq L)))))
  have hdiff : Z.eq (Z.sub (Vec3.normSq u) (Z.mul Z.two (Vec3.dot u v)))
                    (Z.mul (Z.sq rScalar)
                           (Z.mul (Z.mul (Z.mul Z.two m) energy) (Vec3.normSq L))) := by
    have f1 : Z.eq (Z.mul (Z.sq rScalar) (Z.mul (Vec3.normSq p) (Vec3.normSq L)))
                   (Z.mul rScalar (Z.mul (Z.mul rScalar (Vec3.normSq p)) (Vec3.normSq L))) :=
      Z.eq_trans (Z.mul_assoc rScalar rScalar _)
        (Z.eq_mul_left rScalar (Z.eq_symm (Z.mul_assoc rScalar (Vec3.normSq p) (Vec3.normSq L))))
    have f2 : Z.eq (Z.sub (Z.mul rScalar (Z.mul (Z.mul rScalar (Vec3.normSq p)) (Vec3.normSq L)))
                          (Z.mul rScalar (Z.mul (Z.mul Z.two (Z.mul m k)) (Vec3.normSq L))))
                   (Z.mul rScalar
                          (Z.mul (Z.sub (Z.mul rScalar (Vec3.normSq p)) (Z.mul Z.two (Z.mul m k)))
                                 (Vec3.normSq L))) :=
      Z.eq_trans (Z.eq_symm (Z.mul_sub rScalar _ _))
        (Z.eq_mul_left rScalar (Z.eq_symm (Z.sub_mul _ _ (Vec3.normSq L))))
    have f3 : Z.eq (Z.mul rScalar (Z.mul (Z.mul (Z.mul Z.two m) (Z.mul rScalar energy)) (Vec3.normSq L)))
                   (Z.mul (Z.sq rScalar) (Z.mul (Z.mul (Z.mul Z.two m) energy) (Vec3.normSq L))) := by
      have g1 : Z.eq (Z.mul (Z.mul Z.two m) (Z.mul rScalar energy))
                     (Z.mul rScalar (Z.mul (Z.mul Z.two m) energy)) :=
        Z.mul_left_comm (Z.mul Z.two m) rScalar energy
      exact Z.eq_trans (Z.eq_mul_left rScalar (Z.eq_mul_right (Vec3.normSq L) g1))
        (Z.eq_trans (Z.eq_mul_left rScalar (Z.mul_assoc rScalar _ (Vec3.normSq L)))
          (Z.eq_symm (Z.mul_assoc rScalar rScalar _)))
    exact Z.eq_trans (Z.eq_sub (Z.eq_trans hu f1) huv)
      (Z.eq_trans f2 (Z.eq_trans (Z.eq_mul_left rScalar (Z.eq_mul_right (Vec3.normSq L) henergy)) f3))
  exact Z.eq_trans s1
    (Z.eq_trans (Z.eq_add hdiff hv)
      (Z.eq_trans (Z.add_comm _ _) (Z.eq_symm (Z.mul_add (Z.sq rScalar) _ _))))

-- [T069] Parabolic zero-energy orbit (`E = 0`) pins `||A_tilde||^2 = r^2 m^2 k^2` (eccentricity `e = 1`).
theorem lrl_parabolic_zero_energy (m k rScalar : Z) (r p : Vec3)
    (hshell : Z.eq (Vec3.normSq r) (Z.sq rScalar))
    (henergy0 : Z.eq (Z.sub (Z.mul rScalar (Vec3.normSq p)) (Z.mul Z.two (Z.mul m k))) Z.zero) :
    Z.eq (Vec3.normSq (lrlScaled m k rScalar r p))
         (Z.mul (Z.sq rScalar) (Z.sq (Z.mul m k))) := by
  have hz : Z.eq Z.zero (Z.mul (Z.mul Z.two m) (Z.mul rScalar Z.zero)) :=
    Z.eq_symm (Z.eq_trans (Z.eq_mul_left _ (Z.mul_zero rScalar)) (Z.mul_zero _))
  have hmain := lrl_normSq_energy_identity m k rScalar Z.zero r p hshell (Z.eq_trans henergy0 hz)
  have htail : Z.eq (Z.mul (Z.mul (Z.mul Z.two m) Z.zero) (Vec3.normSq (angMom r p))) Z.zero :=
    Z.eq_trans (Z.eq_mul_right _ (Z.mul_zero _)) (Z.zero_mul _)
  exact Z.eq_trans hmain
    (Z.eq_mul_left (Z.sq rScalar) (Z.eq_trans (Z.eq_add (Z.eq_refl _) htail) (Z.add_zero _)))

-- [T070] Bound elliptic orbit (`E < 0`, `m > 0`, `r > 0`, `||L||^2 > 0`) forces `||A_tilde||^2 < r^2 m^2 k^2` (`e^2 < 1`).
theorem lrl_bound_orbit_sub_parabolic (m k rScalar energy : Z) (r p : Vec3)
    (hm : Z.lt Z.zero m) (hr : Z.lt Z.zero rScalar)
    (he : Z.lt energy Z.zero) (hL : Z.lt Z.zero (Vec3.normSq (angMom r p)))
    (hshell : Z.eq (Vec3.normSq r) (Z.sq rScalar))
    (henergy : Z.eq (Z.sub (Z.mul rScalar (Vec3.normSq p)) (Z.mul Z.two (Z.mul m k)))
                    (Z.mul (Z.mul Z.two m) (Z.mul rScalar energy))) :
    Z.lt (Vec3.normSq (lrlScaled m k rScalar r p))
         (Z.mul (Z.sq rScalar) (Z.sq (Z.mul m k))) := by
  have h2 : Z.lt Z.zero Z.two := ⟨Nat.zero_lt_succ 1⟩
  have h2m : Z.lt Z.zero (Z.mul Z.two m) := Z.mul_pos h2 hm
  have h2me_neg : Z.lt (Z.mul (Z.mul Z.two m) energy) Z.zero := Z.mul_neg_of_pos_of_neg h2m he
  have hterm_neg : Z.lt (Z.mul (Z.mul (Z.mul Z.two m) energy) (Vec3.normSq (angMom r p))) Z.zero :=
    Z.lt_of_eq_left (Z.mul_comm _ _) (Z.mul_neg_of_pos_of_neg hL h2me_neg)
  have hr2 : Z.lt Z.zero (Z.sq rScalar) := Z.mul_pos hr hr
  have hprod_neg : Z.lt (Z.mul (Z.sq rScalar)
                               (Z.mul (Z.mul (Z.mul Z.two m) energy) (Vec3.normSq (angMom r p))))
                        Z.zero :=
    Z.mul_neg_of_pos_of_neg hr2 hterm_neg
  have hid := lrl_normSq_energy_identity m k rScalar energy r p hshell henergy
  have hdiff : Z.eq (Z.sub (Vec3.normSq (lrlScaled m k rScalar r p))
                           (Z.mul (Z.sq rScalar) (Z.sq (Z.mul m k))))
                    (Z.mul (Z.sq rScalar)
                           (Z.mul (Z.mul (Z.mul Z.two m) energy) (Vec3.normSq (angMom r p)))) := by
    let P := Z.mul (Z.sq rScalar) (Z.sq (Z.mul m k))
    let Q := Z.mul (Z.sq rScalar) (Z.mul (Z.mul (Z.mul Z.two m) energy) (Vec3.normSq (angMom r p)))
    have e1 := Z.eq_trans hid (Z.mul_add (Z.sq rScalar) _ _)
    have e2 : Z.eq (Z.sub (Z.add P Q) P) Q :=
      Z.eq_trans (Z.eq_add (Z.add_comm P Q) (Z.eq_refl (Z.neg P)))
        (Z.eq_trans (Z.add_assoc Q P (Z.neg P))
          (Z.eq_trans (Z.eq_add (Z.eq_refl Q) (Z.add_neg_cancel P)) (Z.add_zero Q)))
    exact Z.eq_trans (Z.eq_sub e1 (Z.eq_refl P)) e2
  have hneg_diff : Z.lt (Z.sub (Vec3.normSq (lrlScaled m k rScalar r p))
                               (Z.mul (Z.sq rScalar) (Z.sq (Z.mul m k))))
                        Z.zero :=
    Z.lt_of_eq_left hdiff hprod_neg
  have hpos_rev : Z.lt Z.zero (Z.sub (Z.mul (Z.sq rScalar) (Z.sq (Z.mul m k)))
                                     (Vec3.normSq (lrlScaled m k rScalar r p))) :=
    Z.lt_of_eq_right (Z.neg_pos_iff_neg.mpr hneg_diff) (Z.neg_sub _ _)
  exact Z.sub_pos_iff_lt.mp hpos_rev

/-- Pauli `so(4)` orbital shell sum `\sum_{\ell=0}^{n-1} (2\ell + 1)`. -/
def pauliOrbitalSum : Nat → Nat
  | 0 => 0
  | n + 1 => pauliOrbitalSum n + (2 * n + 1)

-- [T071] Exact Pauli `so(4)` shell degeneracy `\sum_{\ell=0}^{n-1} (2\ell + 1) = n^2`.
theorem pauli_shell_degeneracy : ∀ (n : Nat), pauliOrbitalSum n = n * n
  | 0 => rfl
  | n + 1 => by
    unfold pauliOrbitalSum
    rw [pauli_shell_degeneracy n]
    have h1 : (n + 1) * (n + 1) = n * n + (2 * n + 1) := by
      have h2n : 2 * n = n + n := by
        change (1 + 1) * n = n + n
        rw [nat_add_mul 1 1 n, Nat.one_mul]
      rw [Nat.mul_succ, nat_add_mul n 1 n, Nat.one_mul,
          Nat.add_assoc (n * n) n (n + 1), ← Nat.add_assoc n n 1, ← h2n]
    exact h1.symm

-- [T072] Spinful hydrogenic shell degeneracy `2 \sum_{\ell=0}^{n-1} (2\ell + 1) = 2 n^2`.
theorem pauli_spinful_shell_degeneracy (n : Nat) :
    2 * pauliOrbitalSum n = 2 * (n * n) :=
  congrArg (2 * ·) (pauli_shell_degeneracy n)

-- [T073] `so(4) ≅ su(2)_+ ⊕ su(2)_-` equal-Casimir representation dimension `(2j + 1)^2 = n^2` for `twoJ + 1 = n`.
theorem pauli_so4_equal_casimir_dim (twoJ n : Nat) (h : twoJ + 1 = n) :
    (twoJ + 1) * (twoJ + 1) = pauliOrbitalSum n := by
  rw [h, pauli_shell_degeneracy n]

-- [T074] Noble-gas / hydrogenic shells `n = 1, 2, 3, 4` -> `2, 8, 18, 32`.
theorem pauli_shells_1_to_4 :
    2 * pauliOrbitalSum 1 = 2 ∧
    2 * pauliOrbitalSum 2 = 8 ∧
    2 * pauliOrbitalSum 3 = 18 ∧
    2 * pauliOrbitalSum 4 = 32 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Time derivative of `L = r x p` under central force `r^4 F = -(k r + 2 beta) r_vec` (scaled by `m r^4`). -/
def angMomDotScaled (m k beta rScalar : Z) (r p : Vec3) : Vec3 :=
  Vec3.sub (Vec3.scale (Z.sq (Z.sq rScalar)) (Vec3.cross p p))
           (Vec3.scale (Z.mul m (Z.add (Z.mul k rScalar) (Z.mul Z.two beta))) (Vec3.cross r r))

-- [T075] Any central `1/r + beta/r^2` potential strictly conserves angular momentum `dL/dt = 0`.
theorem central_force_angMom_conserved (m k beta rScalar : Z) (r p : Vec3) :
    Vec3.eq (angMomDotScaled m k beta rScalar r p) Vec3.zero := by
  have hpp : Vec3.eq (Vec3.scale (Z.sq (Z.sq rScalar)) (Vec3.cross p p)) Vec3.zero := by
    have c0 := Vec3.cross_self_zero p
    exact ⟨Z.eq_trans (Z.eq_mul_left _ c0.hx) (Z.mul_zero _),
           Z.eq_trans (Z.eq_mul_left _ c0.hy) (Z.mul_zero _),
           Z.eq_trans (Z.eq_mul_left _ c0.hz) (Z.mul_zero _)⟩
  have hrr : Vec3.eq (Vec3.scale (Z.mul m (Z.add (Z.mul k rScalar) (Z.mul Z.two beta))) (Vec3.cross r r))
                     Vec3.zero := by
    have c0 := Vec3.cross_self_zero r
    exact ⟨Z.eq_trans (Z.eq_mul_left _ c0.hx) (Z.mul_zero _),
           Z.eq_trans (Z.eq_mul_left _ c0.hy) (Z.mul_zero _),
           Z.eq_trans (Z.eq_mul_left _ c0.hz) (Z.mul_zero _)⟩
  exact ⟨Z.eq_trans (Z.eq_sub hpp.hx hrr.hx) (Z.sub_self Z.zero),
         Z.eq_trans (Z.eq_sub hpp.hy hrr.hy) (Z.sub_self Z.zero),
         Z.eq_trans (Z.eq_sub hpp.hz hrr.hz) (Z.sub_self Z.zero)⟩

/-- Cleared-denominator `r^4 dA/dt` for `A = p x L - m k r_vec / r` under `V(r) = -k/r + beta/r^2`:
    `r^4 dA/dt = -(k r + 2 beta)(r x L) - k r (r^2 p - (r . p) r)`. -/
def lrlDotScaled (k beta rScalar : Z) (r p : Vec3) : Vec3 :=
  Vec3.sub
    (Vec3.scale (Z.neg (Z.add (Z.mul k rScalar) (Z.mul Z.two beta))) (Vec3.cross r (angMom r p)))
    (Vec3.scale (Z.mul k rScalar)
      (Vec3.sub (Vec3.scale (Z.sq rScalar) p) (Vec3.scale (Vec3.dot r p) r)))

-- [T076] Exact cancellation of unperturbed Kepler LRL derivative and isolation of `-2 beta (r x L)`.
theorem inverse_sq_perturbation_lrl_drift (k beta rScalar : Z) (r p : Vec3)
    (hshell : Z.eq (Vec3.normSq r) (Z.sq rScalar)) :
    Vec3.eq (lrlDotScaled k beta rScalar r p)
            (Vec3.scale (Z.neg (Z.mul Z.two beta)) (Vec3.cross r (angMom r p))) := by
  -- By BAC-CAB: r x (r x p) = (r . p) r - (r . r) p = (r . p) r - r^2 p
  have hbc := Vec3.bac_cab r r p
  have hrxL : Vec3.eq (Vec3.cross r (angMom r p))
                      (Vec3.sub (Vec3.scale (Vec3.dot r p) r) (Vec3.scale (Z.sq rScalar) p)) :=
    Vec3.eq_trans hbc
      ⟨Z.eq_sub (Z.eq_refl _) (Z.eq_mul_right p.x hshell),
       Z.eq_sub (Z.eq_refl _) (Z.eq_mul_right p.y hshell),
       Z.eq_sub (Z.eq_refl _) (Z.eq_mul_right p.z hshell)⟩
  let u := Vec3.cross r (angMom r p)
  let kr := Z.mul k rScalar
  let b2 := Z.mul Z.two beta
  -- Note -(r^2 p - (r.p)r) = (r.p)r - r^2 p = u, so -(kr + 2b) u - kr (-u) = -2b u
  have coord_cancel : ∀ (ux w1 w2 : Z),
      Z.eq ux (Z.sub w1 w2) →
      Z.eq (Z.sub (Z.mul (Z.neg (Z.add kr b2)) ux) (Z.mul kr (Z.sub w2 w1)))
           (Z.mul (Z.neg b2) ux) := by
    intro ux w1 w2 hux
    have hneg_w : Z.eq (Z.sub w2 w1) (Z.neg ux) :=
      Z.eq_symm (Z.eq_trans (Z.eq_neg hux) (Z.neg_sub w1 w2))
    have t1 : Z.eq (Z.mul (Z.neg (Z.add kr b2)) ux)
                   (Z.add (Z.neg (Z.mul kr ux)) (Z.mul (Z.neg b2) ux)) :=
      Z.eq_trans (Z.eq_mul_right ux (Z.neg_add kr b2))
        (Z.eq_trans (Z.add_mul (Z.neg kr) (Z.neg b2) ux)
          (Z.eq_add (Z.mul_neg_left kr ux) (Z.eq_refl _)))
    have t2 : Z.eq (Z.neg (Z.mul kr (Z.sub w2 w1))) (Z.mul kr ux) :=
      Z.eq_trans (Z.eq_neg (Z.eq_trans (Z.eq_mul_left kr hneg_w) (Z.mul_neg_right kr ux)))
        (Z.neg_neg (Z.mul kr ux))
    have t3 : Z.eq (Z.add (Z.add (Z.neg (Z.mul kr ux)) (Z.mul (Z.neg b2) ux)) (Z.mul kr ux))
                   (Z.mul (Z.neg b2) ux) :=
      Z.eq_trans (Z.add_assoc _ _ _)
        (Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.add_comm _ (Z.mul kr ux)))
          (Z.eq_trans (Z.eq_symm (Z.add_assoc _ _ _))
            (Z.eq_trans (Z.eq_add (Z.neg_add_cancel (Z.mul kr ux)) (Z.eq_refl _))
              (Z.zero_add _))))
    exact Z.eq_trans (Z.eq_add t1 t2) t3
  exact ⟨coord_cancel u.x _ _ hrxL.hx,
         coord_cancel u.y _ _ hrxL.hy,
         coord_cancel u.z _ _ hrxL.hz⟩

-- [T077] Unperturbed Kepler problem (`beta = 0`) conserves LRL vector (`r^4 dA/dt = 0`).
theorem kepler_unperturbed_lrl_conserved (k rScalar : Z) (r p : Vec3)
    (hshell : Z.eq (Vec3.normSq r) (Z.sq rScalar)) :
    Vec3.eq (lrlDotScaled k Z.zero rScalar r p) Vec3.zero := by
  have hdr := inverse_sq_perturbation_lrl_drift k Z.zero rScalar r p hshell
  have h0 : Z.eq (Z.neg (Z.mul Z.two Z.zero)) Z.zero :=
    Z.eq_trans (Z.eq_neg (Z.mul_zero Z.two)) ⟨rfl⟩
  let u := Vec3.cross r (angMom r p)
  exact Vec3.eq_trans hdr
    ⟨Z.eq_trans (Z.eq_mul_right u.x h0) (Z.zero_mul u.x),
     Z.eq_trans (Z.eq_mul_right u.y h0) (Z.zero_mul u.y),
     Z.eq_trans (Z.eq_mul_right u.z h0) (Z.zero_mul u.z)⟩

-- [T078] Squared precession drift rate `||r^4 dA/dt||^2 = 4 beta^2 r^2 ||L||^2`.
theorem inverse_sq_perturbation_drift_normSq (k beta rScalar : Z) (r p : Vec3)
    (hshell : Z.eq (Vec3.normSq r) (Z.sq rScalar)) :
    Z.eq (Vec3.normSq (lrlDotScaled k beta rScalar r p))
         (Z.mul (Z.mul Z.four (Z.sq beta))
                (Z.mul (Z.sq rScalar) (Vec3.normSq (angMom r p)))) := by
  let L := angMom r p
  have hdr := inverse_sq_perturbation_lrl_drift k beta rScalar r p hshell
  have s1 := Vec3.dot_congr hdr hdr
  have s2 := vec3_normSq_scale (Z.neg (Z.mul Z.two beta)) (Vec3.cross r L)
  have hcoef : Z.eq (Z.sq (Z.neg (Z.mul Z.two beta))) (Z.mul Z.four (Z.sq beta)) :=
    Z.eq_trans (Z.sq_neg (Z.mul Z.two beta))
      (Z.eq_trans (Z.sq_mul Z.two beta) (Z.eq_mul_right (Z.sq beta) ⟨rfl⟩))
  have hrxL : Z.eq (Vec3.normSq (Vec3.cross r L)) (Z.mul (Z.sq rScalar) (Vec3.normSq L)) := by
    have hlag := Vec3.lagrange_3d r L
    have hdot0 : Z.eq (Z.sq (Vec3.dot r L)) Z.zero :=
      Z.eq_trans (Z.eq_sq (Z.eq_trans (Vec3.dot_comm r L) (angMom_perp_pos r p)))
        (Z.mul_zero Z.zero)
    exact Z.eq_trans hlag
      (Z.eq_trans (Z.eq_sub (Z.eq_mul_right (Vec3.normSq L) hshell) hdot0)
        (Z.eq_trans (Z.eq_add (Z.eq_refl _) ⟨rfl⟩) (Z.add_zero _)))
  exact Z.eq_trans s1 (Z.eq_trans s2 (Z.eq_mul hcoef hrxL))

-- [T079] Strict 1/r^2 LRL conservation obstruction: whenever `beta ≠ 0`, `r > 0`, and `||L||^2 > 0`,
-- `dL/dt = 0` holds BUT `||r^4 dA/dt||^2 > 0` (`dA/dt ≠ 0`, orbital apsidal precession).
theorem inverse_sq_perturbation_obstruction (m k beta rScalar : Z) (r p : Vec3)
    (hbeta : Z.ne beta Z.zero) (hr : Z.lt Z.zero rScalar)
    (hL : Z.lt Z.zero (Vec3.normSq (angMom r p)))
    (hshell : Z.eq (Vec3.normSq r) (Z.sq rScalar)) :
    Vec3.eq (angMomDotScaled m k beta rScalar r p) Vec3.zero ∧
    Z.lt Z.zero (Vec3.normSq (lrlDotScaled k beta rScalar r p)) ∧
    Vec3.ne (lrlDotScaled k beta rScalar r p) Vec3.zero := by
  have h4 : Z.lt Z.zero Z.four := ⟨Nat.zero_lt_succ 3⟩
  have hb2 : Z.lt Z.zero (Z.sq beta) := Z.sq_pos_of_ne_zero hbeta
  have hr2 : Z.lt Z.zero (Z.sq rScalar) := Z.mul_pos hr hr
  have hpos_rhs : Z.lt Z.zero
      (Z.mul (Z.mul Z.four (Z.sq beta)) (Z.mul (Z.sq rScalar) (Vec3.normSq (angMom r p)))) :=
    Z.mul_pos (Z.mul_pos h4 hb2) (Z.mul_pos hr2 hL)
  have hnorm_eq := inverse_sq_perturbation_drift_normSq k beta rScalar r p hshell
  have hnorm_pos : Z.lt Z.zero (Vec3.normSq (lrlDotScaled k beta rScalar r p)) :=
    Z.lt_of_eq_right hpos_rhs (Z.eq_symm hnorm_eq)
  refine ⟨central_force_angMom_conserved m k beta rScalar r p, hnorm_pos, ?_⟩
  intro hzero
  have hz0 : Z.eq (Vec3.normSq (lrlDotScaled k beta rScalar r p)) Z.zero :=
    Z.eq_trans (Vec3.dot_congr hzero hzero) ⟨rfl⟩
  exact Z.lt_irrefl Z.zero (Z.lt_of_eq_right hnorm_pos hz0)

/-! ## Section 3: Law II — Belanger Hydraulic Jump, Lax Entropy & KdV Hirota Scattering -/

-- [T080] Exact Belanger conjugate-depth polynomial law:
-- when `2 * h1^2 * Fr1_sq = h2 * (h1 + h2)`, `(2 * h2 + h1)^2 = h1^2 * (1 + 8 * Fr1_sq)`.
theorem belanger_conjugate_depth_cleared (h1 h2 fr1Sq : Z)
    (hmom : Z.eq (Z.mul Z.two (Z.mul (Z.sq h1) fr1Sq)) (Z.mul h2 (Z.add h1 h2))) :
    Z.eq (Z.sq (Z.add (Z.mul Z.two h2) h1))
         (Z.mul (Z.sq h1) (Z.add Z.one (Z.mul Z.eight fr1Sq))) := by
  -- (2 h2 + h1)^2 = 4 h2^2 + 4 h2 h1 + h1^2 = 4 (h2 (h1 + h2)) + h1^2
  have s1 := Z.sq_add (Z.mul Z.two h2) h1
  have t1 : Z.eq (Z.sq (Z.mul Z.two h2)) (Z.mul Z.four (Z.sq h2)) :=
    Z.eq_trans (Z.sq_mul Z.two h2) (Z.eq_mul_right (Z.sq h2) ⟨rfl⟩)
  have t2 : Z.eq (Z.mul Z.two (Z.mul (Z.mul Z.two h2) h1))
                 (Z.mul Z.four (Z.mul h2 h1)) :=
    Z.eq_trans (Z.eq_mul_left Z.two (Z.mul_assoc Z.two h2 h1))
      (Z.eq_trans (Z.eq_symm (Z.mul_assoc Z.two Z.two (Z.mul h2 h1)))
        (Z.eq_mul_right (Z.mul h2 h1) ⟨rfl⟩))
  have t3 : Z.eq (Z.add (Z.mul Z.four (Z.sq h2)) (Z.mul Z.four (Z.mul h2 h1)))
                 (Z.mul Z.four (Z.mul h2 (Z.add h1 h2))) :=
    Z.eq_trans (Z.eq_symm (Z.mul_add Z.four (Z.sq h2) (Z.mul h2 h1)))
      (Z.eq_mul_left Z.four
        (Z.eq_trans (Z.add_comm (Z.sq h2) (Z.mul h2 h1))
          (Z.eq_symm (Z.mul_add h2 h1 h2))))
  have t4 : Z.eq (Z.mul Z.four (Z.mul h2 (Z.add h1 h2)))
                 (Z.mul (Z.sq h1) (Z.mul Z.eight fr1Sq)) := by
    have p1 := Z.eq_mul_left Z.four (Z.eq_symm hmom)
    have p2 : Z.eq (Z.mul Z.four (Z.mul Z.two (Z.mul (Z.sq h1) fr1Sq)))
                   (Z.mul Z.eight (Z.mul (Z.sq h1) fr1Sq)) :=
      Z.eq_trans (Z.eq_symm (Z.mul_assoc Z.four Z.two _))
        (Z.eq_mul_right _ ⟨rfl⟩)
    exact Z.eq_trans p1 (Z.eq_trans p2 (Z.mul_left_comm Z.eight (Z.sq h1) fr1Sq))
  have rhs_exp : Z.eq (Z.add (Z.mul (Z.sq h1) (Z.mul Z.eight fr1Sq)) (Z.sq h1))
                      (Z.mul (Z.sq h1) (Z.add Z.one (Z.mul Z.eight fr1Sq))) :=
    Z.eq_trans (Z.add_comm _ (Z.sq h1))
      (Z.eq_trans (Z.eq_add (Z.eq_symm (Z.mul_one (Z.sq h1))) (Z.eq_refl _))
        (Z.eq_symm (Z.mul_add (Z.sq h1) Z.one _)))
  exact Z.eq_trans s1
    (Z.eq_trans (Z.eq_add (Z.eq_trans (Z.eq_add t1 t2) (Z.eq_trans t3 t4)) (Z.eq_refl _))
      rhs_exp)

-- [T081] Exact rational Belanger depth-ratio conjugate law `(2 * (p / q) + 1)^2 = 1 + 8 * (frNum / q^2)`
-- after clearing `q^2 > 0` via constructive integral-domain cancellation (`q = qPred + 1 > 0`).
theorem belanger_conjugate_depth_rat (p frNum : Z) (qPred : Nat)
    (hmom : Z.eq (Z.mul Z.two (Z.mul (Z.sq (Z.ofNat (qPred + 1))) frNum))
                 (Z.mul (Z.sq (Z.ofNat (qPred + 1))) (Z.mul p (Z.add (Z.ofNat (qPred + 1)) p)))) :
    let q := Z.ofNat (qPred + 1)
    Z.eq (Z.sq (Z.add (Z.mul Z.two p) q))
         (Z.add (Z.sq q) (Z.mul Z.eight frNum)) := by
  let q := Z.ofNat (qPred + 1)
  have hq_pos : Z.lt Z.zero q := ⟨by
    change 0 + 0 < (qPred + 1) + 0
    rw [Nat.add_zero, Nat.add_zero]
    exact Nat.zero_lt_succ qPred⟩
  have hq2_ne : Z.ne (Z.sq q) Z.zero := Z.ne_of_gt (Z.mul_pos hq_pos hq_pos)
  have h1 : Z.eq (Z.mul (Z.sq q) (Z.mul Z.two frNum))
                 (Z.mul (Z.sq q) (Z.mul p (Z.add q p))) :=
    Z.eq_trans (Z.mul_left_comm (Z.sq q) Z.two frNum) hmom
  have h2 : Z.eq (Z.mul Z.two frNum) (Z.mul p (Z.add q p)) :=
    Z.mul_cancel_left hq2_ne h1
  have s1 := Z.sq_add (Z.mul Z.two p) q
  have t1 : Z.eq (Z.sq (Z.mul Z.two p)) (Z.mul Z.four (Z.sq p)) :=
    Z.eq_trans (Z.sq_mul Z.two p) (Z.eq_mul_right (Z.sq p) ⟨rfl⟩)
  have t2 : Z.eq (Z.mul Z.two (Z.mul (Z.mul Z.two p) q)) (Z.mul Z.four (Z.mul p q)) :=
    Z.eq_trans (Z.eq_mul_left Z.two (Z.mul_assoc Z.two p q))
      (Z.eq_trans (Z.eq_symm (Z.mul_assoc Z.two Z.two (Z.mul p q)))
        (Z.eq_mul_right (Z.mul p q) ⟨rfl⟩))
  have t3 : Z.eq (Z.add (Z.mul Z.four (Z.sq p)) (Z.mul Z.four (Z.mul p q)))
                 (Z.mul Z.eight frNum) :=
    Z.eq_trans (Z.eq_symm (Z.mul_add Z.four (Z.sq p) (Z.mul p q)))
      (Z.eq_trans
        (Z.eq_mul_left Z.four
          (Z.eq_trans (Z.add_comm (Z.sq p) (Z.mul p q))
            (Z.eq_trans (Z.eq_symm (Z.mul_add p q p)) (Z.eq_symm h2))))
        (Z.eq_trans (Z.eq_symm (Z.mul_assoc Z.four Z.two frNum))
          (Z.eq_mul_right frNum ⟨rfl⟩)))
  exact Z.eq_trans s1
    (Z.eq_trans (Z.eq_add (Z.eq_trans (Z.eq_add t1 t2) t3) (Z.eq_refl _))
      (Z.add_comm _ (Z.sq q)))
/-- Cleared specific-energy head loss numerator `4 h1 h2 (E1 - E2) = 4 h1 h2 (h1 - h2) + (h1 + h2)(h2^2 - h1^2)`. -/
def belangerEnergyLossCleared (h1 h2 : Z) : Z :=
  Z.add (Z.mul (Z.mul Z.four (Z.mul h1 h2)) (Z.sub h1 h2))
        (Z.mul (Z.add h1 h2) (Z.sub (Z.sq h2) (Z.sq h1)))

-- [T082] Exact cubic specific-energy dissipation factorization `4 h1 h2 (E1 - E2) = (h2 - h1)^3`.
theorem belanger_specific_energy_cubic (h1 h2 : Z) :
    Z.eq (belangerEnergyLossCleared h1 h2) (Z.cube (Z.sub h2 h1)) := by
  let d := Z.sub h2 h1
  -- (h1 + h2)(h2^2 - h1^2) = (h2 + h1)^2 * (h2 - h1)
  have hds : Z.eq (Z.sub (Z.sq h2) (Z.sq h1)) (Z.mul (Z.add h2 h1) d) :=
    Z.eq_symm (Z.diff_sq h2 h1)
  have ht2 : Z.eq (Z.mul (Z.add h1 h2) (Z.sub (Z.sq h2) (Z.sq h1)))
                  (Z.mul d (Z.sq (Z.add h2 h1))) :=
    Z.eq_trans (Z.eq_mul (Z.add_comm h1 h2) hds)
      (Z.eq_trans (Z.eq_symm (Z.mul_assoc (Z.add h2 h1) (Z.add h2 h1) d))
        (Z.mul_comm (Z.sq (Z.add h2 h1)) d))
  have ht1 : Z.eq (Z.mul (Z.mul Z.four (Z.mul h1 h2)) (Z.sub h1 h2))
                  (Z.mul d (Z.neg (Z.mul Z.four (Z.mul h2 h1)))) := by
    have p1 : Z.eq (Z.sub h1 h2) (Z.neg d) := Z.eq_symm (Z.neg_sub h2 h1)
    have p2 : Z.eq (Z.mul h1 h2) (Z.mul h2 h1) := Z.mul_comm h1 h2
    exact Z.eq_trans (Z.eq_mul (Z.eq_mul_left Z.four p2) p1)
      (Z.eq_trans (Z.mul_neg_right _ d)
        (Z.eq_trans (Z.eq_symm (Z.mul_neg_left _ d)) (Z.mul_comm _ d)))
  -- (h2 + h1)^2 - 4 h2 h1 = (h2 - h1)^2
  have hsq_diff : Z.eq (Z.sub (Z.sq (Z.add h2 h1)) (Z.mul Z.four (Z.mul h2 h1)))
                       (Z.sq d) := by
    let s := Z.sq h2
    let m := Z.mul Z.two (Z.mul h2 h1)
    let q := Z.sq h1
    have h4 : Z.eq (Z.mul Z.four (Z.mul h2 h1)) (Z.add m m) :=
      Z.eq_trans (Z.eq_symm (Z.eq_mul_right (Z.mul h2 h1) ⟨rfl⟩))
        (Z.eq_trans (Z.mul_assoc Z.two Z.two (Z.mul h2 h1))
          (Z.eq_symm (Z.add_self_eq_two_mul m)))
    have e1 := Z.eq_sub (Z.sq_add h2 h1) h4
    have e2 : Z.eq (Z.sub (Z.add (Z.add s m) q) (Z.add m m))
                   (Z.add (Z.sub s m) q) := by
      have c1 := Z.eq_add (Z.eq_refl (Z.add (Z.add s m) q)) (Z.neg_add m m)
      have c2 := Z.add4_swap (Z.add s m) q (Z.neg m) (Z.neg m)
      have c3 : Z.eq (Z.add (Z.add s m) (Z.neg m)) s :=
        Z.eq_trans (Z.add_assoc s m (Z.neg m))
          (Z.eq_trans (Z.eq_add (Z.eq_refl s) (Z.add_neg_cancel m)) (Z.add_zero s))
      have c4 : Z.eq (Z.add s (Z.add q (Z.neg m))) (Z.add (Z.sub s m) q) :=
        Z.eq_trans (Z.eq_add (Z.eq_refl s) (Z.add_comm q (Z.neg m)))
          (Z.eq_symm (Z.add_assoc s (Z.neg m) q))
      exact Z.eq_trans c1 (Z.eq_trans c2 (Z.eq_trans (Z.eq_add c3 (Z.eq_refl _)) c4))
    exact Z.eq_trans e1 (Z.eq_trans e2 (Z.eq_symm (Z.sq_sub h2 h1)))
  exact Z.eq_trans (Z.eq_add ht1 ht2)
    (Z.eq_trans (Z.add_comm _ _)
      (Z.eq_trans (Z.eq_symm (Z.mul_add d (Z.sq (Z.add h2 h1)) (Z.neg (Z.mul Z.four (Z.mul h2 h1)))))
        (Z.eq_mul_left d hsq_diff)))

-- [T083] Lax entropy dissipation equivalence: `(h2 - h1)^3 > 0 ↔ h1 < h2`.
theorem belanger_dissipation_pos_iff (h1 h2 : Z) :
    Z.lt Z.zero (belangerEnergyLossCleared h1 h2) ↔ Z.lt h1 h2 := by
  have hcub := belanger_specific_energy_cubic h1 h2
  constructor
  · intro hpos
    have hc : Z.lt Z.zero (Z.cube (Z.sub h2 h1)) := Z.lt_of_eq_right hpos hcub
    exact Z.sub_pos_iff_lt.mp (Z.cube_pos_iff.mp hc)
  · intro hlt
    have hc : Z.lt Z.zero (Z.cube (Z.sub h2 h1)) := Z.cube_pos_iff.mpr (Z.sub_pos_iff_lt.mpr hlt)
    exact Z.lt_of_eq_right hc (Z.eq_symm hcub)

-- [T084] Rarefaction shock entropy violation: `h2 < h1 -> 4 h1 h2 (E1 - E2) < 0`.
theorem belanger_rarefaction_entropy_violation {h1 h2 : Z} (hlt : Z.lt h2 h1) :
    Z.lt (belangerEnergyLossCleared h1 h2) Z.zero := by
  have hrev : Z.lt Z.zero (Z.cube (Z.sub h1 h2)) :=
    Z.cube_pos_iff.mpr (Z.sub_pos_iff_lt.mpr hlt)
  have hneg_d : Z.eq (Z.cube (Z.sub h1 h2)) (Z.neg (Z.cube (Z.sub h2 h1))) := by
    have nd : Z.eq (Z.sub h1 h2) (Z.neg (Z.sub h2 h1)) := Z.eq_symm (Z.neg_sub h2 h1)
    have sq_nd : Z.eq (Z.sq (Z.sub h1 h2)) (Z.sq (Z.sub h2 h1)) :=
      Z.eq_trans (Z.eq_sq nd) (Z.sq_neg _)
    exact Z.eq_trans (Z.eq_mul nd sq_nd) (Z.mul_neg_left _ _)
  have hneg_cub : Z.lt (Z.cube (Z.sub h2 h1)) Z.zero :=
    Z.neg_pos_iff_neg.mp (Z.lt_of_eq_right hrev hneg_d)
  exact Z.lt_of_eq_left (belanger_specific_energy_cubic h1 h2) hneg_cub

-- [T085] Subcritical inflow jump impossibility: `h1 > 0`, `Fr1^2 ≤ 1`, and Belanger relation imply `¬ (h1 < h2)`.
theorem belanger_subcritical_jump_impossibility {h1 h2 fr1Sq : Z}
    (hh1 : Z.lt Z.zero h1)
    (hsub : Z.le fr1Sq Z.one)
    (hmom : Z.eq (Z.mul Z.two (Z.mul (Z.sq h1) fr1Sq)) (Z.mul h2 (Z.add h1 h2))) :
    ¬ Z.lt h1 h2 := by
  intro hgt
  have hbel := belanger_conjugate_depth_cleared h1 h2 fr1Sq hmom
  -- 1 + 8 Fr1^2 <= 9, so (2 h2 + h1)^2 <= (3 h1)^2
  have h8le : Z.le (Z.mul Z.eight fr1Sq) Z.eight := by
    have hd : Z.le Z.zero (Z.sub Z.one fr1Sq) := Z.sub_nonneg_iff_le.mpr hsub
    have h8d : Z.le Z.zero (Z.mul Z.eight (Z.sub Z.one fr1Sq)) :=
      Z.le_mul_nonneg ⟨Nat.zero_le 8⟩ hd
    have heq : Z.eq (Z.mul Z.eight (Z.sub Z.one fr1Sq)) (Z.sub Z.eight (Z.mul Z.eight fr1Sq)) :=
      Z.eq_trans (Z.mul_sub Z.eight Z.one fr1Sq) (Z.eq_sub (Z.mul_one Z.eight) (Z.eq_refl _))
    exact Z.sub_nonneg_iff_le.mp (Z.le_of_eq_right h8d heq)
  have h9 : Z.le (Z.add Z.one (Z.mul Z.eight fr1Sq)) (Z.ofNat 9) := by
    have hd : Z.le Z.zero (Z.sub Z.eight (Z.mul Z.eight fr1Sq)) := Z.sub_nonneg_iff_le.mpr h8le
    have heq : Z.eq (Z.sub Z.eight (Z.mul Z.eight fr1Sq))
                    (Z.sub (Z.ofNat 9) (Z.add Z.one (Z.mul Z.eight fr1Sq))) := by
      have nine_eq : Z.eq (Z.ofNat 9) (Z.add Z.one Z.eight) := ⟨rfl⟩
      exact Z.eq_symm (Z.eq_trans (Z.eq_sub nine_eq (Z.eq_refl _))
        (Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.neg_add Z.one _))
          (Z.eq_trans (Z.add4_swap Z.one Z.eight (Z.neg Z.one) _)
            (Z.eq_trans (Z.eq_add (Z.add_neg_cancel Z.one) (Z.eq_refl _)) (Z.zero_add _)))))
    exact Z.sub_nonneg_iff_le.mp (Z.le_of_eq_right hd heq)
  have hsq_le : Z.le (Z.sq (Z.add (Z.mul Z.two h2) h1)) (Z.sq (Z.mul Z.three h1)) := by
    have hd : Z.le Z.zero (Z.sub (Z.ofNat 9) (Z.add Z.one (Z.mul Z.eight fr1Sq))) :=
      Z.sub_nonneg_iff_le.mpr h9
    have hm : Z.le Z.zero (Z.mul (Z.sq h1) (Z.sub (Z.ofNat 9) (Z.add Z.one (Z.mul Z.eight fr1Sq)))) :=
      Z.le_mul_nonneg (Z.sq_nonneg h1) hd
    have h3h1 : Z.eq (Z.mul (Z.sq h1) (Z.ofNat 9)) (Z.sq (Z.mul Z.three h1)) :=
      Z.eq_trans (Z.mul_comm (Z.sq h1) (Z.ofNat 9))
        (Z.eq_symm (Z.eq_trans (Z.sq_mul Z.three h1) (Z.eq_mul_right (Z.sq h1) ⟨rfl⟩)))
    have hrew : Z.eq (Z.mul (Z.sq h1) (Z.sub (Z.ofNat 9) (Z.add Z.one (Z.mul Z.eight fr1Sq))))
                     (Z.sub (Z.sq (Z.mul Z.three h1)) (Z.sq (Z.add (Z.mul Z.two h2) h1))) :=
      Z.eq_trans (Z.mul_sub (Z.sq h1) _ _) (Z.eq_sub h3h1 (Z.eq_symm hbel))
    exact Z.sub_nonneg_iff_le.mp (Z.le_of_eq_right hm hrew)
  have h3pos : Z.lt Z.zero (Z.mul Z.three h1) := Z.mul_pos ⟨Nat.zero_lt_succ 2⟩ hh1
  have hlin : Z.le (Z.add (Z.mul Z.two h2) h1) (Z.mul Z.three h1) :=
    Z.lt_of_sq_le_sq_pos h3pos hsq_le
  -- Yet h1 < h2 -> 3 h1 < 2 h2 + h1!
  have hd_pos : Z.lt Z.zero (Z.sub h2 h1) := Z.sub_pos_iff_lt.mpr hgt
  have h2d_pos : Z.lt Z.zero (Z.mul Z.two (Z.sub h2 h1)) := Z.mul_pos ⟨Nat.zero_lt_succ 1⟩ hd_pos
  have hdiff_eq : Z.eq (Z.mul Z.two (Z.sub h2 h1))
                       (Z.sub (Z.add (Z.mul Z.two h2) h1) (Z.mul Z.three h1)) := by
    have three_h1 : Z.eq (Z.mul Z.three h1) (Z.add (Z.mul Z.two h1) h1) :=
      Z.eq_trans (Z.eq_mul_right h1 (⟨rfl⟩ : Z.eq Z.three (Z.add Z.two Z.one)))
        (Z.eq_trans (Z.add_mul Z.two Z.one h1) (Z.eq_add (Z.eq_refl _) (Z.one_mul h1)))
    have cancel_h1 : Z.eq (Z.sub (Z.add (Z.mul Z.two h2) h1) (Z.add (Z.mul Z.two h1) h1))
                          (Z.sub (Z.mul Z.two h2) (Z.mul Z.two h1)) :=
      Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.neg_add (Z.mul Z.two h1) h1))
        (Z.eq_trans (Z.add4_swap (Z.mul Z.two h2) h1 (Z.neg (Z.mul Z.two h1)) (Z.neg h1))
          (Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.add_comm h1 (Z.neg h1)))
            (Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.neg_add_cancel h1)) (Z.add_zero _))))
    exact Z.eq_trans (Z.mul_sub Z.two h2 h1)
      (Z.eq_symm (Z.eq_trans (Z.eq_sub (Z.eq_refl _) three_h1) cancel_h1))
  have hstrict : Z.lt (Z.mul Z.three h1) (Z.add (Z.mul Z.two h2) h1) :=
    Z.sub_pos_iff_lt.mp (Z.lt_of_eq_right h2d_pos hdiff_eq)
  exact Z.not_le_of_lt hstrict hlin

-- [T086] Canonical supercritical witnesses `Fr1^2 = 3 -> h2/h1 = 2` and `Fr1^2 = 6 -> h2/h1 = 3`.
theorem belanger_supercritical_witnesses :
    Z.eq (Z.sq (Z.add (Z.mul Z.two Z.two) Z.one)) (Z.add Z.one (Z.mul Z.eight Z.three)) ∧
    Z.eq (belangerEnergyLossCleared Z.one Z.two) Z.one ∧
    Z.eq (Z.sq (Z.add (Z.mul Z.two Z.three) Z.one)) (Z.add Z.one (Z.mul Z.eight (Z.ofNat 6))) ∧
    Z.eq (belangerEnergyLossCleared Z.one Z.three) Z.eight :=
  ⟨⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩⟩

-- [T087] KdV Hirota 2-soliton interaction gap `(k1 + k2)^2 - (k1 - k2)^2 = 4 k1 k2`.
theorem hirota_denom_minus_num (k1 k2 : Z) :
    Z.eq (Z.sub (Z.sq (Z.add k1 k2)) (Z.sq (Z.sub k1 k2)))
         (Z.mul Z.four (Z.mul k1 k2)) := by
  have hd := Z.diff_sq (Z.add k1 k2) (Z.sub k1 k2)
  have hsum : Z.eq (Z.add (Z.add k1 k2) (Z.sub k1 k2)) (Z.mul Z.two k1) :=
    Z.eq_trans (Z.add4_swap k1 k2 k1 (Z.neg k2))
      (Z.eq_trans (Z.eq_add (Z.add_self_eq_two_mul k1) (Z.add_neg_cancel k2))
        (Z.add_zero _))
  have hdif : Z.eq (Z.sub (Z.add k1 k2) (Z.sub k1 k2)) (Z.mul Z.two k2) := by
    have p1 : Z.eq (Z.neg (Z.sub k1 k2)) (Z.add (Z.neg k1) k2) :=
      Z.eq_trans (Z.neg_add k1 (Z.neg k2)) (Z.eq_add (Z.eq_refl _) (Z.neg_neg k2))
    exact Z.eq_trans (Z.eq_add (Z.eq_refl _) p1)
      (Z.eq_trans (Z.add4_swap k1 k2 (Z.neg k1) k2)
        (Z.eq_trans (Z.eq_add (Z.add_neg_cancel k1) (Z.add_self_eq_two_mul k2))
          (Z.zero_add _)))
  have hprod : Z.eq (Z.mul (Z.mul Z.two k1) (Z.mul Z.two k2))
                    (Z.mul Z.four (Z.mul k1 k2)) :=
    Z.eq_trans (Z.mul_four_swap Z.two k1 Z.two k2)
      (Z.eq_mul_right (Z.mul k1 k2) ⟨rfl⟩)
  exact Z.eq_trans (Z.eq_symm hd) (Z.eq_trans (Z.eq_mul hsum hdif) hprod)

-- [T088] Hirota numerator positivity `(k1 - k2)^2 > 0` for distinct wavenumbers `k1 ≠ k2`.
theorem hirota_num_pos {k1 k2 : Z} (hne : Z.ne k1 k2) :
    Z.lt Z.zero (Z.sq (Z.sub k1 k2)) :=
  Z.sq_pos_of_ne_zero (fun h0 => hne (Z.sub_eq_zero_iff.mp h0))

-- [T089] Hirota denominator strictly exceeds numerator `(k1 - k2)^2 < (k1 + k2)^2` for `k1, k2 > 0`.
theorem hirota_num_lt_denom {k1 k2 : Z} (hk1 : Z.lt Z.zero k1) (hk2 : Z.lt Z.zero k2) :
    Z.lt (Z.sq (Z.sub k1 k2)) (Z.sq (Z.add k1 k2)) := by
  have h4pos : Z.lt Z.zero (Z.mul Z.four (Z.mul k1 k2)) :=
    Z.mul_pos ⟨Nat.zero_lt_succ 3⟩ (Z.mul_pos hk1 hk2)
  have hdiff_pos : Z.lt Z.zero (Z.sub (Z.sq (Z.add k1 k2)) (Z.sq (Z.sub k1 k2))) :=
    Z.lt_of_eq_right h4pos (Z.eq_symm (hirota_denom_minus_num k1 k2))
  exact Z.sub_pos_iff_lt.mp hdiff_pos

-- [T090] Exact rational Hirota 2-soliton interaction ratio `0 < (k1 - k2)^2 / (k1 + k2)^2 < 1` over `RatQ`.
theorem hirota_ratio_unit_interval (k1 k2 : Nat)
    (hk1 : 0 < k1) (hk2 : 0 < k2) (hne : k1 ≠ k2) :
    let kz1 := Z.ofNat k1
    let kz2 := Z.ofNat k2
    let a12 : RatQ := ⟨Z.sq (Z.sub kz1 kz2), (k1 + k2) * (k1 + k2) - 1⟩
    RatQ.lt RatQ.zero a12 ∧ RatQ.lt a12 RatQ.one := by
  have hsum_pos : 0 < (k1 + k2) * (k1 + k2) := by
    obtain ⟨d1, hd1⟩ := nat_exists_succ_of_lt hk1
    rw [hd1]
    have hre : 0 + (d1 + 1) + k2 = (d1 + k2) + 1 := by
      rw [Nat.zero_add, Nat.add_assoc d1 1 k2, Nat.add_comm 1 k2, ← Nat.add_assoc d1 k2 1]
    rw [hre, Nat.mul_succ, Nat.add_succ]
    exact Nat.zero_lt_succ _
  obtain ⟨dp, hdp⟩ := nat_exists_succ_of_lt hsum_pos
  rw [Nat.zero_add] at hdp
  have hden : ((k1 + k2) * (k1 + k2) - 1) + 1 = (k1 + k2) * (k1 + k2) := by
    rw [hdp]
    rfl
  let kz1 := Z.ofNat k1
  let kz2 := Z.ofNat k2
  let a12 : RatQ := ⟨Z.sq (Z.sub kz1 kz2), (k1 + k2) * (k1 + k2) - 1⟩
  have hkz1 : Z.lt Z.zero kz1 := ⟨by change 0 + 0 < k1 + 0; rw [Nat.add_zero, Nat.add_zero]; exact hk1⟩
  have hkz2 : Z.lt Z.zero kz2 := ⟨by change 0 + 0 < k2 + 0; rw [Nat.add_zero, Nat.add_zero]; exact hk2⟩
  have hkne : Z.ne kz1 kz2 := fun heq => by
    have ho := heq.out
    change k1 + 0 = k2 + 0 at ho
    rw [Nat.add_zero, Nat.add_zero] at ho
    exact hne ho
  have hnum_pos : Z.lt Z.zero a12.num := hirota_num_pos hkne
  have hlt_den : Z.lt a12.num (Z.sq (Z.add kz1 kz2)) := hirota_num_lt_denom hkz1 hkz2
  have hdenZ_eq : Z.eq a12.denZ (Z.sq (Z.add kz1 kz2)) := ⟨by
    change (((k1 + k2) * (k1 + k2) - 1) + 1) + ((k1 + k2) * 0 + 0 * (k1 + k2))
         = ((k1 + k2) * (k1 + k2) + 0 * 0) + 0
    rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.add_zero, hden]
    rfl⟩
  constructor
  · -- RatQ.lt RatQ.zero a12: Z.zero * a12.denZ < a12.num * 1
    exact Z.lt_of_eq_left (Z.zero_mul a12.denZ)
      (Z.lt_of_eq_right hnum_pos (Z.eq_symm (Z.mul_one a12.num)))
  · -- RatQ.lt a12 RatQ.one: a12.num * 1 < 1 * a12.denZ
    exact Z.lt_of_eq_left (Z.mul_one a12.num)
      (Z.lt_of_eq_right hlt_den
        (Z.eq_trans (Z.eq_symm hdenZ_eq) (Z.eq_symm (Z.one_mul a12.denZ))))

-- [T091] Hirota symmetry `A_12(k1, k2) = A_12(k2, k1)` (numerator and denominator both symmetric).
theorem hirota_symmetry (k1 k2 : Z) :
    Z.eq (Z.sq (Z.sub k1 k2)) (Z.sq (Z.sub k2 k1)) ∧
    Z.eq (Z.sq (Z.add k1 k2)) (Z.sq (Z.add k2 k1)) :=
  ⟨Z.eq_trans (Z.eq_sq (Z.eq_symm (Z.neg_sub k2 k1))) (Z.sq_neg _),
   Z.eq_sq (Z.add_comm k1 k2)⟩

/-! ## Section 4: Law III — Wintner-Wielandt Finite-Dimensional `[A, B] = I_d` Obstruction (`d = 2, 3, 4`) -/

/-- `2 x 2` matrix over `Z`. -/
structure Mat2 where
  a00 : Z
  a01 : Z
  a10 : Z
  a11 : Z
  deriving DecidableEq, Repr

namespace Mat2

def id : Mat2 := ⟨Z.one, Z.zero, Z.zero, Z.one⟩
def scale (s : Z) (m : Mat2) : Mat2 :=
  ⟨Z.mul s m.a00, Z.mul s m.a01, Z.mul s m.a10, Z.mul s m.a11⟩
def sub (a b : Mat2) : Mat2 :=
  ⟨Z.sub a.a00 b.a00, Z.sub a.a01 b.a01, Z.sub a.a10 b.a10, Z.sub a.a11 b.a11⟩
def mul (a b : Mat2) : Mat2 :=
  ⟨Z.add (Z.mul a.a00 b.a00) (Z.mul a.a01 b.a10),
   Z.add (Z.mul a.a00 b.a01) (Z.mul a.a01 b.a11),
   Z.add (Z.mul a.a10 b.a00) (Z.mul a.a11 b.a10),
   Z.add (Z.mul a.a10 b.a01) (Z.mul a.a11 b.a11)⟩
def comm (a b : Mat2) : Mat2 := sub (mul a b) (mul b a)
def trace (m : Mat2) : Z := Z.add m.a00 m.a11

structure eq (a b : Mat2) : Prop where
  h00 : Z.eq a.a00 b.a00
  h01 : Z.eq a.a01 b.a01
  h10 : Z.eq a.a10 b.a10
  h11 : Z.eq a.a11 b.a11

-- [T092]
theorem trace_congr {a b : Mat2} (h : eq a b) : Z.eq (trace a) (trace b) :=
  Z.eq_add h.h00 h.h11

-- [T093]
theorem trace_sub (a b : Mat2) : Z.eq (trace (sub a b)) (Z.sub (trace a) (trace b)) :=
  Z.eq_trans (Z.add4_swap a.a00 (Z.neg b.a00) a.a11 (Z.neg b.a11))
    (Z.eq_add (Z.eq_refl _) (Z.eq_symm (Z.neg_add b.a00 b.a11)))

-- [T094]
theorem trace_mul_comm (a b : Mat2) : Z.eq (trace (mul a b)) (trace (mul b a)) :=
  Z.eq_trans (Z.add4_swap (Z.mul a.a00 b.a00) (Z.mul a.a01 b.a10) (Z.mul a.a10 b.a01) (Z.mul a.a11 b.a11))
    (Z.eq_add (Z.eq_add (Z.mul_comm a.a00 b.a00) (Z.mul_comm a.a10 b.a01))
              (Z.eq_add (Z.mul_comm a.a01 b.a10) (Z.mul_comm a.a11 b.a11)))

-- [T095]
theorem trace_comm_zero (a b : Mat2) : Z.eq (trace (comm a b)) Z.zero :=
  Z.eq_trans (trace_sub (mul a b) (mul b a))
    (Z.sub_eq_zero_iff.mpr (trace_mul_comm a b))

-- [T096]
theorem trace_scale_id (s : Z) : Z.eq (trace (scale s id)) (Z.mul Z.two s) :=
  Z.eq_trans (Z.eq_add (Z.mul_one s) (Z.mul_one s)) (Z.add_self_eq_two_mul s)

-- [T097] Wintner-Wielandt `d = 2` obstruction: `[A, B] = s I_2` is impossible for any `s ≠ 0` (including `s = 1` and rational clearing `s = D_A D_B > 0`).
theorem wintner_wielandt_obstruction (a b : Mat2) {s : Z} (hs : Z.ne s Z.zero) :
    ¬ eq (comm a b) (scale s id) := by
  intro heq
  have htr : Z.eq Z.zero (Z.mul Z.two s) :=
    Z.eq_trans (Z.eq_symm (trace_comm_zero a b))
      (Z.eq_trans (trace_congr heq) (trace_scale_id s))
  match Z.mul_eq_zero (Z.eq_symm htr) with
  | Or.inl h20 => exact Nat.noConfusion h20.out
  | Or.inr hs0 => exact hs hs0

-- [T098] Direct unit CCR obstruction `[A, B] ≠ I_2`.
theorem ccr_unit_obstruction (a b : Mat2) : ¬ eq (comm a b) id := by
  intro heq
  have hid : eq id (scale Z.one id) :=
    ⟨Z.eq_symm (Z.one_mul Z.one), Z.eq_symm (Z.one_mul Z.zero),
     Z.eq_symm (Z.one_mul Z.zero), Z.eq_symm (Z.one_mul Z.one)⟩
  exact wintner_wielandt_obstruction a b (fun h => Nat.noConfusion h.out)
    ⟨Z.eq_trans heq.h00 hid.h00, Z.eq_trans heq.h01 hid.h01,
     Z.eq_trans heq.h10 hid.h10, Z.eq_trans heq.h11 hid.h11⟩

end Mat2

/-- `3 x 3` matrix over `Z`. -/
structure Mat3 where
  a00 : Z
  a01 : Z
  a02 : Z
  a10 : Z
  a11 : Z
  a12 : Z
  a20 : Z
  a21 : Z
  a22 : Z
  deriving DecidableEq, Repr

namespace Mat3

def id : Mat3 :=
  ⟨Z.one, Z.zero, Z.zero,
   Z.zero, Z.one, Z.zero,
   Z.zero, Z.zero, Z.one⟩

def scale (s : Z) (m : Mat3) : Mat3 :=
  ⟨Z.mul s m.a00, Z.mul s m.a01, Z.mul s m.a02,
   Z.mul s m.a10, Z.mul s m.a11, Z.mul s m.a12,
   Z.mul s m.a20, Z.mul s m.a21, Z.mul s m.a22⟩

def trace (m : Mat3) : Z := Z.add (Z.add m.a00 m.a11) m.a22

/-- Diagonal entries of `A B - B A` suffice for `trace([A, B])` and full `Mat3` equality. -/
def mulDiag0 (a b : Mat3) : Z :=
  Z.add (Z.add (Z.mul a.a00 b.a00) (Z.mul a.a01 b.a10)) (Z.mul a.a02 b.a20)
def mulDiag1 (a b : Mat3) : Z :=
  Z.add (Z.add (Z.mul a.a10 b.a01) (Z.mul a.a11 b.a11)) (Z.mul a.a12 b.a21)
def mulDiag2 (a b : Mat3) : Z :=
  Z.add (Z.add (Z.mul a.a20 b.a02) (Z.mul a.a21 b.a12)) (Z.mul a.a22 b.a22)

def mul (a b : Mat3) : Mat3 :=
  ⟨mulDiag0 a b,
   Z.add (Z.add (Z.mul a.a00 b.a01) (Z.mul a.a01 b.a11)) (Z.mul a.a02 b.a21),
   Z.add (Z.add (Z.mul a.a00 b.a02) (Z.mul a.a01 b.a12)) (Z.mul a.a02 b.a22),
   Z.add (Z.add (Z.mul a.a10 b.a00) (Z.mul a.a11 b.a10)) (Z.mul a.a12 b.a20),
   mulDiag1 a b,
   Z.add (Z.add (Z.mul a.a10 b.a02) (Z.mul a.a11 b.a12)) (Z.mul a.a12 b.a22),
   Z.add (Z.add (Z.mul a.a20 b.a00) (Z.mul a.a21 b.a10)) (Z.mul a.a22 b.a20),
   Z.add (Z.add (Z.mul a.a20 b.a01) (Z.mul a.a21 b.a11)) (Z.mul a.a22 b.a21),
   mulDiag2 a b⟩

def sub (a b : Mat3) : Mat3 :=
  ⟨Z.sub a.a00 b.a00, Z.sub a.a01 b.a01, Z.sub a.a02 b.a02,
   Z.sub a.a10 b.a10, Z.sub a.a11 b.a11, Z.sub a.a12 b.a12,
   Z.sub a.a20 b.a20, Z.sub a.a21 b.a21, Z.sub a.a22 b.a22⟩

def comm (a b : Mat3) : Mat3 := sub (mul a b) (mul b a)

structure eq (a b : Mat3) : Prop where
  h00 : Z.eq a.a00 b.a00
  h01 : Z.eq a.a01 b.a01
  h02 : Z.eq a.a02 b.a02
  h10 : Z.eq a.a10 b.a10
  h11 : Z.eq a.a11 b.a11
  h12 : Z.eq a.a12 b.a12
  h20 : Z.eq a.a20 b.a20
  h21 : Z.eq a.a21 b.a21
  h22 : Z.eq a.a22 b.a22

-- [T099]
theorem trace_congr {a b : Mat3} (h : eq a b) : Z.eq (trace a) (trace b) :=
  Z.eq_add (Z.eq_add h.h00 h.h11) h.h22

private theorem grid3_transpose_sum
    (x00 x01 x02 x10 x11 x12 x20 x21 x22 : Z) :
    Z.eq (Z.add (Z.add (Z.add (Z.add x00 x01) x02) (Z.add (Z.add x10 x11) x12))
                (Z.add (Z.add x20 x21) x22))
         (Z.add (Z.add (Z.add (Z.add x00 x10) x20) (Z.add (Z.add x01 x11) x21))
                (Z.add (Z.add x02 x12) x22)) := by
  have r01 : Z.eq (Z.add (Z.add (Z.add x00 x01) x02) (Z.add (Z.add x10 x11) x12))
                  (Z.add (Z.add (Z.add x00 x10) (Z.add x01 x11)) (Z.add x02 x12)) :=
    Z.eq_trans (Z.add4_swap (Z.add x00 x01) x02 (Z.add x10 x11) x12)
      (Z.eq_add (Z.add4_swap x00 x01 x10 x11) (Z.eq_refl _))
  have r012 : Z.eq (Z.add (Z.add (Z.add (Z.add x00 x10) (Z.add x01 x11)) (Z.add x02 x12))
                          (Z.add (Z.add x20 x21) x22))
                   (Z.add (Z.add (Z.add (Z.add x00 x10) x20) (Z.add (Z.add x01 x11) x21))
                          (Z.add (Z.add x02 x12) x22)) :=
    Z.eq_trans (Z.add4_swap (Z.add (Z.add x00 x10) (Z.add x01 x11)) (Z.add x02 x12)
                            (Z.add x20 x21) x22)
      (Z.eq_add (Z.add4_swap (Z.add x00 x10) (Z.add x01 x11) x20 x21) (Z.eq_refl _))
  exact Z.eq_trans (Z.eq_add r01 (Z.eq_refl _)) r012

-- [T100]
theorem trace_mul_comm (a b : Mat3) : Z.eq (trace (mul a b)) (trace (mul b a)) := by
  have htr := grid3_transpose_sum
    (Z.mul a.a00 b.a00) (Z.mul a.a01 b.a10) (Z.mul a.a02 b.a20)
    (Z.mul a.a10 b.a01) (Z.mul a.a11 b.a11) (Z.mul a.a12 b.a21)
    (Z.mul a.a20 b.a02) (Z.mul a.a21 b.a12) (Z.mul a.a22 b.a22)
  have hcomm : Z.eq
    (Z.add (Z.add (Z.add (Z.add (Z.mul a.a00 b.a00) (Z.mul a.a10 b.a01)) (Z.mul a.a20 b.a02))
                  (Z.add (Z.add (Z.mul a.a01 b.a10) (Z.mul a.a11 b.a11)) (Z.mul a.a21 b.a12)))
           (Z.add (Z.add (Z.mul a.a02 b.a20) (Z.mul a.a12 b.a21)) (Z.mul a.a22 b.a22)))
    (trace (mul b a)) :=
    Z.eq_add
      (Z.eq_add
        (Z.eq_add (Z.eq_add (Z.mul_comm _ _) (Z.mul_comm _ _)) (Z.mul_comm _ _))
        (Z.eq_add (Z.eq_add (Z.mul_comm _ _) (Z.mul_comm _ _)) (Z.mul_comm _ _)))
      (Z.eq_add (Z.eq_add (Z.mul_comm _ _) (Z.mul_comm _ _)) (Z.mul_comm _ _))
  exact Z.eq_trans htr hcomm

-- [T101]
theorem trace_comm_zero (a b : Mat3) : Z.eq (trace (comm a b)) Z.zero := by
  have hsub : Z.eq (trace (comm a b)) (Z.sub (trace (mul a b)) (trace (mul b a))) := by
    have p1 : Z.eq (Z.add (Z.sub (mulDiag0 a b) (mulDiag0 b a))
                          (Z.sub (mulDiag1 a b) (mulDiag1 b a)))
                   (Z.sub (Z.add (mulDiag0 a b) (mulDiag1 a b))
                          (Z.add (mulDiag0 b a) (mulDiag1 b a))) :=
      Z.eq_trans (Z.add4_swap _ _ _ _)
        (Z.eq_add (Z.eq_refl _) (Z.eq_symm (Z.neg_add _ _)))
    exact Z.eq_trans (Z.eq_add p1 (Z.eq_refl _))
      (Z.eq_trans (Z.add4_swap _ _ _ _)
        (Z.eq_add (Z.eq_refl _) (Z.eq_symm (Z.neg_add _ _))))
  exact Z.eq_trans hsub (Z.sub_eq_zero_iff.mpr (trace_mul_comm a b))

-- [T102]
theorem trace_scale_id (s : Z) : Z.eq (trace (scale s id)) (Z.mul Z.three s) := by
  have h3 : Z.eq Z.three (Z.add Z.two Z.one) := ⟨rfl⟩
  have h12 : Z.eq (Z.add (Z.mul s Z.one) (Z.mul s Z.one)) (Z.mul Z.two s) :=
    Z.eq_trans (Z.eq_add (Z.mul_one s) (Z.mul_one s)) (Z.add_self_eq_two_mul s)
  exact Z.eq_trans (Z.eq_add h12 (Z.mul_one s))
    (Z.eq_symm (Z.eq_trans (Z.eq_mul_right s h3)
      (Z.eq_trans (Z.add_mul Z.two Z.one s) (Z.eq_add (Z.eq_refl _) (Z.one_mul s)))))

-- [T103] Wintner-Wielandt `d = 3` obstruction: `[A, B] = s I_3` impossible for any `s ≠ 0`.
theorem wintner_wielandt_obstruction (a b : Mat3) {s : Z} (hs : Z.ne s Z.zero) :
    ¬ eq (comm a b) (scale s id) := by
  intro heq
  have htr : Z.eq Z.zero (Z.mul Z.three s) :=
    Z.eq_trans (Z.eq_symm (trace_comm_zero a b))
      (Z.eq_trans (trace_congr heq) (trace_scale_id s))
  match Z.mul_eq_zero (Z.eq_symm htr) with
  | Or.inl h30 => exact Nat.noConfusion h30.out
  | Or.inr hs0 => exact hs hs0

end Mat3

/-- `4 x 4` matrix over `Z` represented cleanly as a `2 x 2` block matrix of `Mat2` blocks! -/
structure Mat4 where
  b00 : Mat2
  b01 : Mat2
  b10 : Mat2
  b11 : Mat2
  deriving DecidableEq, Repr

namespace Mat4

def zero2 : Mat2 := ⟨Z.zero, Z.zero, Z.zero, Z.zero⟩
def id : Mat4 := ⟨Mat2.id, zero2, zero2, Mat2.id⟩
def scale (s : Z) (m : Mat4) : Mat4 :=
  ⟨Mat2.scale s m.b00, Mat2.scale s m.b01, Mat2.scale s m.b10, Mat2.scale s m.b11⟩

def add2 (a b : Mat2) : Mat2 :=
  ⟨Z.add a.a00 b.a00, Z.add a.a01 b.a01, Z.add a.a10 b.a10, Z.add a.a11 b.a11⟩

def mul (a b : Mat4) : Mat4 :=
  ⟨add2 (Mat2.mul a.b00 b.b00) (Mat2.mul a.b01 b.b10),
   add2 (Mat2.mul a.b00 b.b01) (Mat2.mul a.b01 b.b11),
   add2 (Mat2.mul a.b10 b.b00) (Mat2.mul a.b11 b.b10),
   add2 (Mat2.mul a.b10 b.b01) (Mat2.mul a.b11 b.b11)⟩

def sub (a b : Mat4) : Mat4 :=
  ⟨Mat2.sub a.b00 b.b00, Mat2.sub a.b01 b.b01,
   Mat2.sub a.b10 b.b10, Mat2.sub a.b11 b.b11⟩

def comm (a b : Mat4) : Mat4 := sub (mul a b) (mul b a)
def trace (m : Mat4) : Z := Z.add (Mat2.trace m.b00) (Mat2.trace m.b11)

structure eq (a b : Mat4) : Prop where
  h00 : Mat2.eq a.b00 b.b00
  h01 : Mat2.eq a.b01 b.b01
  h10 : Mat2.eq a.b10 b.b10
  h11 : Mat2.eq a.b11 b.b11

-- [T104]
theorem trace_congr {a b : Mat4} (h : eq a b) : Z.eq (trace a) (trace b) :=
  Z.eq_add (Mat2.trace_congr h.h00) (Mat2.trace_congr h.h11)

private theorem trace_add2 (a b : Mat2) :
    Z.eq (Mat2.trace (add2 a b)) (Z.add (Mat2.trace a) (Mat2.trace b)) :=
  Z.add4_swap a.a00 b.a00 a.a11 b.a11

-- [T105]
theorem trace_mul_comm (a b : Mat4) : Z.eq (trace (mul a b)) (trace (mul b a)) := by
  have lhs_exp : Z.eq (trace (mul a b))
      (Z.add (Z.add (Mat2.trace (Mat2.mul a.b00 b.b00)) (Mat2.trace (Mat2.mul a.b01 b.b10)))
             (Z.add (Mat2.trace (Mat2.mul a.b10 b.b01)) (Mat2.trace (Mat2.mul a.b11 b.b11)))) :=
    Z.eq_add (trace_add2 _ _) (trace_add2 _ _)
  have rhs_exp : Z.eq (trace (mul b a))
      (Z.add (Z.add (Mat2.trace (Mat2.mul b.b00 a.b00)) (Mat2.trace (Mat2.mul b.b01 a.b10)))
             (Z.add (Mat2.trace (Mat2.mul b.b10 a.b01)) (Mat2.trace (Mat2.mul b.b11 a.b11)))) :=
    Z.eq_add (trace_add2 _ _) (trace_add2 _ _)
  have mid : Z.eq
      (Z.add (Z.add (Mat2.trace (Mat2.mul a.b00 b.b00)) (Mat2.trace (Mat2.mul a.b01 b.b10)))
             (Z.add (Mat2.trace (Mat2.mul a.b10 b.b01)) (Mat2.trace (Mat2.mul a.b11 b.b11))))
      (Z.add (Z.add (Mat2.trace (Mat2.mul b.b00 a.b00)) (Mat2.trace (Mat2.mul b.b01 a.b10)))
             (Z.add (Mat2.trace (Mat2.mul b.b10 a.b01)) (Mat2.trace (Mat2.mul b.b11 a.b11)))) :=
    Z.eq_trans (Z.add4_swap _ _ _ _)
      (Z.eq_add (Z.eq_add (Mat2.trace_mul_comm a.b00 b.b00) (Mat2.trace_mul_comm a.b10 b.b01))
                (Z.eq_add (Mat2.trace_mul_comm a.b01 b.b10) (Mat2.trace_mul_comm a.b11 b.b11)))
  exact Z.eq_trans lhs_exp (Z.eq_trans mid (Z.eq_symm rhs_exp))

-- [T106]
theorem trace_comm_zero (a b : Mat4) : Z.eq (trace (comm a b)) Z.zero := by
  have hsub : Z.eq (trace (comm a b)) (Z.sub (trace (mul a b)) (trace (mul b a))) :=
    Z.eq_trans (Z.eq_add (Mat2.trace_sub _ _) (Mat2.trace_sub _ _))
      (Z.eq_trans (Z.add4_swap _ _ _ _)
        (Z.eq_add (Z.eq_refl _) (Z.eq_symm (Z.neg_add _ _))))
  exact Z.eq_trans hsub (Z.sub_eq_zero_iff.mpr (trace_mul_comm a b))

-- [T107]
theorem trace_scale_id (s : Z) : Z.eq (trace (scale s id)) (Z.mul Z.four s) := by
  have h22 : Z.eq (Z.add (Z.mul Z.two s) (Z.mul Z.two s)) (Z.mul Z.four s) :=
    Z.eq_trans (Z.add_self_eq_two_mul (Z.mul Z.two s))
      (Z.eq_trans (Z.eq_symm (Z.mul_assoc Z.two Z.two s))
        (Z.eq_mul_right s ⟨rfl⟩))
  exact Z.eq_trans (Z.eq_add (Mat2.trace_scale_id s) (Mat2.trace_scale_id s)) h22

-- [T108] Wintner-Wielandt `d = 4` obstruction: `[A, B] = s I_4` impossible for any `s ≠ 0`.
theorem wintner_wielandt_obstruction (a b : Mat4) {s : Z} (hs : Z.ne s Z.zero) :
    ¬ eq (comm a b) (scale s id) := by
  intro heq
  have htr : Z.eq Z.zero (Z.mul Z.four s) :=
    Z.eq_trans (Z.eq_symm (trace_comm_zero a b))
      (Z.eq_trans (trace_congr heq) (trace_scale_id s))
  match Z.mul_eq_zero (Z.eq_symm htr) with
  | Or.inl h40 => exact Nat.noConfusion h40.out
  | Or.inr hs0 => exact hs hs0

end Mat4

-- [T109] Truncated 3-level Fock bosonic commutator boundary defect:
-- for `a = [[0, 1, 0], [0, 0, sqrt2]]` (squared-entry / integer-weighted raising/lowering pair
-- `A = [[0, 1, 0], [0, 0, 0], [0, 0, 0]] + ...` with `[A, A^T]` on 3-state truncated Fock basis
-- `A_3 = [[0,1,0],[0,0,0],[0,0,0]]` or `B = [[0,1,0],[0,0,2],[0,0,0]]`, `A = [[0,0,0],[1,0,0],[0,1,0]]`):
-- `[B, A] = diag(1, 1, -2)`, showing explicitly how the highest level `- (d - 1) = -2` absorbs the trace!
def truncatedBosonAnnih3 : Mat3 :=
  ⟨Z.zero, Z.one,  Z.zero,
   Z.zero, Z.zero, Z.two,
   Z.zero, Z.zero, Z.zero⟩

def truncatedBosonCreate3 : Mat3 :=
  ⟨Z.zero, Z.zero, Z.zero,
   Z.one,  Z.zero, Z.zero,
   Z.zero, Z.one,  Z.zero⟩

theorem truncated_boson_3level_boundary_defect :
    let c := Mat3.comm truncatedBosonAnnih3 truncatedBosonCreate3
    Z.eq c.a00 Z.one ∧
    Z.eq c.a11 Z.one ∧
    Z.eq c.a22 (Z.neg Z.two) ∧
    Z.eq (Mat3.trace c) Z.zero :=
  ⟨⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩⟩

-- [T110] Truncated 4-level Fock bosonic commutator boundary defect `[B_4, A_4] = diag(1, 1, 1, -3)`.
def truncatedBosonAnnih4 : Mat4 :=
  ⟨⟨Z.zero, Z.one,  Z.zero, Z.zero⟩, ⟨Z.zero, Z.zero, Z.two,   Z.zero⟩,
   ⟨Z.zero, Z.zero, Z.zero, Z.zero⟩, ⟨Z.zero, Z.three, Z.zero, Z.zero⟩⟩

def truncatedBosonCreate4 : Mat4 :=
  ⟨⟨Z.zero, Z.zero, Z.one,  Z.zero⟩, ⟨Z.zero, Z.zero, Z.zero, Z.zero⟩,
   ⟨Z.zero, Z.one,  Z.zero, Z.zero⟩, ⟨Z.zero, Z.zero, Z.one,  Z.zero⟩⟩

theorem truncated_boson_4level_boundary_defect :
    let c := Mat4.comm truncatedBosonAnnih4 truncatedBosonCreate4
    Z.eq c.b00.a00 Z.one ∧
    Z.eq c.b00.a11 Z.one ∧
    Z.eq c.b11.a00 Z.one ∧
    Z.eq c.b11.a11 (Z.neg Z.three) ∧
    Z.eq (Mat4.trace c) Z.zero :=
  ⟨⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩⟩

-- [T111] Rational Belanger depth-ratio conjugate law `(2 * rho + 1)^2 = 1 + 8 * Fr1^2` over `RatQ`
-- whenever `2 * Fr1^2 = rho * (1 + rho)`.
theorem belanger_depth_ratio_rat_identity (rho fr1Sq : Z) (dPred : Nat)
    (hmom : Z.eq (Z.mul Z.two (Z.mul (Z.ofNat (dPred + 1)) fr1Sq))
                 (Z.mul rho (Z.add (Z.ofNat (dPred + 1)) rho))) :
    let d := Z.ofNat (dPred + 1)
    Z.eq (Z.sq (Z.add (Z.mul Z.two rho) d))
         (Z.mul d (Z.add d (Z.mul Z.eight fr1Sq))) := by
  let d := Z.ofNat (dPred + 1)
  -- Re-use belanger_conjugate_depth_cleared or prove directly:
  -- (2 rho + d)^2 = 4 rho^2 + 4 rho d + d^2 = 4 rho (d + rho) + d^2 = 8 d fr1Sq + d^2 = d (d + 8 fr1Sq)
  have s1 := Z.sq_add (Z.mul Z.two rho) d
  have t1 : Z.eq (Z.sq (Z.mul Z.two rho)) (Z.mul Z.four (Z.sq rho)) :=
    Z.eq_trans (Z.sq_mul Z.two rho) (Z.eq_mul_right (Z.sq rho) ⟨rfl⟩)
  have t2 : Z.eq (Z.mul Z.two (Z.mul (Z.mul Z.two rho) d))
                 (Z.mul Z.four (Z.mul rho d)) :=
    Z.eq_trans (Z.eq_mul_left Z.two (Z.mul_assoc Z.two rho d))
      (Z.eq_trans (Z.eq_symm (Z.mul_assoc Z.two Z.two (Z.mul rho d)))
        (Z.eq_mul_right (Z.mul rho d) ⟨rfl⟩))
  have t3 : Z.eq (Z.add (Z.mul Z.four (Z.sq rho)) (Z.mul Z.four (Z.mul rho d)))
                 (Z.mul Z.four (Z.mul rho (Z.add d rho))) :=
    Z.eq_trans (Z.eq_symm (Z.mul_add Z.four (Z.sq rho) (Z.mul rho d)))
      (Z.eq_mul_left Z.four
        (Z.eq_trans (Z.add_comm (Z.sq rho) (Z.mul rho d))
          (Z.eq_symm (Z.mul_add rho d rho))))
  have t4 : Z.eq (Z.mul Z.four (Z.mul rho (Z.add d rho)))
                 (Z.mul d (Z.mul Z.eight fr1Sq)) :=
    Z.eq_trans (Z.eq_mul_left Z.four (Z.eq_symm hmom))
      (Z.eq_trans (Z.eq_symm (Z.mul_assoc Z.four Z.two (Z.mul d fr1Sq)))
        (Z.eq_trans (Z.eq_mul_right (Z.mul d fr1Sq) ⟨rfl⟩)
          (Z.mul_left_comm Z.eight d fr1Sq)))
  have rhs_exp : Z.eq (Z.add (Z.mul d (Z.mul Z.eight fr1Sq)) (Z.sq d))
                      (Z.mul d (Z.add d (Z.mul Z.eight fr1Sq))) :=
    Z.eq_trans (Z.add_comm _ (Z.sq d)) (Z.eq_symm (Z.mul_add d d _))
  exact Z.eq_trans s1
    (Z.eq_trans (Z.eq_add (Z.eq_trans (Z.eq_add t1 t2) (Z.eq_trans t3 t4)) (Z.eq_refl _))
      rhs_exp)

-- [T112] Master Conservation & Obstruction Braiding Theorem uniting all three physical pillars.
theorem physics_conservation_obstruction_master_braid
    (m k beta rScalar : Z) (r p : Vec3) (n : Nat)
    (hbeta : Z.ne beta Z.zero) (hr : Z.lt Z.zero rScalar)
    (hL : Z.lt Z.zero (Vec3.normSq (angMom r p)))
    (hshell : Z.eq (Vec3.normSq r) (Z.sq rScalar))
    (h1 h2 fr1Sq : Z) (hh1 : Z.lt Z.zero h1) (hsub : Z.le fr1Sq Z.one)
    (hmom : Z.eq (Z.mul Z.two (Z.mul (Z.sq h1) fr1Sq)) (Z.mul h2 (Z.add h1 h2)))
    (k1 k2 : Z) (hk1 : Z.lt Z.zero k1) (hk2 : Z.lt Z.zero k2) (hkne : Z.ne k1 k2)
    (m2a m2b : Mat2) (m3a m3b : Mat3) (m4a m4b : Mat4) :
    -- Pillar 1: LRL orthogonality, Pauli n^2, and 1/r^2 precession obstruction preserving L
    Z.eq (Vec3.dot (lrlScaled m k rScalar r p) (angMom r p)) Z.zero ∧
    pauliOrbitalSum n = n * n ∧
    Vec3.eq (angMomDotScaled m k beta rScalar r p) Vec3.zero ∧
    Vec3.ne (lrlDotScaled k beta rScalar r p) Vec3.zero ∧
    -- Pillar 2: Belanger Lax cubic dissipation, subcritical jump impossibility, and Hirota (0, 1)
    (Z.lt Z.zero (belangerEnergyLossCleared h1 h2) ↔ Z.lt h1 h2) ∧
    (¬ Z.lt h1 h2) ∧
    Z.lt Z.zero (Z.sq (Z.sub k1 k2)) ∧
    Z.lt (Z.sq (Z.sub k1 k2)) (Z.sq (Z.add k1 k2)) ∧
    -- Pillar 3: Wintner-Wielandt finite-dimensional CCR obstruction in d = 2, 3, 4
    (¬ Mat2.eq (Mat2.comm m2a m2b) Mat2.id) ∧
    (¬ Mat3.eq (Mat3.comm m3a m3b) (Mat3.scale Z.one Mat3.id)) ∧
    (¬ Mat4.eq (Mat4.comm m4a m4b) (Mat4.scale Z.one Mat4.id)) := by
  have hobs := inverse_sq_perturbation_obstruction m k beta rScalar r p hbeta hr hL hshell
  have h1ne : Z.ne Z.one Z.zero := fun h => Nat.noConfusion h.out
  exact ⟨lrl_orthog_angMom m k rScalar r p,
         pauli_shell_degeneracy n,
         hobs.1,
         hobs.2.2,
         belanger_dissipation_pos_iff h1 h2,
         belanger_subcritical_jump_impossibility hh1 hsub hmom,
         hirota_num_pos hkne,
         hirota_num_lt_denom hk1 hk2,
         Mat2.ccr_unit_obstruction m2a m2b,
         Mat3.wintner_wielandt_obstruction m3a m3b h1ne,
         Mat4.wintner_wielandt_obstruction m4a m4b h1ne⟩

end PhysicsConservationBraid
