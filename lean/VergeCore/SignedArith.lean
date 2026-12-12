/-
  VergeCore.SignedArith — Constructive Signed-Integer Arithmetic (Literal [] Axioms)

  Zero Mathlib, zero sorry/admit/axiom/unsafe/native_decide/grind/omega/simp/dsimp.
  Replaces Init's propext-dependent Nat lemmas with constructive direct proofs so
  every downstream ring and order theorem compiles to literally [] axioms.
-/

namespace VergeCore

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

private theorem nat_exists_eq_add_of_le {a b : Nat} (h : a ≤ b) : ∃ d, b = a + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, congrArg Nat.succ hd⟩

private theorem nat_le_of_add_le_add_right {a b k : Nat} (h : a + k ≤ b + k) : a ≤ b := by
  obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le h
  have hre : (a + k) + d = (a + d) + k := by
    rw [Nat.add_assoc a k d, Nat.add_comm k d, ← Nat.add_assoc a d k]
  rw [hre] at hd
  have hba : b = a + d := nat_add_right_cancel hd
  rw [hba]
  exact Nat.le_add_right a d

/-- Signed integer encoded constructively as a pair `(p, n)` denoting `p - n`. -/
structure Z where
  p : Nat
  n : Nat
  deriving DecidableEq, Repr

namespace Z

def ofNat (k : Nat) : Z := ⟨k, 0⟩
def negOfNat (k : Nat) : Z := ⟨0, k⟩
def zero : Z := ⟨0, 0⟩
def add (a b : Z) : Z := ⟨a.p + b.p, a.n + b.n⟩
def neg (a : Z) : Z := ⟨a.n, a.p⟩
def sub (a b : Z) : Z := add a (neg b)
def mul (a b : Z) : Z := ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩
def sq (a : Z) : Z := mul a a

/-- Constructive equality `a = b` in `Z`: `a.p + b.n = b.p + a.n`. -/
def eq (a b : Z) : Prop := a.p + b.n = b.p + a.n

/-- Constructive order `a <= b` in `Z`: `a.p + b.n <= b.p + a.n`. -/
def le (a b : Z) : Prop := a.p + b.n ≤ b.p + a.n

/-- Constructive strict order `a < b` in `Z`: `a.p + b.n < b.p + a.n`. -/
def lt (a b : Z) : Prop := a.p + b.n < b.p + a.n

private theorem nat_add4_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]

private theorem nat_add_congr {a b c d : Nat} (h1 : a = b) (h2 : c = d) : a + c = b + d := by
  rw [h1, h2]

theorem eq_refl (a : Z) : eq a a := rfl

theorem eq_symm {a b : Z} (h : eq a b) : eq b a := h.symm

theorem eq_trans {a b c : Z} (h1 : eq a b) (h2 : eq b c) : eq a c := by
  unfold eq at *
  have hsum : (a.p + b.n) + (b.p + c.n) = (b.p + a.n) + (c.p + b.n) :=
    nat_add_congr h1 h2
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_add_right_cancel hsum

theorem eq_add {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (add a c) (add b d) := by
  unfold eq add at *
  rw [nat_add4_swap a.p c.p b.n d.n, nat_add4_swap b.p d.p a.n c.n, h1, h2]

theorem eq_neg {a b : Z} (h : eq a b) : eq (neg a) (neg b) := by
  unfold eq neg at *
  rw [Nat.add_comm a.n b.p, Nat.add_comm b.n a.p]
  exact h.symm

theorem eq_sub {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (sub a c) (sub b d) :=
  eq_add h1 (eq_neg h2)

theorem le_refl (a : Z) : le a a := Nat.le_refl _

theorem le_trans {a b c : Z} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have hsum : (a.p + b.n) + (b.p + c.n) ≤ (b.p + a.n) + (c.p + b.n) :=
    Nat.add_le_add h1 h2
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_le_of_add_le_add_right hsum

theorem le_of_eq_left {a b c : Z} (heq : eq a b) (hle : le b c) : le a c :=
  le_trans (Nat.le_of_eq heq) hle

theorem le_of_eq_right {a b c : Z} (hle : le a b) (heq : eq b c) : le a c :=
  le_trans hle (Nat.le_of_eq heq)

theorem lt_of_eq_left {a b c : Z} (heq : eq a b) (hlt : lt b c) : lt a c := by
  unfold eq lt at *
  have hsum : (a.p + b.n) + (b.p + c.n) < (b.p + a.n) + (c.p + b.n) := by
    rw [heq]
    exact Nat.add_lt_add_left hlt (b.p + a.n)
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact Nat.lt_of_add_lt_add_right hsum

theorem not_le_of_lt {a b : Z} (hlt : lt a b) (hle : le b a) : False := by
  unfold lt le at *
  exact Nat.not_lt.mpr hle hlt

theorem le_or_lt (a b : Z) : le b a ∨ lt a b := by
  unfold le lt
  cases Nat.lt_or_ge (a.p + b.n) (b.p + a.n) with
  | inl hlt => exact Or.inr hlt
  | inr hge => exact Or.inl hge

theorem le_add_nonneg {a b : Z} (ha : le zero a) (hb : le zero b) : le zero (add a b) := by
  unfold le zero add at *
  rw [Nat.zero_add, Nat.add_zero] at ha hb ⊢
  exact Nat.add_le_add ha hb

theorem le_mul_nonneg {a b : Z} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  change 0 + a.n ≤ a.p + 0 at ha
  change 0 + b.n ≤ b.p + 0 at hb
  change 0 + (a.p * b.n + a.n * b.p) ≤ (a.p * b.p + a.n * b.n) + 0
  rw [Nat.zero_add, Nat.add_zero] at ha hb ⊢
  obtain ⟨da, hda⟩ := nat_exists_eq_add_of_le ha
  obtain ⟨db, hdb⟩ := nat_exists_eq_add_of_le hb
  rw [hda, hdb, nat_add_mul, Nat.mul_add, Nat.mul_add, nat_add_mul, nat_add_mul]
  have h1 :
      ((a.n * b.n + da * b.n) + (a.n * b.n + a.n * db)) + da * db
      = ((a.n * b.n + da * b.n) + (a.n * db + da * db)) + a.n * b.n := by
    have s1 : (a.n * b.n + da * b.n) + (a.n * b.n + a.n * db)
            = ((a.n * b.n + da * b.n) + a.n * db) + a.n * b.n := by
      rw [Nat.add_comm (a.n * b.n) (a.n * db),
          ← Nat.add_assoc (a.n * b.n + da * b.n) (a.n * db) (a.n * b.n)]
    rw [s1, Nat.add_assoc ((a.n * b.n + da * b.n) + a.n * db) (a.n * b.n) (da * db),
        Nat.add_comm (a.n * b.n) (da * db),
        ← Nat.add_assoc ((a.n * b.n + da * b.n) + a.n * db) (da * db) (a.n * b.n),
        Nat.add_assoc (a.n * b.n + da * b.n) (a.n * db) (da * db)]
  rw [← h1]
  exact Nat.le_add_right _ (da * db)

private theorem nat_two_ab_le_sq_sum (a b : Nat) : a * b + b * a ≤ a * a + b * b := by
  cases Nat.le_total a b with
  | inl hab =>
    obtain ⟨d, rfl⟩ := nat_exists_eq_add_of_le hab
    rw [Nat.mul_add, nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add]
    have h1 :
        ((a * a + a * d) + (a * a + d * a)) + d * d
        = a * a + ((a * a + a * d) + (d * a + d * d)) := by
      have s1 : (a * a + a * d) + (a * a + d * a) = a * a + ((a * a + a * d) + d * a) := by
        rw [← Nat.add_assoc (a * a + a * d) (a * a) (d * a),
            Nat.add_comm (a * a + a * d) (a * a),
            Nat.add_assoc (a * a) (a * a + a * d) (d * a)]
      rw [s1, Nat.add_assoc (a * a), Nat.add_assoc (a * a + a * d) (d * a) (d * d)]
    rw [← h1]
    exact Nat.le_add_right _ (d * d)
  | inr hba =>
    obtain ⟨d, rfl⟩ := nat_exists_eq_add_of_le hba
    rw [nat_add_mul, Nat.mul_add, Nat.mul_add, nat_add_mul, nat_add_mul]
    have h1 :
        ((b * b + d * b) + (b * b + b * d)) + d * d
        = ((b * b + d * b) + (b * d + d * d)) + b * b := by
      have s1 : (b * b + d * b) + (b * b + b * d)
              = ((b * b + d * b) + b * d) + b * b := by
        rw [Nat.add_comm (b * b) (b * d),
            ← Nat.add_assoc (b * b + d * b) (b * d) (b * b)]
      rw [s1, Nat.add_assoc ((b * b + d * b) + b * d) (b * b) (d * d),
          Nat.add_comm (b * b) (d * d),
          ← Nat.add_assoc ((b * b + d * b) + b * d) (d * d) (b * b),
          Nat.add_assoc (b * b + d * b) (b * d) (d * d)]
    rw [← h1]
    exact Nat.le_add_right _ (d * d)

theorem sq_nonneg (a : Z) : le zero (sq a) := by
  change 0 + (a.p * a.n + a.n * a.p) ≤ (a.p * a.p + a.n * a.n) + 0
  rw [Nat.zero_add, Nat.add_zero]
  exact nat_two_ab_le_sq_sum a.p a.n

theorem sub_nonneg_of_le {a b : Z} (h : le a b) : le zero (sub b a) := by
  change a.p + b.n ≤ b.p + a.n at h
  change 0 + (b.n + a.p) ≤ (b.p + a.n) + 0
  rw [Nat.zero_add, Nat.add_zero, Nat.add_comm b.n a.p]
  exact h

theorem sub_lt_zero_of_lt {a b : Z} (h : lt a b) : lt (sub a b) zero := by
  change a.p + b.n < b.p + a.n at h
  change (a.p + b.n) + 0 < 0 + (a.n + b.p)
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm a.n b.p]
  exact h

theorem mul_pos_nat_lt_zero {k : Nat} {a : Z} (hk : 1 ≤ k) (ha : lt a zero) :
    lt (mul (ofNat k) a) zero := by
  change a.p + 0 < 0 + a.n at ha
  change (k * a.p + 0 * a.n) + 0 < 0 + (k * a.n + 0 * a.p)
  rw [Nat.add_zero, Nat.zero_add] at ha
  rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.zero_add]
  obtain ⟨d, rfl⟩ := nat_exists_eq_add_of_le hk
  rw [Nat.add_comm 1 d, nat_add_mul, nat_add_mul, Nat.one_mul, Nat.one_mul]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left d (Nat.le_of_lt ha)) ha

theorem add_comm (a b : Z) : eq (add a b) (add b a) := by
  unfold eq add
  rw [Nat.add_comm a.p b.p, Nat.add_comm a.n b.n]

theorem add_assoc (a b c : Z) : eq (add (add a b) c) (add a (add b c)) := by
  unfold eq add
  rw [Nat.add_assoc a.p b.p c.p, Nat.add_assoc a.n b.n c.n]

theorem add_zero (a : Z) : eq (add a zero) a := by
  unfold eq add zero
  rw [Nat.add_zero, Nat.add_zero]

theorem zero_add (a : Z) : eq (add zero a) a :=
  eq_trans (add_comm zero a) (add_zero a)

theorem add_neg_cancel (a : Z) : eq (add a (neg a)) zero := by
  unfold eq add neg zero
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

theorem mul_comm (a b : Z) : eq (mul a b) (mul b a) := by
  unfold eq mul
  rw [Nat.mul_comm a.p b.p, Nat.mul_comm a.n b.n,
      Nat.mul_comm a.p b.n, Nat.mul_comm a.n b.p,
      Nat.add_comm (b.n * a.p) (b.p * a.n)]

theorem mul_zero (a : Z) : eq (mul a zero) zero := by
  unfold eq mul zero
  rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero]

theorem zero_mul (a : Z) : eq (mul zero a) zero :=
  eq_trans (mul_comm zero a) (mul_zero a)

theorem mul_one (a : Z) : eq (mul a (ofNat 1)) a := by
  unfold eq mul ofNat
  rw [Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]

theorem one_mul (a : Z) : eq (mul (ofNat 1) a) a :=
  eq_trans (mul_comm (ofNat 1) a) (mul_one a)

theorem mul_add (a b c : Z) : eq (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold eq mul add
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_add4_swap (a.p * b.p) (a.p * c.p) (a.n * b.n) (a.n * c.n)]
  rw [nat_add4_swap (a.p * b.n) (a.p * c.n) (a.n * b.p) (a.n * c.p)]

theorem add_mul (a b c : Z) : eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  eq_trans (mul_comm (add a b) c)
    (eq_trans (mul_add c a b) (eq_add (mul_comm c a) (mul_comm c b)))

theorem eq_mul_right {a b : Z} (c : Z) (h : eq a b) : eq (mul a c) (mul b c) := by
  change a.p + b.n = b.p + a.n at h
  change (a.p * c.p + a.n * c.n) + (b.p * c.n + b.n * c.p)
       = (b.p * c.p + b.n * c.n) + (a.p * c.n + a.n * c.p)
  have h1 : (a.p + b.n) * c.p = (b.p + a.n) * c.p := congrArg (fun t => t * c.p) h
  have h2 : (b.p + a.n) * c.n = (a.p + b.n) * c.n := congrArg (fun t => t * c.n) h.symm
  rw [nat_add_mul, nat_add_mul] at h1 h2
  have hsum := nat_add_congr h1 h2
  rw [nat_add4_swap (a.p * c.p) (b.n * c.p) (b.p * c.n) (a.n * c.n)] at hsum
  rw [nat_add4_swap (b.p * c.p) (a.n * c.p) (a.p * c.n) (b.n * c.n)] at hsum
  rw [Nat.add_comm (a.p * c.p) (b.p * c.n)] at hsum
  have hl :
      (a.p * c.p + a.n * c.n) + (b.p * c.n + b.n * c.p)
      = (b.p * c.n + a.p * c.p) + (b.n * c.p + a.n * c.n) := by
    rw [nat_add4_swap (a.p * c.p) (a.n * c.n) (b.p * c.n) (b.n * c.p),
        Nat.add_comm (a.p * c.p) (b.p * c.n), Nat.add_comm (a.n * c.n) (b.n * c.p)]
  have hr :
      (b.p * c.p + b.n * c.n) + (a.p * c.n + a.n * c.p)
      = (b.p * c.p + a.p * c.n) + (a.n * c.p + b.n * c.n) := by
    rw [nat_add4_swap (b.p * c.p) (b.n * c.n) (a.p * c.n) (a.n * c.p),
        Nat.add_comm (b.n * c.n) (a.n * c.p)]
  rw [hl, hr]
  exact hsum

theorem eq_mul_left (c : Z) {a b : Z} (h : eq a b) : eq (mul c a) (mul c b) :=
  eq_trans (mul_comm c a) (eq_trans (eq_mul_right c h) (mul_comm b c))

theorem eq_mul {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (mul a c) (mul b d) :=
  eq_trans (eq_mul_right c h1) (eq_mul_left b h2)

theorem eq_sq {a b : Z} (h : eq a b) : eq (sq a) (sq b) :=
  eq_mul h h

theorem mul_assoc (a b c : Z) : eq (mul (mul a b) c) (mul a (mul b c)) := by
  change ((a.p * b.p + a.n * b.n) * c.p + (a.p * b.n + a.n * b.p) * c.n)
         + (a.p * (b.p * c.n + b.n * c.p) + a.n * (b.p * c.p + b.n * c.n))
       = (a.p * (b.p * c.p + b.n * c.n) + a.n * (b.p * c.n + b.n * c.p))
         + ((a.p * b.p + a.n * b.n) * c.n + (a.p * b.n + a.n * b.p) * c.p)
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
  rw [hp, hn]

theorem add4_swap (a b c d : Z) : eq (add (add a b) (add c d)) (add (add a c) (add b d)) := by
  unfold eq add
  rw [nat_add4_swap a.p b.p c.p d.p, nat_add4_swap a.n b.n c.n d.n]

theorem mul_neg_right (a b : Z) : eq (mul a (neg b)) (neg (mul a b)) := by
  unfold eq mul neg
  rw [Nat.add_comm (a.p * b.n) (a.n * b.p), Nat.add_comm (a.p * b.p) (a.n * b.n)]

theorem mul_neg_left (a b : Z) : eq (mul (neg a) b) (neg (mul a b)) :=
  eq_trans (mul_comm (neg a) b) (eq_trans (mul_neg_right b a) (eq_neg (mul_comm b a)))

theorem add_self_eq_two_mul (a : Z) : eq (add a a) (mul (ofNat 2) a) := by
  have h2 : eq (ofNat 2) (add (ofNat 1) (ofNat 1)) := rfl
  exact eq_symm (eq_trans (eq_mul_right a h2)
    (eq_trans (add_mul (ofNat 1) (ofNat 1) a) (eq_add (one_mul a) (one_mul a))))

theorem mul_four_swap (a b c d : Z) : eq (mul (mul a b) (mul c d)) (mul (mul a c) (mul b d)) := by
  have s1 := mul_assoc a b (mul c d)
  have s2 := eq_mul_left a (eq_symm (mul_assoc b c d))
  have s3 := eq_mul_left a (eq_mul_right d (mul_comm b c))
  have s4 := eq_mul_left a (mul_assoc c b d)
  have s5 := eq_symm (mul_assoc a c (mul b d))
  exact eq_trans s1 (eq_trans s2 (eq_trans s3 (eq_trans s4 s5)))

theorem mul_left_comm (a b c : Z) : eq (mul a (mul b c)) (mul b (mul a c)) :=
  eq_trans (eq_symm (mul_assoc a b c))
    (eq_trans (eq_mul_right c (mul_comm a b)) (mul_assoc b a c))

theorem lt_of_eq_right {a b c : Z} (hlt : lt a b) (heq : eq b c) : lt a c := by
  unfold eq lt at *
  have hsum : (a.p + b.n) + (b.p + c.n) < (b.p + a.n) + (c.p + b.n) := by
    rw [heq]
    exact Nat.add_lt_add_right hlt (c.p + b.n)
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact Nat.lt_of_add_lt_add_right hsum

theorem lt_of_lt_of_le {a b c : Z} (h1 : lt a b) (h2 : le b c) : lt a c := by
  unfold lt le at *
  have hsum : (a.p + b.n) + (b.p + c.n) < (b.p + a.n) + (c.p + b.n) :=
    Nat.add_lt_add_of_lt_of_le h1 h2
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact Nat.lt_of_add_lt_add_right hsum

theorem le_of_lt {a b : Z} (h : lt a b) : le a b :=
  Nat.le_of_lt h

private theorem le_of_sub_nonneg {a b : Z} (h : le zero (sub b a)) : le a b := by
  change 0 + (b.n + a.p) ≤ (b.p + a.n) + 0 at h
  rw [Nat.zero_add, Nat.add_zero, Nat.add_comm b.n a.p] at h
  exact h

private theorem sub_pos_of_lt {a b : Z} (h : lt a b) : lt zero (sub b a) := by
  change a.p + b.n < b.p + a.n at h
  change 0 + (b.n + a.p) < (b.p + a.n) + 0
  rw [Nat.zero_add, Nat.add_zero, Nat.add_comm b.n a.p]
  exact h

private theorem lt_of_sub_pos {a b : Z} (h : lt zero (sub b a)) : lt a b := by
  change 0 + (b.n + a.p) < (b.p + a.n) + 0 at h
  rw [Nat.zero_add, Nat.add_zero, Nat.add_comm b.n a.p] at h
  exact h

theorem sub_mul (a b c : Z) : eq (mul (sub a b) c) (sub (mul a c) (mul b c)) :=
  eq_trans (add_mul a (neg b) c) (eq_add (eq_refl (mul a c)) (mul_neg_left b c))

theorem mul_pos {a b : Z} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) := by
  change 0 + a.n < a.p + 0 at ha
  change 0 + b.n < b.p + 0 at hb
  change 0 + (a.p * b.n + a.n * b.p) < (a.p * b.p + a.n * b.n) + 0
  rw [Nat.zero_add, Nat.add_zero] at ha hb ⊢
  obtain ⟨da, hda⟩ := nat_exists_eq_add_of_le ha
  obtain ⟨db, hdb⟩ := nat_exists_eq_add_of_le hb
  have hpa : (a.n + 1) + da = a.n + (da + 1) := by
    rw [Nat.add_assoc a.n 1 da, Nat.add_comm 1 da]
  have hpb : (b.n + 1) + db = b.n + (db + 1) := by
    rw [Nat.add_assoc b.n 1 db, Nat.add_comm 1 db]
  rw [hpa] at hda
  rw [hpb] at hdb
  have hpapb : 0 < (da + 1) * (db + 1) := by
    rw [Nat.mul_succ, Nat.add_succ]
    exact Nat.zero_lt_succ _
  generalize da + 1 = pa at hda hpapb
  generalize db + 1 = pb at hdb hpapb
  rw [hda, hdb, nat_add_mul (a.n) pa (b.n + pb), Nat.mul_add a.n b.n pb, Nat.mul_add pa b.n pb,
      nat_add_mul a.n pa b.n]
  have h1 :
      ((a.n * b.n + a.n * pb) + (pa * b.n + pa * pb)) + a.n * b.n
      = ((a.n * b.n + pa * b.n) + (a.n * b.n + a.n * pb)) + pa * pb := by
    have s1 :
        (a.n * b.n + a.n * pb) + (pa * b.n + pa * pb)
        = ((a.n * b.n + a.n * pb) + pa * b.n) + pa * pb :=
      (Nat.add_assoc (a.n * b.n + a.n * pb) (pa * b.n) (pa * pb)).symm
    have s2 :
        (a.n * b.n + a.n * pb) + pa * b.n
        = (a.n * b.n + pa * b.n) + a.n * pb := by
      rw [Nat.add_assoc (a.n * b.n) (a.n * pb) (pa * b.n),
          Nat.add_comm (a.n * pb) (pa * b.n),
          ← Nat.add_assoc (a.n * b.n) (pa * b.n) (a.n * pb)]
    rw [s1, s2, Nat.add_assoc ((a.n * b.n + pa * b.n) + a.n * pb) (pa * pb) (a.n * b.n),
        Nat.add_comm (pa * pb) (a.n * b.n),
        ← Nat.add_assoc ((a.n * b.n + pa * b.n) + a.n * pb) (a.n * b.n) (pa * pb),
        Nat.add_assoc (a.n * b.n + pa * b.n) (a.n * pb) (a.n * b.n),
        Nat.add_comm (a.n * pb) (a.n * b.n)]
  rw [h1]
  have hlt := Nat.add_lt_add_left hpapb ((a.n * b.n + pa * b.n) + (a.n * b.n + a.n * pb))
  rw [Nat.add_zero] at hlt
  exact hlt

theorem lt_mul_pos_right {a b c : Z} (hc : lt zero c) (hab : lt a b) : lt (mul a c) (mul b c) :=
  lt_of_sub_pos (lt_of_eq_right (mul_pos (sub_pos_of_lt hab) hc) (sub_mul b a c))

theorem le_mul_nonneg_right {a b c : Z} (hc : le zero c) (hab : le a b) : le (mul a c) (mul b c) :=
  le_of_sub_nonneg (le_of_eq_right (le_mul_nonneg (sub_nonneg_of_le hab) hc) (sub_mul b a c))

theorem lt_of_mul_pos_right {a b c : Z} (hc : lt zero c) (hmul : lt (mul a c) (mul b c)) :
    lt a b := by
  cases le_or_lt a b with
  | inr hlt => exact hlt
  | inl hle =>
    exact False.elim (not_le_of_lt hmul (le_mul_nonneg_right (le_of_lt hc) hle))

end Z

end VergeCore
