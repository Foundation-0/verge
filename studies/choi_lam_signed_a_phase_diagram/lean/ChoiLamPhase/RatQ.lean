import ChoiLamPhase.OrdField
/-
The rationals as reduced fractions: equality is literal equality, with no quotient.
-/
set_option genInjectivity false

namespace ChoiLam

/-- Rational numbers as reduced fractions. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den
  red : gcdN num.natAbs den = 1

namespace RatQ

/-- `a` equals the fraction `n / d`. -/
def Rep (a : RatQ) (n : Int) (d : Nat) : Prop := a.num * (d : Int) = n * (a.den : Int) ∧ 0 < d

theorem ext' : ∀ {a b : RatQ}, a.num = b.num → a.den = b.den → a = b
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl => rfl

/-- Bezout relation carried by a reduced fraction. -/
theorem bez (a : RatQ) : ∃ x y : Int, (a.den : Int) * x + a.num * y = 1 := by
  obtain ⟨x, y, h⟩ := gcd_bezout a.num.natAbs a.den
  rw [a.red] at h
  have h : (1 : Int) = (a.num.natAbs : Int) * x + (a.den : Int) * y := h
  cases Int.natAbs_eq a.num with
  | inl e =>
    refine ⟨y, x, ?_⟩
    generalize (a.num.natAbs : Int) = m at h e
    rw [e, h]; generalize (a.den : Int) = d; exact ring_eq [m, d, x, y]
  | inr e =>
    refine ⟨y, -x, ?_⟩
    generalize (a.num.natAbs : Int) = m at h e
    rw [e, h]; generalize (a.den : Int) = d; exact ring_eq [m, d, x, y]

theorem den_le {a b : RatQ} (h : a.num * (b.den : Int) = b.num * (a.den : Int)) :
    a.den ≤ b.den := by
  obtain ⟨x, y, hxy⟩ := a.bez
  have hd : a.num * (b.den : Int) = (a.den : Int) * b.num := h.trans (CSemi.mul_comm _ _)
  have h2 := int_euclid hxy b.num hd
  generalize (b.den : Int) * x + b.num * y = z at h2
  have hb := b.den_pos
  generalize b.den = n at h2 hb
  have ha := a.den_pos
  generalize a.den = m at h2 ha
  cases z with
  | ofNat k =>
    have h3 : n = m * k := Int.ofNat.inj h2
    cases k with
    | zero => rw [h3] at hb; exact absurd hb (Nat.lt_irrefl 0)
    | succ k => rw [h3]; exact Nat.le_mul_of_pos_right m (Nat.succ_pos k)
  | negSucc k =>
    cases m with
    | zero => exact absurd ha (Nat.lt_irrefl 0)
    | succ m =>
      have h2 : Int.ofNat n = Int.negOfNat ((m + 1) * (k + 1)) := h2
      exact nomatch h2

theorem eq_of_cross {a b : RatQ} (h : a.num * (b.den : Int) = b.num * (a.den : Int)) : a = b := by
  have hd : a.den = b.den := Nat.le_antisymm (den_le h) (den_le h.symm)
  refine ext' ?_ hd
  rw [hd] at h
  exact int_cancel (ofNat_ne b.den_pos) h

theorem Rep.uniq {a b : RatQ} {n : Int} {d : Nat} (ha : Rep a n d) (hb : Rep b n d) : a = b := by
  apply eq_of_cross
  obtain ⟨h1, hd⟩ := ha
  obtain ⟨h2, _⟩ := hb
  apply int_cancel (ofNat_ne hd)
  generalize (a.den : Int) = A at *
  generalize (b.den : Int) = B at *
  generalize (d : Int) = D at *
  exact lc2 [a.num, b.num, A, B, D, n] B h1 (-A) h2

theorem Rep.congr {a : RatQ} {n n' : Int} {d d' : Nat} (h : Rep a n d) (hd' : 0 < d')
    (e : n * (d' : Int) = n' * (d : Int)) : Rep a n' d' := by
  obtain ⟨h1, hd⟩ := h
  refine ⟨int_cancel (ofNat_ne hd) ?_, hd'⟩
  generalize (a.den : Int) = A at *
  generalize (d' : Int) = B at *
  generalize (d : Int) = D at *
  exact lc2 [a.num, A, B, D, n, n'] B h1 A e

theorem Rep.self (a : RatQ) : Rep a a.num a.den := ⟨rfl, a.den_pos⟩

theorem mul_div_self (g c : Nat) (hg : 0 < g) : g * c / g = c := by
  have h := div_mod (g * c) g hg
  have hr := Nat.mod_lt (g * c) hg
  generalize g * c / g = q at h
  generalize g * c % g = r at h hr
  cases Nat.lt_trichotomy q c with
  | inl hl =>
    have h1 : g * (q + 1) ≤ g * c := Nat.mul_le_mul_left g hl
    rw [← h, Nat.mul_succ] at h1
    exact absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr (g * q)) h1) (Nat.lt_irrefl _)
  | inr hl => cases hl with
    | inl hl => exact hl
    | inr hl =>
      have h1 : g * (c + 1) ≤ g * q := Nat.mul_le_mul_left g hl
      rw [Nat.mul_succ] at h1
      have h2 : g * c + g ≤ g * c := Nat.le_trans h1 (by
        have h3 := Nat.le_add_right (g * q) r
        rw [h] at h3; exact h3)
      exact absurd (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg) h2) (Nat.lt_irrefl _)

/-- Numerator after dividing by `g`. -/
def divI (g : Nat) : Int → Int
  | .ofNat k => .ofNat (k / g)
  | .negSucc k => Int.negOfNat ((k + 1) / g)

theorem natAbs_divI (g : Nat) : ∀ n : Int, (divI g n).natAbs = n.natAbs / g
  | .ofNat _ => rfl
  | .negSucc _ => Int.natAbs_negOfNat _

theorem divI_mul (g : Nat) (hg : 0 < g) : ∀ (n : Int) (c : Nat), n.natAbs = g * c →
    n = (divI g n) * (g : Int)
  | .ofNat k, c, h => by
    have h : k = g * c := h
    show Int.ofNat k = Int.ofNat (k / g * g)
    rw [h, mul_div_self g c hg, Nat.mul_comm]
  | .negSucc k, c, h => by
    have h : k + 1 = g * c := h
    show Int.negOfNat (k + 1) = Int.negOfNat ((k + 1) / g) * (g : Int)
    rw [h, mul_div_self g c hg]
    cases c with
    | zero => rw [Nat.mul_zero] at h; exact nomatch h
    | succ c => exact congrArg Int.negOfNat (Nat.mul_comm _ _)

theorem gcd_pos (a b : Nat) (hb : 0 < b) : 0 < gcdN a b := by
  obtain ⟨c, hc⟩ := gcd_dvd_right a b
  cases Nat.eq_zero_or_pos (gcdN a b) with
  | inl h => rw [h, Nat.mul_comm] at hc; rw [hc] at hb; exact absurd hb (Nat.lt_irrefl _)
  | inr h => exact h

theorem reduced (a b : Nat) (hb : 0 < b) : gcdN (a / gcdN a b) (b / gcdN a b) = 1 := by
  have hg := gcd_pos a b hb
  obtain ⟨c, hc⟩ := gcd_dvd_left a b
  obtain ⟨d, hd⟩ := gcd_dvd_right a b
  obtain ⟨x, y, hxy⟩ := gcd_bezout a b
  generalize gcdN a b = g at *
  have h1 : a / g = c := by rw [hc]; exact mul_div_self g c hg
  have h2 : b / g = d := by rw [hd]; exact mul_div_self g d hg
  rw [h1, h2]
  have h3 : (1 : Int) = (c : Int) * x + (d : Int) * y := by
    apply int_cancel (ofNat_ne hg)
    have hc' : (a : Int) = (g : Int) * (c : Int) := congrArg Int.ofNat hc
    have hd' : (b : Int) = (g : Int) * (d : Int) := congrArg Int.ofNat hd
    rw [hc', hd'] at hxy
    generalize (g : Int) = G at *
    generalize (c : Int) = C at *
    generalize (d : Int) = D at *
    exact lc1 [G, C, D, x, y] 1 hxy
  obtain ⟨u, hu⟩ := gcd_dvd_left c d
  obtain ⟨v, hv⟩ := gcd_dvd_right c d
  generalize gcdN c d = t at *
  have hu' : (c : Int) = (t : Int) * (u : Int) := congrArg Int.ofNat hu
  have hv' : (d : Int) = (t : Int) * (v : Int) := congrArg Int.ofNat hv
  rw [hu', hv'] at h3
  have h4 : (1 : Int) = (t : Int) * ((u : Int) * x + (v : Int) * y) := by
    generalize (t : Int) = T at *
    generalize (u : Int) = U at *
    generalize (v : Int) = V at *
    exact h3.trans (ring_eq [T, U, V, x, y])
  generalize (u : Int) * x + (v : Int) * y = z at h4
  cases z with
  | ofNat k =>
    have h5 : 1 = t * k := Int.ofNat.inj h4
    cases t with
    | zero => rw [Nat.mul_comm] at h5; exact nomatch h5
    | succ t => cases k with
      | zero => exact nomatch h5
      | succ k =>
        have h6 : t + 1 ≤ 1 := by
          have h7 := Nat.le_mul_of_pos_right (t + 1) (Nat.succ_pos k)
          rw [← h5] at h7; exact h7
        exact Nat.le_antisymm h6 (Nat.succ_pos t)
  | negSucc k => cases t with
    | zero =>
      have h4 : (1 : Int) = Int.negOfNat (0 * (k + 1)) := h4
      rw [Nat.mul_comm] at h4; exact nomatch h4
    | succ t =>
      have h4 : (1 : Int) = Int.negOfNat ((t + 1) * (k + 1)) := h4
      exact nomatch h4

/-- Normalised fraction `n / d`. -/
def mk' (n : Int) (d : Nat) (hd : 0 < d) : RatQ where
  num := divI (gcdN n.natAbs d) n
  den := d / gcdN n.natAbs d
  den_pos := by
    obtain ⟨c, hc⟩ := gcd_dvd_right n.natAbs d
    have hg := gcd_pos n.natAbs d hd
    generalize gcdN n.natAbs d = g at *
    rw [hc, mul_div_self g c hg]
    cases c with
    | zero => rw [hc] at hd; exact absurd hd (Nat.lt_irrefl _)
    | succ c => exact Nat.succ_pos c
  red := by rw [natAbs_divI]; exact reduced _ _ hd

theorem Rep.mk (n : Int) (d : Nat) (hd : 0 < d) : Rep (mk' n d hd) n d := by
  refine ⟨?_, hd⟩
  show divI (gcdN n.natAbs d) n * (d : Int) = n * ((d / gcdN n.natAbs d : Nat) : Int)
  obtain ⟨c, hc⟩ := gcd_dvd_left n.natAbs d
  obtain ⟨e, he⟩ := gcd_dvd_right n.natAbs d
  have hg := gcd_pos n.natAbs d hd
  generalize gcdN n.natAbs d = g at *
  have h1 := divI_mul g hg n c hc
  have h2 : d / g = e := by rw [he]; exact mul_div_self g e hg
  have h3 : (d : Int) = (g : Int) * (e : Int) := congrArg Int.ofNat he
  rw [h2, h3]
  generalize divI g n = z at *
  rw [h1]
  generalize (g : Int) = G
  generalize (e : Int) = E
  exact ring_eq [z, G, E]

/-- Addition. -/
def add (a b : RatQ) : RatQ :=
  mk' (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
/-- Multiplication. -/
def mul (a b : RatQ) : RatQ := mk' (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
/-- Negation. -/
def neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.den_pos, by rw [Int.natAbs_neg]; exact a.red⟩
/-- Natural number as a rational. -/
def ofNat (n : Nat) : RatQ := mk' (Int.ofNat n) 1 Nat.one_pos
/-- Fraction `d / z` for an integer `z` (zero at zero). -/
def invAux (d : Nat) : Int → RatQ
  | .ofNat 0 => ofNat 0
  | .ofNat (k + 1) => mk' (d : Int) (k + 1) (Nat.succ_pos k)
  | .negSucc k => mk' (-(d : Int)) (k + 1) (Nat.succ_pos k)
/-- Reciprocal (zero at zero). -/
def inv (a : RatQ) : RatQ := invAux a.den a.num

instance : Add RatQ := ⟨add⟩
instance : Mul RatQ := ⟨mul⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨fun a b => add a (neg b)⟩

theorem Rep.add {a b : RatQ} {n m : Int} {d e : Nat} (ha : Rep a n d) (hb : Rep b m e) :
    Rep (a + b) (n * (e : Int) + m * (d : Int)) (d * e) := by
  refine (Rep.mk _ _ (Nat.mul_pos a.den_pos b.den_pos)).congr (Nat.mul_pos ha.2 hb.2) ?_
  have h1 := ha.1
  have h2 := hb.1
  show (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((d : Int) * (e : Int)) =
    (n * (e : Int) + m * (d : Int)) * ((a.den : Int) * (b.den : Int))
  generalize (a.den : Int) = A at *
  generalize (b.den : Int) = B at *
  generalize (d : Int) = D at *
  generalize (e : Int) = E at *
  exact lc2 [a.num, b.num, A, B, D, E, n, m] (B * E) h1 (A * D) h2

theorem Rep.mul {a b : RatQ} {n m : Int} {d e : Nat} (ha : Rep a n d) (hb : Rep b m e) :
    Rep (a * b) (n * m) (d * e) := by
  refine (Rep.mk _ _ (Nat.mul_pos a.den_pos b.den_pos)).congr (Nat.mul_pos ha.2 hb.2) ?_
  have h1 := ha.1
  have h2 := hb.1
  show (a.num * b.num) * ((d : Int) * (e : Int)) = (n * m) * ((a.den : Int) * (b.den : Int))
  generalize (a.den : Int) = A at *
  generalize (b.den : Int) = B at *
  generalize (d : Int) = D at *
  generalize (e : Int) = E at *
  exact lc2 [a.num, b.num, A, B, D, E, n, m] (b.num * E) h1 (n * A) h2

theorem Rep.neg {a : RatQ} {n : Int} {d : Nat} (ha : Rep a n d) : Rep (-a) (-n) d := by
  refine ⟨?_, ha.2⟩
  have h1 := ha.1
  show -a.num * (d : Int) = -n * (a.den : Int)
  generalize (a.den : Int) = A at *
  generalize (d : Int) = D at *
  exact lc1 [a.num, A, D, n] (-1) h1

theorem Rep.nat (n : Nat) : Rep (ofNat n) (Int.ofNat n) 1 := Rep.mk _ _ _

theorem Rep.zero_num {a : RatQ} (h : a.num = 0) : a = ofNat 0 := by
  refine (Rep.self a).uniq ((Rep.nat 0).congr a.den_pos ?_)
  rw [h]; generalize (a.den : Int) = A
  exact (ring_eq [A] : 0 * A = 0 * 1)

theorem mul_inv'' (a : RatQ) (h : a ≠ ofNat 0) : a * inv a = ofNat 1 := by
  have key : ∀ z : Int, a.num = z → a * invAux a.den z = ofNat 1 := by
    intro z hz
    cases z with
    | ofNat k => cases k with
      | zero => exact absurd (Rep.zero_num hz) h
      | succ k =>
        refine ((Rep.self a).mul (Rep.mk _ _ (Nat.succ_pos k))).uniq
          ((Rep.nat 1).congr (Nat.mul_pos a.den_pos (Nat.succ_pos k)) ?_)
        rw [hz]
        show (1 : Int) * ((a.den : Int) * ((k + 1 : Nat) : Int)) = ((k + 1 : Nat) : Int) * (a.den : Int) * 1
        generalize (a.den : Int) = A
        generalize ((k + 1 : Nat) : Int) = B
        exact ring_eq [A, B]
    | negSucc k =>
      refine ((Rep.self a).mul (Rep.mk _ _ (Nat.succ_pos k))).uniq
        ((Rep.nat 1).congr (Nat.mul_pos a.den_pos (Nat.succ_pos k)) ?_)
      rw [hz]
      show (1 : Int) * ((a.den : Int) * ((k + 1 : Nat) : Int)) = -((k + 1 : Nat) : Int) * -(a.den : Int) * 1
      generalize (a.den : Int) = A
      generalize ((k + 1 : Nat) : Int) = B
      exact ring_eq [A, B]
  exact key a.num rfl

instance instCRing : CRing RatQ where
  nat := ofNat
  add_assoc a b c := (((Rep.self a).add (Rep.self b)).add (Rep.self c)).uniq
    (((Rep.self a).add ((Rep.self b).add (Rep.self c))).congr
      (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos)
      (by show (a.num * ((b.den : Int) * (c.den : Int)) + (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) = ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) + c.num * ((a.den : Int) * (b.den : Int))) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))
          exact ring_eq [a.num, b.num, c.num, (a.den : Int), (b.den : Int), (c.den : Int)]))
  add_comm a b := ((Rep.self a).add (Rep.self b)).uniq
    (((Rep.self b).add (Rep.self a)).congr (Nat.mul_pos a.den_pos b.den_pos)
      (by show (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int)) = (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den : Int) * (a.den : Int))
          exact ring_eq [a.num, b.num, (a.den : Int), (b.den : Int)]))
  mul_assoc a b c := (((Rep.self a).mul (Rep.self b)).mul (Rep.self c)).uniq
    (((Rep.self a).mul ((Rep.self b).mul (Rep.self c))).congr
      (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos)
      (by show (a.num * (b.num * c.num)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) = (a.num * b.num * c.num) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))
          exact ring_eq [a.num, b.num, c.num, (a.den : Int), (b.den : Int), (c.den : Int)]))
  mul_comm a b := ((Rep.self a).mul (Rep.self b)).uniq
    (((Rep.self b).mul (Rep.self a)).congr (Nat.mul_pos a.den_pos b.den_pos)
      (by show (b.num * a.num) * ((a.den : Int) * (b.den : Int)) = (a.num * b.num) * ((b.den : Int) * (a.den : Int))
          exact ring_eq [a.num, b.num, (a.den : Int), (b.den : Int)]))
  mul_add a b c := ((Rep.self a).mul ((Rep.self b).add (Rep.self c))).uniq
    ((((Rep.self a).mul (Rep.self b)).add ((Rep.self a).mul (Rep.self c))).congr
      (Nat.mul_pos a.den_pos (Nat.mul_pos b.den_pos c.den_pos))
      (by show (a.num * b.num * ((a.den : Int) * (c.den : Int)) + a.num * c.num * ((a.den : Int) * (b.den : Int))) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) = (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
          exact ring_eq [a.num, b.num, c.num, (a.den : Int), (b.den : Int), (c.den : Int)]))
  zero_add a := ((Rep.nat 0).add (Rep.self a)).uniq
    ((Rep.self a).congr (Nat.mul_pos Nat.one_pos a.den_pos)
      (by show a.num * (1 * (a.den : Int)) = (0 * (a.den : Int) + a.num * 1) * (a.den : Int)
          exact ring_eq [a.num, (a.den : Int)]))
  zero_mul a := ((Rep.nat 0).mul (Rep.self a)).uniq
    ((Rep.nat 0).congr (Nat.mul_pos Nat.one_pos a.den_pos)
      (by show 0 * (1 * (a.den : Int)) = 0 * a.num * 1
          exact ring_eq [a.num, (a.den : Int)]))
  one_mul a := ((Rep.nat 1).mul (Rep.self a)).uniq
    ((Rep.self a).congr (Nat.mul_pos Nat.one_pos a.den_pos)
      (by show a.num * (1 * (a.den : Int)) = 1 * a.num * (a.den : Int)
          exact ring_eq [a.num, (a.den : Int)]))
  nat_succ n := (Rep.nat (n + 1)).uniq
    (((Rep.nat n).add (Rep.nat 1)).congr Nat.one_pos
      (by show ((Int.ofNat n) * 1 + 1 * 1) * 1 = ((Int.ofNat n) + 1) * (1 * 1)
          exact ring_eq [Int.ofNat n]))
  add_neg a := ((Rep.self a).add (Rep.self a).neg).uniq
    ((Rep.nat 0).congr (Nat.mul_pos a.den_pos a.den_pos)
      (by show 0 * ((a.den : Int) * (a.den : Int)) = (a.num * (a.den : Int) + -a.num * (a.den : Int)) * 1
          exact ring_eq [a.num, (a.den : Int)]))
  sub_eq _ _ := rfl

/-- Integer positivity. -/
def IPos (z : Int) : Prop := ∃ k : Nat, z = Int.ofNat (k + 1)

theorem IPos.add {a b : Int} : IPos a → IPos b → IPos (a + b)
  | ⟨k, hk⟩, ⟨l, hl⟩ => ⟨k + l + 1, by rw [hk, hl]; exact congrArg Int.ofNat (semi_eq [k, l] : (k + 1) + (l + 1) = k + l + 1 + 1)⟩
theorem IPos.mul {a b : Int} : IPos a → IPos b → IPos (a * b)
  | ⟨k, hk⟩, ⟨l, hl⟩ => ⟨k * l + k + l, by rw [hk, hl]; exact congrArg Int.ofNat (semi_eq [k, l] : (k + 1) * (l + 1) = k * l + k + l + 1)⟩
theorem IPos.nat {n : Nat} (h : 0 < n) : IPos (n : Int) := by
  cases n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ n => exact ⟨n, rfl⟩
theorem IPos.of_mul {z : Int} {d : Nat} (hd : 0 < d) (h : IPos (z * (d : Int))) : IPos z := by
  cases d with
  | zero => exact absurd hd (Nat.lt_irrefl 0)
  | succ d =>
    obtain ⟨k, hk⟩ := h
    cases z with
    | ofNat n => cases n with
      | zero =>
        have hk : Int.ofNat (0 * (d + 1)) = Int.ofNat (k + 1) := hk
        rw [Nat.mul_comm] at hk; exact nomatch hk
      | succ n => exact ⟨n, rfl⟩
    | negSucc n =>
      have hk : Int.negOfNat ((n + 1) * (d + 1)) = Int.ofNat (k + 1) := hk
      exact nomatch hk

theorem Rep.pos {a : RatQ} {n : Int} {d : Nat} (h : Rep a n d) (hn : IPos n) : IPos a.num :=
  IPos.of_mul h.2 (by rw [h.1]; exact hn.mul (IPos.nat a.den_pos))

/-- Strict order: the difference has positive numerator. -/
def lt (a b : RatQ) : Prop := IPos (b - a).num

theorem pos_iff_zero (a : RatQ) : lt (ofNat 0) a ↔ IPos a.num := by
  have e : a - ofNat 0 = a := (ring_eq [a] : a - 0 = a)
  unfold lt; rw [e]

instance instOField : OField RatQ where
  lt := lt
  inv := inv
  mul_inv := mul_inv''
  zero_lt_one := ⟨0, rfl⟩
  lt_irrefl a h := by
    obtain ⟨k, hk⟩ := h
    have e : a - a = 0 := ring_eq [a]
    rw [e] at hk; exact nomatch hk
  lt_trans a b c h h' := by
    have e : c - a = (b - a) + (c - b) := ring_eq [a, b, c]
    show IPos (c - a).num
    rw [e]
    exact ((Rep.self (b - a)).add (Rep.self (c - b))).pos
      ((h.mul (IPos.nat (c - b).den_pos)).add (h'.mul (IPos.nat (b - a).den_pos)))
  lt_tri a b := by
    cases h : (b - a).num with
    | ofNat k => cases k with
      | zero =>
        have h0 : b - a = 0 := Rep.zero_num h
        exact .inr (.inl (lc1 [a, b] (-1) h0))
      | succ k => exact .inl ⟨k, h⟩
    | negSucc k =>
      refine .inr (.inr ?_)
      have e : a - b = -(b - a) := ring_eq [a, b]
      show IPos (a - b).num
      rw [e]
      show IPos (-(b - a).num)
      rw [h]; exact ⟨k, rfl⟩
  add_lt a b c h := by
    have e : b + c - (a + c) = b - a := ring_eq [a, b, c]
    show IPos (b + c - (a + c)).num
    rw [e]; exact h
  mul_pos a b ha hb := (pos_iff_zero _).2
    (((Rep.self a).mul (Rep.self b)).pos (((pos_iff_zero a).1 ha).mul ((pos_iff_zero b).1 hb)))

instance : DecidableEq RatQ := fun a b =>
  match Int.decEq a.num b.num, Nat.decEq a.den b.den with
  | .isTrue h, .isTrue h' => .isTrue (ext' h h')
  | .isFalse h, _ => .isFalse (fun e => h (congrArg RatQ.num e))
  | .isTrue _, .isFalse h => .isFalse (fun e => h (congrArg RatQ.den e))

/-- Integer positivity is decidable. -/
def decIPos : (z : Int) → Decidable (IPos z)
  | .ofNat 0 => .isFalse (fun ⟨_, h⟩ => nomatch h)
  | .ofNat (k + 1) => .isTrue ⟨k, rfl⟩
  | .negSucc _ => .isFalse (fun ⟨_, h⟩ => nomatch h)

instance decLt (a b : RatQ) : Decidable (a < b) := decIPos (b - a).num

theorem ofNat_eq (n : Nat) : (CSemi.nat n : RatQ) = ofNat n := rfl

/-- Sanity check: rational arithmetic evaluates in the kernel. -/
theorem eval_test : (4 / 9 : RatQ) + 1 = 13 / 9 := by decide +kernel
/-- Sanity check: the order evaluates in the kernel. -/
theorem eval_lt : (-(4 / 117) : RatQ) < -(1 / 31) := by decide +kernel

end RatQ
end ChoiLam
