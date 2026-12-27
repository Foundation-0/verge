import ChoiLamPhase.Ring
/-
Axiom-free integer ring structure, division, gcd with Bezout coefficients, and prime factors.
-/
set_option genInjectivity false

namespace ChoiLam

instance instCSemiNat : CSemi Nat where
  nat n := n
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  mul_assoc a b c := by
    induction c with
    | zero => rfl
    | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ, Nat.mul_add]
  mul_comm := Nat.mul_comm
  mul_add := Nat.mul_add
  zero_add a := Nat.add_comm 0 a
  zero_mul a := Nat.mul_comm 0 a
  one_mul := Nat.one_mul
  nat_succ _ := rfl

instance sfLit0 (l : List Nat) : Sf l (.num 0) (0 : Nat) := ⟨rfl⟩
instance sfLit1 (l : List Nat) : Sf l (.num 1) (1 : Nat) := ⟨rfl⟩
instance sfLit2 (l : List Nat) : Sf l (.num 2) (2 : Nat) := ⟨rfl⟩
instance sfLit3 (l : List Nat) : Sf l (.num 3) (3 : Nat) := ⟨rfl⟩
instance sfLit4 (l : List Nat) : Sf l (.num 4) (4 : Nat) := ⟨rfl⟩
instance sfLit7 (l : List Nat) : Sf l (.num 7) (7 : Nat) := ⟨rfl⟩
instance sfLit8 (l : List Nat) : Sf l (.num 8) (8 : Nat) := ⟨rfl⟩

theorem nat_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (congrArg Nat.pred h)

/-! ### The integers as signed pairs of naturals -/

/-- `x` is the difference `p - n`. -/
def ZR : Int → Nat → Nat → Prop
  | .ofNat k, p, n => k + n = p
  | .negSucc k, p, n => p + (k + 1) = n

theorem ZR.uniq : ∀ {x y : Int} {p n : Nat}, ZR x p n → ZR y p n → x = y
  | .ofNat a, .ofNat b, p, n, h, h' => by
    have h : a + n = p := h
    have h' : b + n = p := h'
    rw [nat_add_right_cancel (h.trans h'.symm)]
  | .negSucc a, .negSucc b, p, n, h, h' => by
    have h : p + (a + 1) = n := h
    have h' : p + (b + 1) = n := h'
    have e : a + (p + 1) = b + (p + 1) :=
      (semi_eq [a, p]).trans ((h.trans h'.symm).trans (semi_eq [b, p]))
    rw [nat_add_right_cancel e]
  | .ofNat a, .negSucc b, p, n, h, h' => by
    have h : a + n = p := h
    have h' : p + (b + 1) = n := h'
    rw [← h] at h'
    have e : (a + b + 1) + n = 0 + n := (semi_eq [a, b, n]).trans (h'.trans (semi_eq [n]))
    exact nomatch nat_add_right_cancel e
  | .negSucc a, .ofNat b, p, n, h, h' => by
    have h : p + (a + 1) = n := h
    have h' : b + n = p := h'
    rw [← h'] at h
    have e : (a + b + 1) + n = 0 + n := (semi_eq [a, b, n]).trans (h.trans (semi_eq [n]))
    exact nomatch nat_add_right_cancel e

theorem ZR.congr : ∀ {x : Int} {p n p' n' : Nat}, ZR x p n → p + n' = p' + n → ZR x p' n'
  | .ofNat a, p, n, p', n', h, e => by
    have h : a + n = p := h
    show a + n' = p'
    rw [← h] at e
    exact nat_add_right_cancel (c := n) ((semi_eq [a, n, n']).trans e)
  | .negSucc a, p, n, p', n', h, e => by
    have h : p + (a + 1) = n := h
    show p' + (a + 1) = n'
    rw [← h] at e
    exact nat_add_right_cancel (c := p) ((semi_eq [a, p, p']).trans (e.symm.trans (semi_eq [p, n'])))

/-- Positive part. -/
def zp : Int → Nat
  | .ofNat k => k
  | .negSucc _ => 0
/-- Negative part. -/
def zn : Int → Nat
  | .ofNat _ => 0
  | .negSucc k => k + 1

theorem ZR.self : ∀ x : Int, ZR x (zp x) (zn x)
  | .ofNat _ => rfl
  | .negSucc k => Nat.zero_add (k + 1)

theorem ZR.subNat : ∀ m n : Nat, ZR (Int.subNatNat m n) m n
  | m, 0 => by
    have e : 0 - m = 0 := Nat.eq_zero_of_le_zero (Nat.sub_le 0 m)
    unfold Int.subNatNat
    rw [e]
    exact rfl
  | 0, n + 1 => by
    show ZR (Int.subNatNat 0 (n + 1)) 0 (n + 1)
    unfold Int.subNatNat
    exact Nat.zero_add (n + 1)
  | m + 1, n + 1 => by
    have h := ZR.subNat m n
    have e : Int.subNatNat (m + 1) (n + 1) = Int.subNatNat m n := by
      unfold Int.subNatNat
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    rw [e]
    exact h.congr (semi_eq [m, n])

theorem ZR.add : ∀ {x y : Int} {p n p' n' : Nat}, ZR x p n → ZR y p' n' →
    ZR (x + y) (p + p') (n + n')
  | .ofNat a, .ofNat b, p, n, p', n', h, h' => by
    have h : a + n = p := h
    have h' : b + n' = p' := h'
    show (a + b) + (n + n') = p + p'
    rw [← h, ← h']; exact semi_eq [a, b, n, n']
  | .negSucc a, .negSucc b, p, n, p', n', h, h' => by
    have h : p + (a + 1) = n := h
    have h' : p' + (b + 1) = n' := h'
    show p + p' + (a + b + 1 + 1) = n + n'
    rw [← h, ← h']; exact semi_eq [a, b, p, p']
  | .ofNat a, .negSucc b, p, n, p', n', h, h' => by
    have h : a + n = p := h
    have h' : p' + (b + 1) = n' := h'
    show ZR (Int.subNatNat a (b + 1)) _ _
    refine (ZR.subNat a (b + 1)).congr ?_
    rw [← h, ← h']; exact semi_eq [a, b, n, p']
  | .negSucc a, .ofNat b, p, n, p', n', h, h' => by
    have h : p + (a + 1) = n := h
    have h' : b + n' = p' := h'
    show ZR (Int.subNatNat b (a + 1)) _ _
    refine (ZR.subNat b (a + 1)).congr ?_
    rw [← h, ← h']; exact semi_eq [a, b, p, n']

theorem ZR.neg : ∀ {x : Int} {p n : Nat}, ZR x p n → ZR (-x) n p
  | .ofNat 0, p, n, h => by
    have h : 0 + n = p := h
    show 0 + p = n
    rw [← h]; exact semi_eq [n]
  | .ofNat (a + 1), p, n, h => by
    have h : a + 1 + n = p := h
    show n + (a + 1) = p
    rw [← h]; exact semi_eq [a, n]
  | .negSucc a, p, n, h => by
    have h : p + (a + 1) = n := h
    show a + 1 + p = n
    rw [← h]; exact semi_eq [a, p]

theorem ZR.negOfNat : ∀ k : Nat, ZR (Int.negOfNat k) 0 k
  | 0 => rfl
  | k + 1 => Nat.zero_add (k + 1)

theorem ZR.mul : ∀ {x y : Int} {p n p' n' : Nat}, ZR x p n → ZR y p' n' →
    ZR (x * y) (p * p' + n * n') (p * n' + n * p')
  | .ofNat a, .ofNat b, p, n, p', n', h, h' => by
    have h : a + n = p := h
    have h' : b + n' = p' := h'
    show (a * b) + (p * n' + n * p') = p * p' + n * n'
    rw [← h, ← h']; exact semi_eq [a, b, n, n']
  | .negSucc a, .negSucc b, p, n, p', n', h, h' => by
    have h : p + (a + 1) = n := h
    have h' : p' + (b + 1) = n' := h'
    show ((a + 1) * (b + 1)) + (p * n' + n * p') = p * p' + n * n'
    rw [← h, ← h']; exact semi_eq [a, b, p, p']
  | .ofNat a, .negSucc b, p, n, p', n', h, h' => by
    have h : a + n = p := h
    have h' : p' + (b + 1) = n' := h'
    show ZR (Int.negOfNat (a * (b + 1))) _ _
    refine (ZR.negOfNat _).congr ?_
    rw [← h, ← h']; exact semi_eq [a, b, n, p']
  | .negSucc a, .ofNat b, p, n, p', n', h, h' => by
    have h : p + (a + 1) = n := h
    have h' : b + n' = p' := h'
    show ZR (Int.negOfNat ((a + 1) * b)) _ _
    refine (ZR.negOfNat _).congr ?_
    rw [← h, ← h']; exact semi_eq [a, b, p, n']

instance instCRingInt : CRing Int where
  nat n := Int.ofNat n
  add_assoc a b c := (((ZR.self a).add (ZR.self b)).add (ZR.self c)).uniq
    (((ZR.self a).add ((ZR.self b).add (ZR.self c))).congr
      (semi_eq [zp a, zp b, zp c, zn a, zn b, zn c]))
  add_comm a b := ((ZR.self a).add (ZR.self b)).uniq
    (((ZR.self b).add (ZR.self a)).congr (semi_eq [zp a, zp b, zn a, zn b]))
  mul_assoc a b c := (((ZR.self a).mul (ZR.self b)).mul (ZR.self c)).uniq
    (((ZR.self a).mul ((ZR.self b).mul (ZR.self c))).congr
      (semi_eq [zp a, zp b, zp c, zn a, zn b, zn c]))
  mul_comm a b := ((ZR.self a).mul (ZR.self b)).uniq
    (((ZR.self b).mul (ZR.self a)).congr (semi_eq [zp a, zp b, zn a, zn b]))
  mul_add a b c := ((ZR.self a).mul ((ZR.self b).add (ZR.self c))).uniq
    ((((ZR.self a).mul (ZR.self b)).add ((ZR.self a).mul (ZR.self c))).congr
      (semi_eq [zp a, zp b, zp c, zn a, zn b, zn c]))
  zero_add a := (ZR.add (x := .ofNat 0) (p := 0) (n := 0) rfl (ZR.self a)).uniq
    ((ZR.self a).congr (semi_eq [zp a, zn a]))
  zero_mul a := (ZR.mul (x := .ofNat 0) (p := 0) (n := 0) rfl (ZR.self a)).uniq
    (ZR.congr (x := .ofNat 0) (p := 0) (n := 0) rfl (semi_eq [zp a, zn a]))
  one_mul a := (ZR.mul (x := .ofNat 1) (p := 1) (n := 0) rfl (ZR.self a)).uniq
    ((ZR.self a).congr (semi_eq [zp a, zn a]))
  nat_succ _ := rfl
  add_neg a := ((ZR.self a).add (ZR.self a).neg).uniq
    (ZR.congr (x := .ofNat 0) (p := 0) (n := 0) rfl (semi_eq [zp a, zn a]))
  sub_eq _ _ := rfl

instance rfIntLit0 (l : List Int) : Rf l (.num 0) (0 : Int) := ⟨rfl⟩
instance rfIntLit1 (l : List Int) : Rf l (.num 1) (1 : Int) := ⟨rfl⟩
instance rfIntLit2 (l : List Int) : Rf l (.num 2) (2 : Int) := ⟨rfl⟩
instance rfIntLit3 (l : List Int) : Rf l (.num 3) (3 : Int) := ⟨rfl⟩
instance rfIntLit4 (l : List Int) : Rf l (.num 4) (4 : Int) := ⟨rfl⟩
instance rfIntLit7 (l : List Int) : Rf l (.num 7) (7 : Int) := ⟨rfl⟩
instance rfIntLit8 (l : List Int) : Rf l (.num 8) (8 : Int) := ⟨rfl⟩
instance rfIntLit13 (l : List Int) : Rf l (.num 13) (13 : Int) := ⟨rfl⟩

theorem int_test (a b : Int) : (a + b) * (a - b) + 3 * b * b = a * a + 2 * b * b := ring_eq [a, b]

theorem int_mul_eq_zero : ∀ {a b : Int}, a * b = 0 → a = 0 ∨ b = 0
  | .ofNat 0, _, _ => .inl rfl
  | _, .ofNat 0, _ => .inr rfl
  | .ofNat (_ + 1), .ofNat (_ + 1), h => nomatch h
  | .ofNat (_ + 1), .negSucc _, h => nomatch h
  | .negSucc _, .ofNat (_ + 1), h => nomatch h
  | .negSucc _, .negSucc _, h => nomatch h

theorem int_cancel {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h0 : (a - b) * c = 0 := lc1 [a, b, c] 1 h
  cases int_mul_eq_zero h0 with
  | inl h1 => exact lc1 [a, b] 1 h1
  | inr h1 => exact absurd h1 hc

theorem ofNat_ne {n : Nat} (h : 0 < n) : (n : Int) ≠ 0 := by
  intro e
  have e : Int.ofNat n = Int.ofNat 0 := e
  exact absurd (Int.ofNat.inj e) (Nat.ne_of_gt h)

/-! ### Division with remainder -/

theorem div_mod_go (y : Nat) (hy : 0 < y) : ∀ (f x : Nat) (h : x < f),
    y * Nat.div.go y hy f x h + Nat.modCore.go y hy f x h = x
  | f + 1, x, h => by
    unfold Nat.div.go Nat.modCore.go
    cases Nat.decLe y x with
    | isFalse hn =>
      show y * 0 + x = x
      exact semi_eq [x, y]
    | isTrue hl =>
      have ih := div_mod_go y hy f (x - y) (Nat.div_rec_fuel_lemma hy hl h)
      show y * (Nat.div.go y hy f (x - y) _ + 1) + Nat.modCore.go y hy f (x - y) _ = x
      have e : ∀ a b : Nat, y * (a + 1) + b = (y * a + b) + y := fun a b => semi_eq [y, a, b]
      rw [e, ih]
      obtain ⟨k, hk⟩ := Nat.le.dest hl
      rw [← hk]
      have e2 : ∀ k, y + k - y = k := by
        intro k
        clear ih e hk hl
        induction y with
        | zero => exact Nat.zero_add k
        | succ y ihy =>
          rw [Nat.succ_add, Nat.succ_sub_succ]
          cases y with
          | zero => exact Nat.zero_add k
          | succ y => exact ihy (Nat.succ_pos _)
      rw [e2]; exact Nat.add_comm k y
  | 0, _, h => absurd h (Nat.not_lt_zero _)

theorem div_mod (x y : Nat) (hy : 0 < y) : y * (x / y) + x % y = x := by
  have key : y * (x / y) + Nat.modCore x y = x := by
    have h1 : x / y = Nat.div.go y hy (x + 1) x (Nat.lt_succ_self x) := by
      show Nat.div x y = _
      unfold Nat.div
      exact dite_eq_left hy
    have h2 : Nat.modCore x y = Nat.modCore.go y hy (x + 1) x (Nat.lt_succ_self x) := by
      unfold Nat.modCore
      exact dite_eq_left hy
    rw [h1, h2]; exact div_mod_go y hy _ _ _
  have h3 : x % y = Nat.modCore x y := by
    cases x with
    | zero =>
      have h : Nat.modCore 0 y < y ∧ y * (0 / y) + Nat.modCore 0 y = 0 := ⟨Nat.modCore_lt hy, key⟩
      show 0 = _
      exact (Nat.eq_zero_of_add_eq_zero_left h.2).symm
    | succ x =>
      show (if y ≤ x + 1 then Nat.modCore (x + 1) y else x + 1) = _
      cases Nat.decLe y (x + 1) with
      | isTrue h => exact ite_eq_left h
      | isFalse h =>
        rw [ite_eq_right h]
        unfold Nat.modCore
        rw [dite_eq_left hy]
        unfold Nat.modCore.go
        rw [dite_eq_right h]
  rw [h3]; exact key

/-! ### gcd with Bezout coefficients -/

/-- Euclid's algorithm with fuel. -/
def gcdF : Nat → Nat → Nat → Nat
  | 0, _, b => b
  | _ + 1, 0, b => b
  | f + 1, a + 1, b => gcdF f (b % (a + 1)) (a + 1)

/-- Greatest common divisor. -/
def gcdN (a b : Nat) : Nat := gcdF (a + 1) a b

theorem gcdF_spec : ∀ (f a b : Nat), a < f → (∃ c, a = gcdF f a b * c) ∧ (∃ c, b = gcdF f a b * c) ∧
    ∃ x y : Int, (gcdF f a b : Int) = a * x + b * y
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, 0, b, _ => ⟨⟨0, rfl⟩, ⟨1, (Nat.mul_one b).symm⟩, ⟨0, 1, by
      show (b : Int) = ((0 : Nat) : Int) * 0 + b * 1
      generalize (b : Int) = z
      exact (ring_eq [z] : z = 0 * 0 + z * 1)⟩⟩
  | f + 1, a + 1, b, h => by
    show (∃ c, a + 1 = gcdF f (b % (a + 1)) (a + 1) * c) ∧
      (∃ c, b = gcdF f (b % (a + 1)) (a + 1) * c) ∧ _
    have hr : b % (a + 1) < f :=
      Nat.lt_of_lt_of_le (Nat.mod_lt b (Nat.succ_pos a)) (Nat.le_of_lt_succ h)
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩, x, y, hxy⟩ := gcdF_spec f (b % (a + 1)) (a + 1) hr
    have hdm := div_mod b (a + 1) (Nat.succ_pos a)
    refine ⟨⟨d, hd⟩, ⟨d * (b / (a + 1)) + c, ?_⟩, ⟨y - x * ((b / (a + 1) : Nat) : Int), x, ?_⟩⟩
    · generalize gcdF f (b % (a + 1)) (a + 1) = g at hc hd
      generalize b % (a + 1) = r at hc hdm
      generalize b / (a + 1) = q at hdm
      rw [← hdm, hd, hc]; exact semi_eq [g, d, q, c]
    · show ((gcdF f (b % (a + 1)) (a + 1) : Nat) : Int) = _
      rw [hxy]
      have h2 : ((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int) + ((b % (a + 1) : Nat) : Int) = (b : Int) :=
        congrArg Int.ofNat hdm
      generalize ((a + 1 : Nat) : Int) = A at h2
      generalize ((b % (a + 1) : Nat) : Int) = R at h2
      generalize ((b / (a + 1) : Nat) : Int) = Q at h2
      generalize (b : Int) = B at h2
      exact lc1 [x, y, A, R, Q, B] x h2

theorem gcd_dvd_left (a b : Nat) : ∃ c, a = gcdN a b * c := (gcdF_spec _ a b (Nat.lt_succ_self a)).1
theorem gcd_dvd_right (a b : Nat) : ∃ c, b = gcdN a b * c :=
  (gcdF_spec _ a b (Nat.lt_succ_self a)).2.1
theorem gcd_bezout (a b : Nat) : ∃ x y : Int, (gcdN a b : Int) = a * x + b * y :=
  (gcdF_spec _ a b (Nat.lt_succ_self a)).2.2

/-- Bezout-form Euclid lemma over the integers. -/
theorem int_euclid {a b c x y : Int} (h : a * x + b * y = 1) (d : Int) (hd : b * c = a * d) :
    c = a * (c * x + d * y) :=
  lc2 [a, b, c, d, x, y] (-c) h y hd

end ChoiLam
