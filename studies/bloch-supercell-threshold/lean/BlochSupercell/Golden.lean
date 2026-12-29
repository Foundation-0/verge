import BlochSupercell.Scalars
/-
The golden extension `R[phi]`, `phi^2 = phi + 1`, of an ordered ring in which `5` has no square
root. `ZPhi = Z[phi]` and `QSqrt5 = Q(sqrt 5)` are its instances at `Int` and `Rat`.
-/
universe u

namespace BlochSupercell
open CSemi CRing ORing

/-- `5` has no square root, in homogeneous form. -/
class NoSqrt5 (R : Type u) [CRing R] : Prop where
  eq_zero : ∀ x y : R, x * x = 5 * (y * y) → y = 0

/-- Elements `re + im * phi`. -/
structure PhiExt (R : Type u) where
  re : R
  im : R

/-- The ring `Z[phi]`. -/
abbrev ZPhi := PhiExt Int
/-- The field `Q(sqrt 5)`. -/
abbrev QSqrt5 := PhiExt Rat

section
variable {R : Type u} [ORing R]

/-- Positivity of `(X + Y sqrt 5) / 2`. -/
def PosXY (X Y : R) : Prop := (0 < X ∧ 5 * (Y * Y) < X * X) ∨ (0 < Y ∧ X * X < 5 * (Y * Y))

theorem five_pos : (0 : R) < 5 := nat_pos 4

/-- `|b| < a` in squared form. -/
theorem add_pos_of_sq {a b : R} (ha : 0 < a) (h : b * b < a * a) : 0 < a + b := by
  cases lt_or_le 0 (a + b) with
  | inl h' => exact h'
  | inr h' =>
    have h1 : 0 ≤ -(a + b) := le_shift [a, b] h'
    have h2 : 0 ≤ (a + b) * (a + b) := sq_nonneg _
    have h3 := mul_nonneg (le_of_lt ha) h1
    exact absurd h (fun h => not_le_of_lt h
      (le_shift [a, b] (add_nonneg h2 (add_nonneg h3 h3))))

theorem posA_add {X Y U V : R} (h : 0 < X ∧ 5 * (Y * Y) < X * X)
    (h' : 0 < U ∧ 5 * (V * V) < U * U) :
    0 < X + U ∧ 5 * ((Y + V) * (Y + V)) < (X + U) * (X + U) := by
  refine ⟨add_pos h.1 (le_of_lt h'.1), ?_⟩
  have h1 : 0 < X * U + 5 * (-(Y * V)) := by
    refine add_pos_of_sq (mul_pos h.1 h'.1) ?_
    have s1 := mul_pos (sub_pos h.2) (mul_pos h'.1 h'.1)
    have s2 := mul_nonneg (mul_nonneg (le_of_lt five_pos) (sq_nonneg Y)) (le_of_lt (sub_pos h'.2))
    exact lt_shift [X, Y, U, V] (add_pos s1 s2)
  exact lt_shift [X, Y, U, V]
    (add_pos (add_pos (sub_pos h.2) (le_of_lt (sub_pos h'.2))) (le_of_lt (add_pos h1 (le_of_lt h1))))

theorem posB_add {X Y U V : R} (h : 0 < Y ∧ X * X < 5 * (Y * Y))
    (h' : 0 < V ∧ U * U < 5 * (V * V)) :
    0 < Y + V ∧ (X + U) * (X + U) < 5 * ((Y + V) * (Y + V)) := by
  refine ⟨add_pos h.1 (le_of_lt h'.1), ?_⟩
  have h1 : 0 < 5 * (Y * V) + -(X * U) := by
    refine add_pos_of_sq (mul_pos five_pos (mul_pos h.1 h'.1)) ?_
    have s1 := mul_pos (sub_pos h.2) (mul_pos five_pos (mul_pos h'.1 h'.1))
    have s2 := mul_nonneg (sq_nonneg X) (le_of_lt (sub_pos h'.2))
    exact lt_shift [X, Y, U, V] (add_pos s1 s2)
  exact lt_shift [X, Y, U, V]
    (add_pos (add_pos (sub_pos h.2) (le_of_lt (sub_pos h'.2))) (le_of_lt (add_pos h1 (le_of_lt h1))))

theorem pos_exclusive {X Y : R} (h : PosXY X Y) : ¬ PosXY (-X) (-Y) := by
  have e1 : -X * -X = X * X := ring_eq [X]
  have e2 : -Y * -Y = Y * Y := ring_eq [Y]
  intro h'
  unfold PosXY at h'
  rw [e1, e2] at h'
  cases h with
  | inl h => cases h' with
    | inl h' => exact lt_irrefl _ (lt_trans h.1 (lt_shift [X] h'.1))
    | inr h' => exact lt_irrefl _ (lt_trans h.2 h'.2)
  | inr h => cases h' with
    | inl h' => exact lt_irrefl _ (lt_trans h.2 h'.2)
    | inr h' => exact lt_irrefl _ (lt_trans h.1 (lt_shift [Y] h'.1))

theorem pos_tri [NoSqrt5 R] (X Y : R) : PosXY X Y ∨ (X = 0 ∧ Y = 0) ∨ PosXY (-X) (-Y) := by
  have e1 : -X * -X = X * X := ring_eq [X]
  have e2 : -Y * -Y = Y * Y := ring_eq [Y]
  have q1 := sq_nonneg X
  have q2 := mul_nonneg (le_of_lt (five_pos (R := R))) (sq_nonneg Y)
  cases lt_tri (5 * (Y * Y)) (X * X) with
  | inl h => cases lt_tri 0 X with
    | inl hX => exact .inl (.inl ⟨hX, h⟩)
    | inr hX => cases hX with
      | inl hX =>
        have e : (0 : R) * 0 = 0 := ring_eq []
        rw [← hX, e] at h; exact absurd q2 (not_le_of_lt h)
      | inr hX =>
        exact .inr (.inr (.inl ⟨lt_shift [X] hX, by rw [e1, e2]; exact h⟩))
  | inr h => cases h with
    | inl h =>
      have hY := NoSqrt5.eq_zero X Y h.symm
      have e : (5 : R) * (0 * 0) = 0 := ring_eq []
      rw [hY, e] at h
      exact .inr (.inl ⟨eq_zero_of_sq h.symm, hY⟩)
    | inr h => cases lt_tri 0 Y with
      | inl hY => exact .inl (.inr ⟨hY, h⟩)
      | inr hY => cases hY with
        | inl hY =>
          have e : (5 : R) * (0 * 0) = 0 := ring_eq []
          rw [← hY, e] at h; exact absurd q1 (not_le_of_lt h)
        | inr hY =>
          exact .inr (.inr (.inr ⟨lt_shift [Y] hY, by rw [e1, e2]; exact h⟩))

theorem pos_add [NoSqrt5 R] {X Y U V : R} (h : PosXY X Y) (h' : PosXY U V) :
    PosXY (X + U) (Y + V) := by
  cases pos_tri (X + U) (Y + V) with
  | inl k => exact k
  | inr k => cases k with
    | inl k =>
      have e1 : U = -X := lc1 [X, U] 1 k.1
      have e2 : V = -Y := lc1 [Y, V] 1 k.2
      rw [e1, e2] at h'; exact absurd h' (pos_exclusive h)
    | inr k =>
      have d1 : ∀ a b : R, a + -(a + b) = -b := fun a b => ring_eq [a, b]
      have d2 : ∀ a b : R, b + -(a + b) = -a := fun a b => ring_eq [a, b]
      cases k with
      | inl k => cases h with
        | inl h =>
          have m := posA_add h k
          rw [d1, d1] at m; exact absurd (Or.inl m) (pos_exclusive h')
        | inr h => cases h' with
          | inl h' =>
            have m := posA_add h' k
            rw [d2, d2] at m; exact absurd (Or.inl m) (pos_exclusive (.inr h))
          | inr h' => exact .inr (posB_add h h')
      | inr k => cases h with
        | inr h =>
          have m := posB_add h k
          rw [d1, d1] at m; exact absurd (Or.inr m) (pos_exclusive h')
        | inl h => cases h' with
          | inr h' =>
            have m := posB_add h' k
            rw [d2, d2] at m; exact absurd (Or.inr m) (pos_exclusive (.inl h))
          | inl h' => exact .inl (posA_add h h')

/-- Positivity of the doubled product. -/
theorem pos_mul {X Y U V : R} (h : PosXY X Y) (h' : PosXY U V) :
    PosXY (X * U + 5 * (Y * V)) (X * V + Y * U) := by
  have f := le_of_lt (five_pos (R := R))
  cases h with
  | inl h =>
    have hN := sub_pos h.2
    cases h' with
    | inl h' =>
      have hM := sub_pos h'.2
      refine .inl ⟨add_pos_of_sq (mul_pos h.1 h'.1) ?_, ?_⟩
      · exact lt_shift [X, Y, U, V] (add_pos (mul_pos hN (mul_pos h'.1 h'.1))
          (mul_nonneg (mul_nonneg f (sq_nonneg Y)) (le_of_lt hM)))
      · exact lt_shift [X, Y, U, V] (mul_pos hN hM)
    | inr h' =>
      have hM := sub_pos h'.2
      refine .inr ⟨add_pos_of_sq (mul_pos h.1 h'.1) ?_, ?_⟩
      · refine lt_of_mul_lt five_pos ?_
        exact lt_shift [X, Y, U, V] (add_pos (mul_pos hN (mul_pos five_pos (mul_pos h'.1 h'.1)))
          (mul_nonneg (mul_nonneg f (sq_nonneg Y)) (le_of_lt hM)))
      · exact lt_shift [X, Y, U, V] (mul_pos hN hM)
  | inr h =>
    have hN := sub_pos h.2
    cases h' with
    | inl h' =>
      have hM := sub_pos h'.2
      refine .inr ⟨?_, ?_⟩
      · have k : 0 < Y * U + X * V := by
          refine add_pos_of_sq (mul_pos h.1 h'.1) ?_
          refine lt_of_mul_lt five_pos ?_
          exact lt_shift [X, Y, U, V] (add_pos (mul_pos hN (mul_pos h'.1 h'.1))
            (mul_nonneg (sq_nonneg X) (le_of_lt hM)))
        exact lt_shift [X, Y, U, V] k
      · exact lt_shift [X, Y, U, V] (mul_pos hN hM)
    | inr h' =>
      have hM := sub_pos h'.2
      refine .inl ⟨?_, ?_⟩
      · have k : 0 < 5 * (Y * V) + X * U := by
          refine add_pos_of_sq (mul_pos five_pos (mul_pos h.1 h'.1)) ?_
          exact lt_shift [X, Y, U, V] (add_pos (mul_pos hN (mul_pos five_pos (mul_pos h'.1 h'.1)))
            (mul_nonneg (sq_nonneg X) (le_of_lt hM)))
        exact lt_shift [X, Y, U, V] k
      · exact lt_shift [X, Y, U, V] (mul_pos hN hM)

theorem pos_half {X Y : R} (h : PosXY (2 * X) (2 * Y)) : PosXY X Y := by
  have t := two_pos (K := R)
  have t4 : (0 : R) < 4 := nat_pos 3
  cases h with
  | inl h =>
    exact .inl ⟨pos_of_mul t h.1, lt_of_mul_lt t4 (lt_shift [X, Y] h.2)⟩
  | inr h =>
    exact .inr ⟨pos_of_mul t h.1, lt_of_mul_lt t4 (lt_shift [X, Y] h.2)⟩

namespace PhiExt

omit [ORing R] in
theorem ext' : ∀ {a b : PhiExt R}, a.re = b.re → a.im = b.im → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

/-- Positivity in the real embedding `phi = (1 + sqrt 5) / 2`. -/
def Pos (a : PhiExt R) : Prop := PosXY (2 * a.re + a.im) a.im

instance instCRing : CRing (PhiExt R) where
  add a b := ⟨a.re + b.re, a.im + b.im⟩
  mul a b := ⟨a.re * b.re + a.im * b.im, a.re * b.im + a.im * b.re + a.im * b.im⟩
  neg a := ⟨-a.re, -a.im⟩
  sub a b := ⟨a.re - b.re, a.im - b.im⟩
  nat n := ⟨nat n, 0⟩
  add_assoc a b c := ext' (add_assoc _ _ _) (add_assoc _ _ _)
  add_comm a b := ext' (add_comm _ _) (add_comm _ _)
  mul_assoc a b c := ext'
    (show ((a.re * b.re + a.im * b.im) * c.re + (a.re * b.im + a.im * b.re + a.im * b.im) * c.im) = (a.re * (b.re * c.re + b.im * c.im) + a.im * (b.re * c.im + b.im * c.re + b.im * c.im)) from
      ring_eq [a.re, a.im, b.re, b.im, c.re, c.im])
    (show ((a.re * b.re + a.im * b.im) * c.im + (a.re * b.im + a.im * b.re + a.im * b.im) * c.re + (a.re * b.im + a.im * b.re + a.im * b.im) * c.im) = (a.re * (b.re * c.im + b.im * c.re + b.im * c.im) + a.im * (b.re * c.re + b.im * c.im) + a.im * (b.re * c.im + b.im * c.re + b.im * c.im)) from
      ring_eq [a.re, a.im, b.re, b.im, c.re, c.im])
  mul_comm a b := ext'
    (show (a.re * b.re + a.im * b.im) = (b.re * a.re + b.im * a.im) from
      ring_eq [a.re, a.im, b.re, b.im])
    (show (a.re * b.im + a.im * b.re + a.im * b.im) = (b.re * a.im + b.im * a.re + b.im * a.im) from
      ring_eq [a.re, a.im, b.re, b.im])
  mul_add a b c := ext'
    (show (a.re * (b.re + c.re) + a.im * (b.im + c.im)) = ((a.re * b.re + a.im * b.im) + (a.re * c.re + a.im * c.im)) from
      ring_eq [a.re, a.im, b.re, b.im, c.re, c.im])
    (show (a.re * (b.im + c.im) + a.im * (b.re + c.re) + a.im * (b.im + c.im)) = ((a.re * b.im + a.im * b.re + a.im * b.im) + (a.re * c.im + a.im * c.re + a.im * c.im)) from
      ring_eq [a.re, a.im, b.re, b.im, c.re, c.im])
  zero_add a := ext' (zero_add _) (zero_add _)
  zero_mul a := ext'
    (show ((0 : R) * a.re + (0 : R) * a.im) = 0 from
      ring_eq [a.re, a.im])
    (show ((0 : R) * a.im + (0 : R) * a.re + (0 : R) * a.im) = 0 from
      ring_eq [a.re, a.im])
  one_mul a := ext'
    (show ((1 : R) * a.re + (0 : R) * a.im) = a.re from
      ring_eq [a.re, a.im])
    (show ((1 : R) * a.im + (0 : R) * a.re + (0 : R) * a.im) = a.im from
      ring_eq [a.re, a.im])
  nat_succ n := ext' (nat_succ n) (zero_add _).symm
  add_neg a := ext' (add_neg _) (add_neg _)
  sub_eq a b := ext' (sub_eq _ _) (sub_eq _ _)

instance instORing [NoSqrt5 R] : ORing (PhiExt R) where
  lt a b := Pos (b - a)
  le a b := Pos (b - a) ∨ a = b
  lt_irrefl a h := by
    have h : PosXY (2 * (a.re - a.re) + (a.im - a.im)) (a.im - a.im) := h
    have e1 : 2 * (a.re - a.re) + (a.im - a.im) = 0 := ring_eq [a.re, a.im]
    have e2 : a.im - a.im = 0 := ring_eq [a.im]
    have e3 : -(0 : R) = 0 := ring_eq []
    rw [e1, e2] at h
    have k := pos_exclusive h
    rw [e3] at k; exact k h
  lt_trans := fun {a b c} h h' => by
    have m := pos_add h h'
    have e1 : 2 * (b.re - a.re) + (b.im - a.im) + (2 * (c.re - b.re) + (c.im - b.im))
      = 2 * (c.re - a.re) + (c.im - a.im) := ring_eq [a.re, a.im, b.re, b.im, c.re, c.im]
    have e2 : (b.im - a.im) + (c.im - b.im) = c.im - a.im := ring_eq [a.im, b.im, c.im]
    have m : PosXY (2 * (b.re - a.re) + (b.im - a.im) + (2 * (c.re - b.re) + (c.im - b.im)))
      ((b.im - a.im) + (c.im - b.im)) := m
    rw [e1, e2] at m; exact m
  lt_tri a b := by
    cases pos_tri (2 * (b.re - a.re) + (b.im - a.im)) (b.im - a.im) with
    | inl h => exact .inl h
    | inr h => cases h with
      | inl h =>
        have e2 : a.im = b.im := lc1 [a.im, b.im] (-1) h.2
        have h1 := h.1
        have e3 : 2 * (b.re - a.re) = 0 := lc2 [a.re, a.im, b.re, b.im] 1 h1 1 e2
        have e4 := eq_zero_of_mul (ne_of_gt two_pos) e3
        exact .inr (.inl (ext' (lc1 [a.re, b.re] (-1) e4) e2))
      | inr h =>
        refine .inr (.inr ?_)
        show PosXY (2 * (a.re - b.re) + (a.im - b.im)) (a.im - b.im)
        have e1 : -(2 * (b.re - a.re) + (b.im - a.im)) = 2 * (a.re - b.re) + (a.im - b.im) :=
          ring_eq [a.re, a.im, b.re, b.im]
        have e2 : -(b.im - a.im) = a.im - b.im := ring_eq [a.im, b.im]
        rw [e1, e2] at h; exact h
  le_iff := Iff.rfl
  add_lt_add_left := fun {a b} c h => by
    have h : PosXY (2 * (b.re - a.re) + (b.im - a.im)) (b.im - a.im) := h
    show PosXY (2 * ((c.re + b.re) - (c.re + a.re)) + ((c.im + b.im) - (c.im + a.im)))
      ((c.im + b.im) - (c.im + a.im))
    have e2 : (c.im + b.im) - (c.im + a.im) = b.im - a.im := ring_eq [a.im, b.im, c.im]
    have e1 : (c.re + b.re) - (c.re + a.re) = b.re - a.re := ring_eq [a.re, b.re, c.re]
    rw [e1, e2]; exact h
  mul_pos := fun {a b} h h' => by
    have k : ∀ z : PhiExt R, PosXY (2 * (z.re - 0) + (z.im - 0)) (z.im - 0) →
        PosXY (2 * z.re + z.im) z.im := fun z h => by
      have e1 : z.re - 0 = z.re := ring_eq [z.re]
      have e2 : z.im - 0 = z.im := ring_eq [z.im]
      rw [e1, e2] at h; exact h
    have m := pos_mul (k a h) (k b h')
    have e1 : (2 * a.re + a.im) * (2 * b.re + b.im) + 5 * (a.im * b.im)
      = 2 * (2 * (a.re * b.re + a.im * b.im - 0) + (a.re * b.im + a.im * b.re + a.im * b.im - 0)) :=
      ring_eq [a.re, a.im, b.re, b.im]
    have e2 : (2 * a.re + a.im) * b.im + a.im * (2 * b.re + b.im)
      = 2 * (a.re * b.im + a.im * b.re + a.im * b.im - 0) := ring_eq [a.re, a.im, b.re, b.im]
    rw [e1, e2] at m
    exact pos_half m
  zero_lt_one := by
    refine .inl ⟨?_, ?_⟩
    · show (0 : R) < 2 * (1 - 0) + (0 - 0)
      exact lt_shift [] (two_pos (K := R))
    · show 5 * (((0 : R) - 0) * (0 - 0)) < (2 * (1 - 0) + (0 - 0)) * (2 * (1 - 0) + (0 - 0))
      exact lt_shift [] (nat_pos 3 : (0 : R) < 4)

/-- Field structure over a base field. -/
instance instOField {F : Type u} [OField F] [NoSqrt5 F] : OField (PhiExt F) where
  inv a :=
    let w := (a.re * a.re + a.re * a.im - a.im * a.im)⁻¹
    ⟨(a.re + a.im) * w, -(a.im * w)⟩
  mul_inv a ha := by
    have hn : a.re * a.re + a.re * a.im - a.im * a.im ≠ 0 := by
      intro h
      have h1 : (2 * a.re + a.im) * (2 * a.re + a.im) = 5 * (a.im * a.im) :=
        lc1 [a.re, a.im] 4 h
      have h2 := NoSqrt5.eq_zero _ _ h1
      have h3 : a.re * a.re = 0 := lc2 [a.re, a.im] 1 h (a.im - a.re) h2
      exact ha (ext' (eq_zero_of_sq h3) h2)
    have h := OField.mul_inv _ hn
    have h : (a.re * a.re + a.re * a.im - a.im * a.im)
      * (a.re * a.re + a.re * a.im - a.im * a.im)⁻¹ = 1 := h
    generalize hw : (a.re * a.re + a.re * a.im - a.im * a.im)⁻¹ = w at h
    refine ext' ?_ ?_
    · show a.re * ((a.re + a.im) * w) + a.im * -(a.im * w) = 1
      exact lc1 [a.re, a.im, w] 1 h
    · show a.re * -(a.im * w) + a.im * ((a.re + a.im) * w) + a.im * -(a.im * w) = 0
      exact ring_eq [a.re, a.im, w]

/-- The golden element `phi`. -/
def phi : PhiExt R := ⟨0, 1⟩

theorem phi_sq : (phi : PhiExt R) * phi = phi + 1 :=
  ext' (show (0 : R) * 0 + 1 * 1 = 0 + 1 from ring_eq [])
    (show (0 : R) * 1 + 1 * 0 + 1 * 1 = 1 + 0 from ring_eq [])

theorem phi_pos [NoSqrt5 R] : (0 : PhiExt R) < phi := by
  refine .inr ⟨?_, ?_⟩
  · show (0 : R) < 1 - 0
    exact lt_shift [] (zero_lt_one (K := R))
  · show (2 * ((0 : R) - 0) + (1 - 0)) * (2 * (0 - 0) + (1 - 0)) < 5 * ((1 - 0) * (1 - 0))
    exact lt_shift [] (nat_pos 3 : (0 : R) < 4)

end PhiExt
end

/-! ### Irrationality of `sqrt 5` over `Int` and `Rat` -/

theorem nat_five_dvd_of_sq {x : Nat} (h : x * x % 5 = 0) : x % 5 = 0 := by
  have h1 : (x % 5) * (x % 5) % 5 = 0 := by rw [← Nat.mul_mod]; exact h
  have h2 := Nat.mod_lt x (show 0 < 5 by decide)
  generalize x % 5 = r at *
  match r with
  | 0 => rfl
  | 1 => exact nomatch h1
  | 2 => exact nomatch h1
  | 3 => exact nomatch h1
  | 4 => exact nomatch h1
  | r + 5 => exact absurd h2 (Nat.not_lt.2 (Nat.le_add_left 5 r))

theorem nat_no_sqrt5 : ∀ n x y : Nat, y ≤ n → x * x = 5 * (y * y) → y = 0
  | 0, _, _, h, _ => Nat.le_zero.1 h
  | n + 1, x, y, h, e => by
    have h1 : x * x % 5 = 0 := by rw [e]; exact Nat.mul_mod_right 5 _
    obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero (nat_five_dvd_of_sq h1)
    have e1 : 5 * (5 * (a * a)) = 5 * (y * y) := by
      rw [← e, ha, Nat.mul_assoc 5 a, Nat.mul_left_comm a 5 a]
    have e1 := Nat.eq_of_mul_eq_mul_left (by decide) e1
    have h2 : y * y % 5 = 0 := by rw [← e1]; exact Nat.mul_mod_right 5 _
    obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero (nat_five_dvd_of_sq h2)
    have e2 : 5 * (a * a) = 5 * (5 * (b * b)) := by
      rw [e1, hb, Nat.mul_assoc 5 b, Nat.mul_left_comm b 5 b]
    have e2 := Nat.eq_of_mul_eq_mul_left (by decide) e2
    have h3 : b ≤ n := by
      cases b with
      | zero => exact Nat.zero_le _
      | succ b => omega
    have := nat_no_sqrt5 n a b h3 e2
    rw [hb, this]

instance instNoSqrt5Int : NoSqrt5 Int where
  eq_zero x y h := by
    have h1 := congrArg Int.natAbs h
    have h1 : (x * x).natAbs = ((5 : Int) * (y * y)).natAbs := h1
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at h1
    exact Int.natAbs_eq_zero.1 (nat_no_sqrt5 _ _ _ (Nat.le_refl _) h1)

instance instNoSqrt5Rat : NoSqrt5 Rat where
  eq_zero x y h := by
    have hx := Rep.self x
    have hy := Rep.self y
    have h1 := ((ratNat_rep 5).mul (hy.mul hy)).1
    have h : ratMul x x = ratMul (ratNat 5) (ratMul y y) := h
    rw [← h] at h1
    have h2 := (hx.mul hx).1
    have p1 := den_pos (ratMul x x)
    have p2 := den_pos y
    have h1 : (ratMul x x).num * (1 * ((y.den : Int) * (y.den : Int)))
      = 5 * (y.num * y.num) * ((ratMul x x).den : Int) := h1
    have h2 : (ratMul x x).num * ((x.den : Int) * (x.den : Int))
      = x.num * x.num * ((ratMul x x).den : Int) := h2
    have h3 : (x.num * y.den) * (x.num * y.den) = 5 * ((y.num * x.den) * (y.num * x.den)) := by
      apply int_cancel p1
      generalize ((ratMul x x).den : Int) = D at *
      generalize (ratMul x x).num = N at *
      generalize (x.den : Int) = X at *
      generalize (y.den : Int) = Y at *
      exact lc2 [x.num, y.num, X, Y, D, N] (-(Y * Y)) h2 (X * X) h1
    have h4 := NoSqrt5.eq_zero _ _ h3
    have h5 : y.num = 0 := by
      cases Int.mul_eq_zero.1 h4 with
      | inl h => exact h
      | inr h => exact absurd h (Int.ne_of_gt (den_pos x))
    refine Rep.uniq hy (ratNat_rep 0) ?_
    rw [h5]; exact (Int.zero_mul _).trans (Int.zero_mul _).symm

/-- `Z[phi]` is an ordered ring and `Q(sqrt 5)` an ordered field. -/
theorem zphi_golden : (PhiExt.phi : ZPhi) * PhiExt.phi = PhiExt.phi + 1 ∧ (0 : ZPhi) < PhiExt.phi :=
  ⟨PhiExt.phi_sq, PhiExt.phi_pos⟩

theorem qsqrt5_golden : (PhiExt.phi : QSqrt5) * PhiExt.phi = PhiExt.phi + 1
    ∧ (0 : QSqrt5) < PhiExt.phi ∧ (2 : QSqrt5) * (2 : QSqrt5)⁻¹ = 1 :=
  ⟨PhiExt.phi_sq, PhiExt.phi_pos, OField.mul_inv _ (ne_of_gt two_pos)⟩

end BlochSupercell
