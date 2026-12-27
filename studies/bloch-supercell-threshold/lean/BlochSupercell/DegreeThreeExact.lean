import BlochSupercell.DegreeTwoExact
/-
Theorem Z1-B.4: exact cubic critical depths at `d = 3`, `P = 5`, and the strict separation of
`{1, ..., 5}` from `{4, 5}`.

`g` is the golden ratio (`g * g = g + 1`, `0 < g`) and `h` is one half (`2 * h = 1`). The screen
nodes are `-1`, `-(g * h) = -phi/2`, `-h = -1/2`, `0`, `(g - 1) * h = 1/(2 phi)`, `1`.
Every gap carries a three-node dual identity whose multipliers are cubic Bernstein forms with
coefficients in `Z[phi]`.
-/
universe u

namespace BlochSupercell
open CSemi CRing ORing

section Defs
variable {K : Type u} [CRing K]

/-- The mean-one cubic `1 + c_1 T_1 + c_2 T_2 + c_3 T_3`. -/
def cubic (c1 c2 c3 t : K) : K := 1 + c1 * t + c2 * (2 * t ^ 2 - 1) + c3 * (4 * t ^ 3 - 3 * t)

/-- Homogeneous cubic Bernstein form in `u = 2 (t - a)`, `w = 2 (b - t)`. -/
def bern3 (b0 b1 b2 b3 u w : K) : K :=
  b0 * w ^ 3 + 3 * b1 * (u * w ^ 2) + 3 * b2 * (u ^ 2 * w) + b3 * u ^ 3

/-- Extremal cubic of the screen `{1, ..., 5}`. -/
def p_star_15 (g t : K) : K := 2 * (2 * g * t - 1) * (t ^ 2 - 1)

/-- Extremal cubic of the screen `{4, 5}`. -/
def p_star_45 (g t : K) : K := 2 * g ^ 2 * t * (1 - t) * (2 * t + g)

instance rfCubic (l : List K) (a b c t : K) (x y z w : Ex) [ha : Rf l x a] [hb : Rf l y b]
    [hc : Rf l z c] [ht : Rf l w t] :
    Rf l (1 + x * w + y * (2 * w ^ 2 - 1) + z * (4 * w ^ 3 - 3 * w)) (cubic a b c t) :=
  ⟨by rw [← ha.eq, ← hb.eq, ← hc.eq, ← ht.eq]; rfl⟩

instance rfBern3 (l : List K) (a b c d u w : K) (x y z v p q : Ex) [ha : Rf l x a] [hb : Rf l y b]
    [hc : Rf l z c] [hd : Rf l v d] [hu : Rf l p u] [hw : Rf l q w] :
    Rf l (x * q ^ 3 + 3 * y * (p * q ^ 2) + 3 * z * (p ^ 2 * q) + v * p ^ 3) (bern3 a b c d u w) :=
  ⟨by rw [← ha.eq, ← hb.eq, ← hc.eq, ← hd.eq, ← hu.eq, ← hw.eq]; rfl⟩

instance rfPstar15 (l : List K) (g t : K) (x w : Ex) [hg : Rf l x g] [ht : Rf l w t] :
    Rf l (2 * (2 * x * w - 1) * (w ^ 2 - 1)) (p_star_15 g t) := ⟨by rw [← hg.eq, ← ht.eq]; rfl⟩

instance rfPstar45 (l : List K) (g t : K) (x w : Ex) [hg : Rf l x g] [ht : Rf l w t] :
    Rf l (2 * x ^ 2 * w * (1 - w) * (2 * w + x)) (p_star_45 g t) :=
  ⟨by rw [← hg.eq, ← ht.eq]; rfl⟩

theorem cubic_eq_cosPolyEval (c1 c2 c3 t : K) :
    cosPolyEval [c1, c2, c3] t = cubic c1 c2 c3 t :=
  show 1 + (c1 * t + (c2 * (2 * t * t - 1) + (c3 * (2 * t * (2 * t * t - 1) - t) + 0)))
    = cubic c1 c2 c3 t from ring_eq [c1, c2, c3, t]

/-- Every mean-one polynomial of degree `≤ 3` is a `cubic`. -/
theorem cosPolyEval_deg3 : ∀ {c : List K}, c.length ≤ 3 →
    ∃ c1 c2 c3 : K, ∀ t, cosPolyEval c t = cubic c1 c2 c3 t
  | [], _ => ⟨0, 0, 0, fun t => show (1 : K) + 0 = cubic 0 0 0 t from ring_eq [t]⟩
  | [a], _ => ⟨a, 0, 0, fun t => show 1 + (a * t + 0) = cubic a 0 0 t from ring_eq [a, t]⟩
  | [a, b], _ => ⟨a, b, 0, fun t =>
      show 1 + (a * t + (b * (2 * t * t - 1) + 0)) = cubic a b 0 t from ring_eq [a, b, t]⟩
  | [a, b, c], _ => ⟨a, b, c, fun t => cubic_eq_cosPolyEval a b c t⟩
  | _ :: _ :: _ :: _ :: _, h => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
      (Nat.le_of_succ_le_succ h))) (Nat.not_succ_le_zero _)

theorem cubic_m1 (c1 c2 c3 : K) : cubic c1 c2 c3 (-1) = 1 - c1 + c2 - c3 :=
  ring_eq [c1, c2, c3]
theorem cubic_zero (c1 c2 c3 : K) : cubic c1 c2 c3 0 = 1 - c2 :=
  ring_eq [c1, c2, c3]
theorem cubic_one (c1 c2 c3 : K) : cubic c1 c2 c3 1 = 1 + c1 + c2 + c3 :=
  ring_eq [c1, c2, c3]
theorem cubic_mh {h : K} (hh : 2 * h = 1) (c1 c2 c3 : K) :
    2 * cubic c1 c2 c3 (-h) = 2 - c1 - c2 + 2 * c3 :=
  lcx1 [h, c1, c2, c3]
    (-X 1 + 2*X 2*X 0 + X 2 - 4*X 3*X 0^2 - 2*X 3*X 0 + 2*X 3) hh
theorem cubic_x1 {g h : K} (hg : g * g = g + 1) (hh : 2 * h = 1) (c1 c2 c3 : K) :
    2 * cubic c1 c2 c3 (-(g * h)) = 2 - g * c1 + (g - 1) * c2 + (g - 1) * c3 :=
  lcx2 [g, h, c1, c2, c3]
    (X 3 - X 4*X 0 - X 4)
    (-X 2*X 0 + 2*X 3*X 0^2*X 1 + X 3*X 0^2 - 4*X 4*X 0^3*X 1^2 - 2*X 4*X 0^3*X 1 - X 4*X 0^3 + 3*X 4*X 0) hg hh
theorem cubic_x4 {g h : K} (hg : g * g = g + 1) (hh : 2 * h = 1) (c1 c2 c3 : K) :
    2 * cubic c1 c2 c3 ((g - 1) * h) = 2 + (g - 1) * c1 - g * c2 - g * c3 :=
  lcx2 [g, h, c1, c2, c3]
    (X 3 + X 4*X 0 - 2*X 4)
    (X 2*X 0 - X 2 + 2*X 3*X 0^2*X 1 + X 3*X 0^2 - 4*X 3*X 0*X 1 - 2*X 3*X 0 + 2*X 3*X 1 + X 3 + 4*X 4*X 0^3*X 1^2 + 2*X 4*X 0^3*X 1 + X 4*X 0^3 - 12*X 4*X 0^2*X 1^2 - 6*X 4*X 0^2*X 1 - 3*X 4*X 0^2 + 12*X 4*X 0*X 1^2 + 6*X 4*X 0*X 1 - 4*X 4*X 1^2 - 2*X 4*X 1 + 2*X 4) hg hh

/-- `p*_15 = 1 - phi T_1 - T_2 + phi T_3`. -/
theorem p_star_15_eq_cubic (g t : K) : cubic (-g) (-1) g t = p_star_15 g t := ring_eq [g, t]

/-- `p*_45 = 1 + (phi - 1) T_1 + T_2 - phi^2 T_3`. -/
theorem p_star_45_eq_cubic {g : K} (hg : g * g = g + 1) (t : K) :
    cubic (g - 1) 1 (-(g ^ 2)) t = p_star_45 g t :=
  lcx1 [g, t] (2*X 0*X 1^2 - 2*X 0*X 1 - 2*X 1^2 + X 1) hg
end Defs

section Cubic
variable {K : Type u} [ORing K]

/-- All four Bernstein coefficients are nonnegative. -/
def BernNonneg (b0 b1 b2 b3 : K) : Prop := 0 ≤ b0 ∧ 0 ≤ b1 ∧ 0 ≤ b2 ∧ 0 ≤ b3

theorem pow_nonneg {a : K} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => zero_le_one
  | n + 1 => mul_nonneg (pow_nonneg ha n) ha

/-- A Bernstein form with nonnegative coefficients is nonnegative on its interval. -/
theorem BernNonneg.eval {b0 b1 b2 b3 u w : K} (hb : BernNonneg b0 b1 b2 b3) (hu : 0 ≤ u)
    (hw : 0 ≤ w) : 0 ≤ bern3 b0 b1 b2 b3 u w := by
  obtain ⟨h0, h1, h2, h3⟩ := hb
  have t3 : (0 : K) ≤ 3 := nat_nonneg 3
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg h0 (pow_nonneg hw 3))
    (mul_nonneg (mul_nonneg t3 h1) (mul_nonneg hu (pow_nonneg hw 2))))
    (mul_nonneg (mul_nonneg t3 h2) (mul_nonneg (pow_nonneg hu 2) hw)))
    (mul_nonneg h3 (pow_nonneg hu 3))

/-! ### The five gaps of `{1, ..., 5}` -/

/-- Gap `[-1, -phi/2]` via the nodes `(-1, -phi/2, 1)`. -/
theorem deg3_15_gap1_dual {g h : K} (hg : g * g = g + 1) (hh : 2 * h = 1) (c1 c2 c3 t : K) :
    60 * cubic c1 c2 c3 t + bern3 0 (40 * g) (30 * g + 10) 0 (2 * t + 2) (-g - 2 * t) =
        bern3 (480 * g + 300) (285 * g + 170) (125 * g + 75) 0 (2 * t + 2) (-g - 2 * t) * (cubic c1 c2 c3 (-1)) +
        bern3 0 (112 * g + 64) (188 * g + 116) (240 * g + 150) (2 * t + 2) (-g - 2 * t) * (2 * cubic c1 c2 c3 (-(g * h))) +
        bern3 0 (11 * g + 2) (9 * g + 3) 0 (2 * t + 2) (-g - 2 * t) * (cubic c1 c2 c3 1) := by
  rw [cubic_m1, cubic_x1 hg hh, cubic_one]
  have i0 : Rf [g, t, c1, c2, c3] _ (bern3 (480 * g + 300) (285 * g + 170) (125 * g + 75) 0 (2 * t + 2) (-g - 2 * t)) := inferInstance
  have i1 : Rf [g, t, c1, c2, c3] _ (bern3 0 (112 * g + 64) (188 * g + 116) (240 * g + 150) (2 * t + 2) (-g - 2 * t)) := inferInstance
  have i2 : Rf [g, t, c1, c2, c3] _ (bern3 0 (11 * g + 2) (9 * g + 3) 0 (2 * t + 2) (-g - 2 * t)) := inferInstance
  exact lcx1 [g, t, c1, c2, c3]
    (672*X 2*X 0^2*X 1 + 192*X 2*X 0^2 + 432*X 2*X 0*X 1^2 - 2004*X 2*X 0*X 1 - 336*X 2*X 0 + 96*X 2*X 1^3 - 576*X 2*X 1^2 + 1668*X 2*X 1 - 672*X 3*X 0^2*X 1 - 192*X 3*X 0^2 - 432*X 3*X 0*X 1^2 + 2544*X 3*X 0*X 1 + 876*X 3*X 0 - 96*X 3*X 1^3 + 696*X 3*X 1^2 - 2688*X 3*X 1 - 1140*X 3 - 672*X 4*X 0^2*X 1 - 1152*X 4*X 0^2 - 432*X 4*X 0*X 1^2 + 204*X 4*X 0*X 1 + 2736*X 4*X 0 - 96*X 4*X 1^3 - 144*X 4*X 1^2 + 1092*X 4*X 1 - 1200*X 4 + 480*X 0^2 - 2100*X 0 + 2340) hg

/-- The three dual multipliers have nonnegative Bernstein coefficients on the gap. -/
theorem deg3_15_gap1_coeffs {g : K} (h0 : 0 < g) :
    BernNonneg (K := K) (480 * g + 300) (285 * g + 170) (125 * g + 75) 0 ∧
    BernNonneg (K := K) 0 (112 * g + 64) (188 * g + 116) (240 * g + 150) ∧
    BernNonneg (K := K) 0 (11 * g + 2) (9 * g + 3) 0 :=
  ⟨⟨(le_of_lt (add_pos (mul_pos (nat_pos 479) h0) (nat_nonneg 300))), (le_of_lt (add_pos (mul_pos (nat_pos 284) h0) (nat_nonneg 170))), (le_of_lt (add_pos (mul_pos (nat_pos 124) h0) (nat_nonneg 75))), (nat_nonneg 0)⟩,
    ⟨(nat_nonneg 0), (le_of_lt (add_pos (mul_pos (nat_pos 111) h0) (nat_nonneg 64))), (le_of_lt (add_pos (mul_pos (nat_pos 187) h0) (nat_nonneg 116))), (le_of_lt (add_pos (mul_pos (nat_pos 239) h0) (nat_nonneg 150)))⟩,
    ⟨(nat_nonneg 0), (le_of_lt (add_pos (mul_pos (nat_pos 10) h0) (nat_nonneg 2))), (le_of_lt (add_pos (mul_pos (nat_pos 8) h0) (nat_nonneg 3))), (nat_nonneg 0)⟩⟩

/-- `2 * depth ≤ 1`: the complement of the doubled depth has nonnegative Bernstein coefficients. -/
theorem deg3_15_gap1_half {g : K} (hg : g * g = g + 1) (h0 : 0 < g) (t : K) :
    60 - 2 * (bern3 0 (40 * g) (30 * g + 10) 0 (2 * t + 2) (-g - 2 * t)) =
        bern3 (480 * g + 300) (400 * g + 300) (420 * g + 280) (480 * g + 300) (2 * t + 2) (-g - 2 * t) ∧
    BernNonneg (K := K) (480 * g + 300) (400 * g + 300) (420 * g + 280) (480 * g + 300) :=
  ⟨lcx1 [g, t] (480*X 0^2 - 2100*X 0 + 2340) hg,
    ⟨(le_of_lt (add_pos (mul_pos (nat_pos 479) h0) (nat_nonneg 300))), (le_of_lt (add_pos (mul_pos (nat_pos 399) h0) (nat_nonneg 300))), (le_of_lt (add_pos (mul_pos (nat_pos 419) h0) (nat_nonneg 280))), (le_of_lt (add_pos (mul_pos (nat_pos 479) h0) (nat_nonneg 300)))⟩⟩

/-- Depth at most `1/2` on this gap. -/
theorem deg3_15_gap1 {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1)
    {c1 c2 c3 t : K} (p1 : 0 ≤ cubic c1 c2 c3 (-1)) (p2 : 0 ≤ cubic c1 c2 c3 (-(g * h))) (p3 : 0 ≤ cubic c1 c2 c3 1)
    (k1 : (-1) ≤ t) (k2 : t ≤ (-(g * h))) :
    0 ≤ 2 * cubic c1 c2 c3 t + 1 := by
  have u0 : 0 ≤ (2 * t + 2) := by
    have k := sub_nonneg k1
    exact le_shift [t] (add_nonneg k k)
  have w0 : 0 ≤ (-g - 2 * t) := by
    have k := sub_nonneg k2
    exact le_lcx1 [g, h, t] (X 0) hh (add_nonneg k k)
  obtain ⟨b1, b2, b3⟩ := deg3_15_gap1_coeffs (K := K) h0
  have s := add_nonneg (add_nonneg (mul_nonneg (b1.eval u0 w0) p1)
    (mul_nonneg (b2.eval u0 w0) (mul_nonneg (le_of_lt two_pos) p2))) (mul_nonneg (b3.eval u0 w0) p3)
  rw [← deg3_15_gap1_dual hg hh] at s
  obtain ⟨e, b4⟩ := deg3_15_gap1_half hg h0 t
  have s4 := b4.eval u0 w0
  rw [← e] at s4
  generalize bern3 0 (40 * g) (30 * g + 10) 0 (2 * t + 2) (-g - 2 * t) = B at *
  generalize cubic c1 c2 c3 t = p at *
  refine nonneg_of_mul (c := 60) (nat_pos 59) ?_
  exact le_shift [p, B] (add_nonneg (add_nonneg s s) s4)

/-- Gap `[-phi/2, -1/2]` via the nodes `(-phi/2, -1/2, 1)`. -/
theorem deg3_15_gap2_dual {g h : K} (hg : g * g = g + 1) (hh : 2 * h = 1) (c1 c2 c3 t : K) :
    90 * cubic c1 c2 c3 t + bern3 0 (45 * g + 15) (45 * g) 0 (2 * t + g) (-1 - 2 * t) =
        bern3 (90 * g + 45) (57 * g + 24) (27 * g + 9) 0 (2 * t + g) (-1 - 2 * t) * (2 * cubic c1 c2 c3 (-(g * h))) +
        bern3 0 (50 * g + 25) (80 * g + 35) (90 * g + 45) (2 * t + g) (-1 - 2 * t) * (2 * cubic c1 c2 c3 (-h)) +
        bern3 0 (11 * g + 7) (11 * g + 2) 0 (2 * t + g) (-1 - 2 * t) * (cubic c1 c2 c3 1) := by
  rw [cubic_x1 hg hh, cubic_mh hh, cubic_one]
  have i0 : Rf [g, t, c1, c2, c3] _ (bern3 (90 * g + 45) (57 * g + 24) (27 * g + 9) 0 (2 * t + g) (-1 - 2 * t)) := inferInstance
  have i1 : Rf [g, t, c1, c2, c3] _ (bern3 0 (50 * g + 25) (80 * g + 35) (90 * g + 45) (2 * t + g) (-1 - 2 * t)) := inferInstance
  have i2 : Rf [g, t, c1, c2, c3] _ (bern3 0 (11 * g + 7) (11 * g + 2) 0 (2 * t + g) (-1 - 2 * t)) := inferInstance
  exact lcx1 [g, t, c1, c2, c3]
    (-162*X 2*X 0^2*X 1 + 9*X 2*X 0^2 + 36*X 2*X 0*X 1^2 + 270*X 2*X 0*X 1 - 9*X 2*X 0 - 36*X 2*X 1^2 - 198*X 2*X 1 + 162*X 3*X 0^2*X 1 + 171*X 3*X 0^2 - 36*X 3*X 0*X 1^2 - 180*X 3*X 0*X 1 - 216*X 3*X 0 - 144*X 3*X 1^2 + 18*X 3*X 1 + 135*X 3 + 162*X 4*X 0^2*X 1 - 99*X 4*X 0^2 - 36*X 4*X 0*X 1^2 - 360*X 4*X 0*X 1 + 99*X 4*X 0 + 576*X 4*X 1^2 + 738*X 4*X 1 + 45*X 4 - 180*X 0^2 + 270*X 0 - 180) hg

/-- The three dual multipliers have nonnegative Bernstein coefficients on the gap. -/
theorem deg3_15_gap2_coeffs {g : K} (h0 : 0 < g) :
    BernNonneg (K := K) (90 * g + 45) (57 * g + 24) (27 * g + 9) 0 ∧
    BernNonneg (K := K) 0 (50 * g + 25) (80 * g + 35) (90 * g + 45) ∧
    BernNonneg (K := K) 0 (11 * g + 7) (11 * g + 2) 0 :=
  ⟨⟨(le_of_lt (add_pos (mul_pos (nat_pos 89) h0) (nat_nonneg 45))), (le_of_lt (add_pos (mul_pos (nat_pos 56) h0) (nat_nonneg 24))), (le_of_lt (add_pos (mul_pos (nat_pos 26) h0) (nat_nonneg 9))), (nat_nonneg 0)⟩,
    ⟨(nat_nonneg 0), (le_of_lt (add_pos (mul_pos (nat_pos 49) h0) (nat_nonneg 25))), (le_of_lt (add_pos (mul_pos (nat_pos 79) h0) (nat_nonneg 35))), (le_of_lt (add_pos (mul_pos (nat_pos 89) h0) (nat_nonneg 45)))⟩,
    ⟨(nat_nonneg 0), (le_of_lt (add_pos (mul_pos (nat_pos 10) h0) (nat_nonneg 7))), (le_of_lt (add_pos (mul_pos (nat_pos 10) h0) (nat_nonneg 2))), (nat_nonneg 0)⟩⟩

/-- `2 * depth ≤ 1`: the complement of the doubled depth has nonnegative Bernstein coefficients. -/
theorem deg3_15_gap2_half {g : K} (hg : g * g = g + 1) (h0 : 0 < g) (t : K) :
    90 - 2 * (bern3 0 (45 * g + 15) (45 * g) 0 (2 * t + g) (-1 - 2 * t)) =
        bern3 (180 * g + 90) (90 * g + 60) (90 * g + 90) (180 * g + 90) (2 * t + g) (-1 - 2 * t) ∧
    BernNonneg (K := K) (180 * g + 90) (90 * g + 60) (90 * g + 90) (180 * g + 90) :=
  ⟨lcx1 [g, t] (-180*X 0^2 + 270*X 0 - 180) hg,
    ⟨(le_of_lt (add_pos (mul_pos (nat_pos 179) h0) (nat_nonneg 90))), (le_of_lt (add_pos (mul_pos (nat_pos 89) h0) (nat_nonneg 60))), (le_of_lt (add_pos (mul_pos (nat_pos 89) h0) (nat_nonneg 90))), (le_of_lt (add_pos (mul_pos (nat_pos 179) h0) (nat_nonneg 90)))⟩⟩

/-- Depth at most `1/2` on this gap. -/
theorem deg3_15_gap2 {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1)
    {c1 c2 c3 t : K} (p1 : 0 ≤ cubic c1 c2 c3 (-(g * h))) (p2 : 0 ≤ cubic c1 c2 c3 (-h)) (p3 : 0 ≤ cubic c1 c2 c3 1)
    (k1 : (-(g * h)) ≤ t) (k2 : t ≤ (-h)) :
    0 ≤ 2 * cubic c1 c2 c3 t + 1 := by
  have u0 : 0 ≤ (2 * t + g) := by
    have k := sub_nonneg k1
    exact le_lcx1 [g, h, t] (-X 0) hh (add_nonneg k k)
  have w0 : 0 ≤ (-1 - 2 * t) := by
    have k := sub_nonneg k2
    exact le_lcx1 [h, t] (1) hh (add_nonneg k k)
  obtain ⟨b1, b2, b3⟩ := deg3_15_gap2_coeffs (K := K) h0
  have s := add_nonneg (add_nonneg (mul_nonneg (b1.eval u0 w0) (mul_nonneg (le_of_lt two_pos) p1))
    (mul_nonneg (b2.eval u0 w0) (mul_nonneg (le_of_lt two_pos) p2))) (mul_nonneg (b3.eval u0 w0) p3)
  rw [← deg3_15_gap2_dual hg hh] at s
  obtain ⟨e, b4⟩ := deg3_15_gap2_half hg h0 t
  have s4 := b4.eval u0 w0
  rw [← e] at s4
  generalize bern3 0 (45 * g + 15) (45 * g) 0 (2 * t + g) (-1 - 2 * t) = B at *
  generalize cubic c1 c2 c3 t = p at *
  refine nonneg_of_mul (c := 90) (nat_pos 89) ?_
  exact le_shift [p, B] (add_nonneg (add_nonneg s s) s4)

/-- Gap `[-1/2, 0]` via the nodes `(-1/2, 0, 1)`. -/
theorem deg3_15_gap3_dual {h : K} (hh : 2 * h = 1) (c1 c2 c3 t : K) :
    18 * cubic c1 c2 c3 t + bern3 0 9 6 0 (2 * t + 1) (-(2 * t)) =
        bern3 9 8 4 0 (2 * t + 1) (-(2 * t)) * (2 * cubic c1 c2 c3 (-h)) +
        bern3 0 9 15 18 (2 * t + 1) (-(2 * t)) * (cubic c1 c2 c3 0) +
        bern3 0 2 1 0 (2 * t + 1) (-(2 * t)) * (cubic c1 c2 c3 1) := by
  rw [cubic_mh hh, cubic_zero, cubic_one]
  have i0 : Rf [t, c1, c2, c3] _ (bern3 9 8 4 0 (2 * t + 1) (-(2 * t))) := inferInstance
  have i1 : Rf [t, c1, c2, c3] _ (bern3 0 9 15 18 (2 * t + 1) (-(2 * t))) := inferInstance
  have i2 : Rf [t, c1, c2, c3] _ (bern3 0 2 1 0 (2 * t + 1) (-(2 * t))) := inferInstance
  exact ring_eq [t, c1, c2, c3]

/-- The three dual multipliers have nonnegative Bernstein coefficients on the gap. -/
theorem deg3_15_gap3_coeffs  :
    BernNonneg (K := K) 9 8 4 0 ∧
    BernNonneg (K := K) 0 9 15 18 ∧
    BernNonneg (K := K) 0 2 1 0 :=
  ⟨⟨(nat_nonneg 9), (nat_nonneg 8), (nat_nonneg 4), (nat_nonneg 0)⟩,
    ⟨(nat_nonneg 0), (nat_nonneg 9), (nat_nonneg 15), (nat_nonneg 18)⟩,
    ⟨(nat_nonneg 0), (nat_nonneg 2), (nat_nonneg 1), (nat_nonneg 0)⟩⟩

/-- `2 * depth ≤ 1`: the complement of the doubled depth has nonnegative Bernstein coefficients. -/
theorem deg3_15_gap3_half  (t : K) :
    18 - 2 * (bern3 0 9 6 0 (2 * t + 1) (-(2 * t))) =
        bern3 18 0 6 18 (2 * t + 1) (-(2 * t)) ∧
    BernNonneg (K := K) 18 0 6 18 :=
  ⟨ring_eq [t],
    ⟨(nat_nonneg 18), (nat_nonneg 0), (nat_nonneg 6), (nat_nonneg 18)⟩⟩

/-- Depth at most `1/2` on this gap. -/
theorem deg3_15_gap3 {h : K} (hh : 2 * h = 1)
    {c1 c2 c3 t : K} (p1 : 0 ≤ cubic c1 c2 c3 (-h)) (p2 : 0 ≤ cubic c1 c2 c3 0) (p3 : 0 ≤ cubic c1 c2 c3 1)
    (k1 : (-h) ≤ t) (k2 : t ≤ 0) :
    0 ≤ 2 * cubic c1 c2 c3 t + 1 := by
  have u0 : 0 ≤ (2 * t + 1) := by
    have k := sub_nonneg k1
    exact le_lcx1 [h, t] (-1) hh (add_nonneg k k)
  have w0 : 0 ≤ (-(2 * t)) := by
    have k := sub_nonneg k2
    exact le_shift [t] (add_nonneg k k)
  obtain ⟨b1, b2, b3⟩ := deg3_15_gap3_coeffs (K := K) 
  have s := add_nonneg (add_nonneg (mul_nonneg (b1.eval u0 w0) (mul_nonneg (le_of_lt two_pos) p1))
    (mul_nonneg (b2.eval u0 w0) p2)) (mul_nonneg (b3.eval u0 w0) p3)
  rw [← deg3_15_gap3_dual hh] at s
  obtain ⟨e, b4⟩ := deg3_15_gap3_half  t
  have s4 := b4.eval u0 w0
  rw [← e] at s4
  generalize bern3 0 9 6 0 (2 * t + 1) (-(2 * t)) = B at *
  generalize cubic c1 c2 c3 t = p at *
  refine nonneg_of_mul (c := 18) (nat_pos 17) ?_
  exact le_shift [p, B] (add_nonneg (add_nonneg s s) s4)

/-- Gap `[0, 1/(2 phi)]` via the nodes `(-1, 0, 1/(2 phi))`. -/
theorem deg3_15_gap4_dual {g h : K} (hg : g * g = g + 1) (hh : 2 * h = 1) (c1 c2 c3 t : K) :
    30 * cubic c1 c2 c3 t + bern3 0 (6 * g + 2) (7 * g + 4) 0 (2 * t) (g - 1 - 2 * t) =
        bern3 0 (3 - 1 * g) (6 - 2 * g) 0 (2 * t) (g - 1 - 2 * t) * (cubic c1 c2 c3 (-1)) +
        bern3 (60 * g + 30) (43 * g + 21) (21 * g + 12) 0 (2 * t) (g - 1 - 2 * t) * (cubic c1 c2 c3 0) +
        bern3 0 (12 * g + 4) (24 * g + 8) (30 * g + 15) (2 * t) (g - 1 - 2 * t) * (2 * cubic c1 c2 c3 ((g - 1) * h)) := by
  rw [cubic_m1, cubic_zero, cubic_x4 hg hh]
  have i0 : Rf [g, t, c1, c2, c3] _ (bern3 0 (3 - 1 * g) (6 - 2 * g) 0 (2 * t) (g - 1 - 2 * t)) := inferInstance
  have i1 : Rf [g, t, c1, c2, c3] _ (bern3 (60 * g + 30) (43 * g + 21) (21 * g + 12) 0 (2 * t) (g - 1 - 2 * t)) := inferInstance
  have i2 : Rf [g, t, c1, c2, c3] _ (bern3 0 (12 * g + 4) (24 * g + 8) (30 * g + 15) (2 * t) (g - 1 - 2 * t)) := inferInstance
  exact lcx1 [g, t, c1, c2, c3]
    (-72*X 2*X 0^2*X 1 + 114*X 2*X 0*X 1 + 48*X 2*X 1^3 - 72*X 2*X 1 + 72*X 3*X 0^2*X 1 + 60*X 3*X 0^2 - 144*X 3*X 0*X 1 - 90*X 3*X 0 - 48*X 3*X 1^3 - 60*X 3*X 1^2 + 72*X 3*X 1 + 60*X 3 + 72*X 4*X 0^2*X 1 - 54*X 4*X 0*X 1 - 48*X 4*X 1^3 + 72*X 4*X 1 - 60*X 0^2 + 90*X 0 - 60) hg

/-- The three dual multipliers have nonnegative Bernstein coefficients on the gap. -/
theorem deg3_15_gap4_coeffs {g : K} (hg : g * g = g + 1) (h0 : 0 < g) :
    BernNonneg (K := K) 0 (3 - 1 * g) (6 - 2 * g) 0 ∧
    BernNonneg (K := K) (60 * g + 30) (43 * g + 21) (21 * g + 12) 0 ∧
    BernNonneg (K := K) 0 (12 * g + 4) (24 * g + 8) (30 * g + 15) :=
  ⟨⟨(nat_nonneg 0), (le_of_lt (sub_pos (golden_lt_nat hg h0 1 3))), (le_of_lt (sub_pos (golden_lt_nat hg h0 2 6))), (nat_nonneg 0)⟩,
    ⟨(le_of_lt (add_pos (mul_pos (nat_pos 59) h0) (nat_nonneg 30))), (le_of_lt (add_pos (mul_pos (nat_pos 42) h0) (nat_nonneg 21))), (le_of_lt (add_pos (mul_pos (nat_pos 20) h0) (nat_nonneg 12))), (nat_nonneg 0)⟩,
    ⟨(nat_nonneg 0), (le_of_lt (add_pos (mul_pos (nat_pos 11) h0) (nat_nonneg 4))), (le_of_lt (add_pos (mul_pos (nat_pos 23) h0) (nat_nonneg 8))), (le_of_lt (add_pos (mul_pos (nat_pos 29) h0) (nat_nonneg 15)))⟩⟩

/-- `2 * depth ≤ 1`: the complement of the doubled depth has nonnegative Bernstein coefficients. -/
theorem deg3_15_gap4_half {g : K} (hg : g * g = g + 1) (h0 : 0 < g) (t : K) :
    30 - 2 * (bern3 0 (6 * g + 2) (7 * g + 4) 0 (2 * t) (g - 1 - 2 * t)) =
        bern3 (60 * g + 30) (48 * g + 26) (46 * g + 22) (60 * g + 30) (2 * t) (g - 1 - 2 * t) ∧
    BernNonneg (K := K) (60 * g + 30) (48 * g + 26) (46 * g + 22) (60 * g + 30) :=
  ⟨lcx1 [g, t] (-60*X 0^2 + 90*X 0 - 60) hg,
    ⟨(le_of_lt (add_pos (mul_pos (nat_pos 59) h0) (nat_nonneg 30))), (le_of_lt (add_pos (mul_pos (nat_pos 47) h0) (nat_nonneg 26))), (le_of_lt (add_pos (mul_pos (nat_pos 45) h0) (nat_nonneg 22))), (le_of_lt (add_pos (mul_pos (nat_pos 59) h0) (nat_nonneg 30)))⟩⟩

/-- Depth at most `1/2` on this gap. -/
theorem deg3_15_gap4 {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1)
    {c1 c2 c3 t : K} (p1 : 0 ≤ cubic c1 c2 c3 (-1)) (p2 : 0 ≤ cubic c1 c2 c3 0) (p3 : 0 ≤ cubic c1 c2 c3 ((g - 1) * h))
    (k1 : 0 ≤ t) (k2 : t ≤ ((g - 1) * h)) :
    0 ≤ 2 * cubic c1 c2 c3 t + 1 := by
  have u0 : 0 ≤ (2 * t) := by
    have k := sub_nonneg k1
    exact le_shift [t] (add_nonneg k k)
  have w0 : 0 ≤ (g - 1 - 2 * t) := by
    have k := sub_nonneg k2
    exact le_lcx1 [g, h, t] (1 - X 0) hh (add_nonneg k k)
  obtain ⟨b1, b2, b3⟩ := deg3_15_gap4_coeffs (K := K) hg h0
  have s := add_nonneg (add_nonneg (mul_nonneg (b1.eval u0 w0) p1)
    (mul_nonneg (b2.eval u0 w0) p2)) (mul_nonneg (b3.eval u0 w0) (mul_nonneg (le_of_lt two_pos) p3))
  rw [← deg3_15_gap4_dual hg hh] at s
  obtain ⟨e, b4⟩ := deg3_15_gap4_half hg h0 t
  have s4 := b4.eval u0 w0
  rw [← e] at s4
  generalize bern3 0 (6 * g + 2) (7 * g + 4) 0 (2 * t) (g - 1 - 2 * t) = B at *
  generalize cubic c1 c2 c3 t = p at *
  refine nonneg_of_mul (c := 30) (nat_pos 29) ?_
  exact le_shift [p, B] (add_nonneg (add_nonneg s s) s4)

/-- Dominant gap `[1/(2 phi), 1]` via the nodes `(-1, 1/(2 phi), 1)`. -/
theorem deg3_15_dominant_dual {g h : K} (hg : g * g = g + 1) (hh : 2 * h = 1) (c1 c2 c3 t : K) :
    300 * (cubic c1 c2 c3 t - p_star_15 g t) =
        bern3 0 (25 * g) (25 * g + 25) 0 (2 * t - (g - 1)) (2 - 2 * t) * (cubic c1 c2 c3 (-1)) +
        bern3 (24 * g + 18) (36 * g + 32) (48 * g + 16) 0 (2 * t - (g - 1)) (2 - 2 * t) * (2 * cubic c1 c2 c3 ((g - 1) * h)) +
        bern3 0 (21 * g + 12) (47 * g + 19) (48 * g + 36) (2 * t - (g - 1)) (2 - 2 * t) * (cubic c1 c2 c3 1) := by
  rw [cubic_m1, cubic_x4 hg hh, cubic_one]
  have i0 : Rf [g, t, c1, c2, c3] _ (bern3 0 (25 * g) (25 * g + 25) 0 (2 * t - (g - 1)) (2 - 2 * t)) := inferInstance
  have i1 : Rf [g, t, c1, c2, c3] _ (bern3 (24 * g + 18) (36 * g + 32) (48 * g + 16) 0 (2 * t - (g - 1)) (2 - 2 * t)) := inferInstance
  have i2 : Rf [g, t, c1, c2, c3] _ (bern3 0 (21 * g + 12) (47 * g + 19) (48 * g + 36) (2 * t - (g - 1)) (2 - 2 * t)) := inferInstance
  exact lcx1 [g, t, c1, c2, c3]
    (288*X 2*X 0^2*X 1 - 240*X 2*X 0^2 - 720*X 2*X 0*X 1^2 - 348*X 2*X 0*X 1 + 720*X 2*X 0 + 480*X 2*X 1^3 + 720*X 2*X 1^2 - 48*X 2*X 1 - 480*X 2 - 288*X 3*X 0^2*X 1 + 336*X 3*X 0^2 + 720*X 3*X 0*X 1^2 + 48*X 3*X 0*X 1 - 1116*X 3*X 0 - 480*X 3*X 1^3 - 600*X 3*X 1^2 + 1008*X 3*X 1 + 744*X 3 - 288*X 4*X 0^2*X 1 + 336*X 4*X 0^2 + 720*X 4*X 0*X 1^2 - 252*X 4*X 0*X 1 - 816*X 4*X 0 - 480*X 4*X 1^3 + 1008*X 4*X 1 + 144*X 4 + 48*X 0^2 + 720*X 0*X 1 - 1068*X 0 - 2040*X 1^2 + 720*X 1 + 1992) hg

/-- The three dual multipliers have nonnegative Bernstein coefficients on the gap. -/
theorem deg3_15_dominant_coeffs {g : K} (h0 : 0 < g) :
    BernNonneg (K := K) 0 (25 * g) (25 * g + 25) 0 ∧
    BernNonneg (K := K) (24 * g + 18) (36 * g + 32) (48 * g + 16) 0 ∧
    BernNonneg (K := K) 0 (21 * g + 12) (47 * g + 19) (48 * g + 36) :=
  ⟨⟨(nat_nonneg 0), (le_of_lt (mul_pos (nat_pos 24) h0)), (le_of_lt (add_pos (mul_pos (nat_pos 24) h0) (nat_nonneg 25))), (nat_nonneg 0)⟩,
    ⟨(le_of_lt (add_pos (mul_pos (nat_pos 23) h0) (nat_nonneg 18))), (le_of_lt (add_pos (mul_pos (nat_pos 35) h0) (nat_nonneg 32))), (le_of_lt (add_pos (mul_pos (nat_pos 47) h0) (nat_nonneg 16))), (nat_nonneg 0)⟩,
    ⟨(nat_nonneg 0), (le_of_lt (add_pos (mul_pos (nat_pos 20) h0) (nat_nonneg 12))), (le_of_lt (add_pos (mul_pos (nat_pos 46) h0) (nat_nonneg 19))), (le_of_lt (add_pos (mul_pos (nat_pos 47) h0) (nat_nonneg 36)))⟩⟩

/-- Exact pointwise dominance by the extremal cubic on this gap. -/
theorem deg3_15_dominant_pointwise {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1)
    {c1 c2 c3 t : K} (p1 : 0 ≤ cubic c1 c2 c3 (-1)) (p2 : 0 ≤ cubic c1 c2 c3 ((g - 1) * h)) (p3 : 0 ≤ cubic c1 c2 c3 1)
    (k1 : ((g - 1) * h) ≤ t) (k2 : t ≤ 1) :
    p_star_15 g t ≤ cubic c1 c2 c3 t := by
  have u0 : 0 ≤ (2 * t - (g - 1)) := by
    have k := sub_nonneg k1
    exact le_lcx1 [g, h, t] (X 0 - 1) hh (add_nonneg k k)
  have w0 : 0 ≤ (2 - 2 * t) := by
    have k := sub_nonneg k2
    exact le_shift [t] (add_nonneg k k)
  obtain ⟨b1, b2, b3⟩ := deg3_15_dominant_coeffs (K := K) h0
  have s := add_nonneg (add_nonneg (mul_nonneg (b1.eval u0 w0) p1)
    (mul_nonneg (b2.eval u0 w0) (mul_nonneg (le_of_lt two_pos) p2))) (mul_nonneg (b3.eval u0 w0) p3)
  rw [← deg3_15_dominant_dual hg hh] at s
  exact le_of_sub (nonneg_of_mul (c := 300) (nat_pos 299) s)

/-! ### The dominant gap of `{4, 5}` -/

/-- Dominant gap `[-phi/2, 0]` of `{4, 5}` via the nodes `(-phi/2, 0, 1)`. -/
theorem deg3_45_dominant_dual {g h : K} (hg : g * g = g + 1) (hh : 2 * h = 1) (c1 c2 c3 t : K) :
    30 * (cubic c1 c2 c3 t - p_star_45 g t) =
        bern3 (30 * g - 45) (24 * g - 32) (12 * g - 16) 0 (2 * t + g) (-(2 * t)) * (2 * cubic c1 c2 c3 (-(g * h))) +
        bern3 0 (25 * g - 25) (45 * g - 60) (60 * g - 90) (2 * t + g) (-(2 * t)) * (cubic c1 c2 c3 0) +
        bern3 0 (2 * g + 4) (1 * g + 2) 0 (2 * t + g) (-(2 * t)) * (cubic c1 c2 c3 1) := by
  rw [cubic_x1 hg hh, cubic_zero, cubic_one]
  have i0 : Rf [g, t, c1, c2, c3] _ (bern3 (30 * g - 45) (24 * g - 32) (12 * g - 16) 0 (2 * t + g) (-(2 * t))) := inferInstance
  have i1 : Rf [g, t, c1, c2, c3] _ (bern3 0 (25 * g - 25) (45 * g - 60) (60 * g - 90) (2 * t + g) (-(2 * t))) := inferInstance
  have i2 : Rf [g, t, c1, c2, c3] _ (bern3 0 (2 * g + 4) (1 * g + 2) 0 (2 * t + g) (-(2 * t))) := inferInstance
  exact lcx1 [g, t, c1, c2, c3]
    (-72*X 2*X 0^2*X 1 + 30*X 2*X 0*X 1 + 48*X 2*X 1^3 - 30*X 2*X 1 + 72*X 3*X 0^2*X 1 + 60*X 3*X 0^2 - 30*X 3*X 0 - 48*X 3*X 1^3 - 60*X 3*X 1^2 + 30*X 3 + 72*X 4*X 0^2*X 1 - 90*X 4*X 0*X 1 - 48*X 4*X 1^3 + 90*X 4*X 1 - 60*X 0^2 + 60*X 0*X 1^2 + 30*X 0 + 120*X 1^3 - 30) hg

/-- The three dual multipliers have nonnegative Bernstein coefficients on the gap. -/
theorem deg3_45_dominant_coeffs {g : K} (hg : g * g = g + 1) (h0 : 0 < g) :
    BernNonneg (K := K) (30 * g - 45) (24 * g - 32) (12 * g - 16) 0 ∧
    BernNonneg (K := K) 0 (25 * g - 25) (45 * g - 60) (60 * g - 90) ∧
    BernNonneg (K := K) 0 (2 * g + 4) (1 * g + 2) 0 :=
  ⟨⟨(le_of_lt (sub_pos (nat_lt_golden hg h0 30 45))), (le_of_lt (sub_pos (nat_lt_golden hg h0 24 32))), (le_of_lt (sub_pos (nat_lt_golden hg h0 12 16))), (nat_nonneg 0)⟩,
    ⟨(nat_nonneg 0), (le_of_lt (sub_pos (nat_lt_golden hg h0 25 25))), (le_of_lt (sub_pos (nat_lt_golden hg h0 45 60))), (le_of_lt (sub_pos (nat_lt_golden hg h0 60 90)))⟩,
    ⟨(nat_nonneg 0), (le_of_lt (add_pos (mul_pos (nat_pos 1) h0) (nat_nonneg 4))), (le_of_lt (add_pos (mul_pos (nat_pos 0) h0) (nat_nonneg 2))), (nat_nonneg 0)⟩⟩

/-- Exact pointwise dominance by the extremal cubic on this gap. -/
theorem deg3_45_dominant_pointwise {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1)
    {c1 c2 c3 t : K} (p1 : 0 ≤ cubic c1 c2 c3 (-(g * h))) (p2 : 0 ≤ cubic c1 c2 c3 0) (p3 : 0 ≤ cubic c1 c2 c3 1)
    (k1 : (-(g * h)) ≤ t) (k2 : t ≤ 0) :
    p_star_45 g t ≤ cubic c1 c2 c3 t := by
  have u0 : 0 ≤ (2 * t + g) := by
    have k := sub_nonneg k1
    exact le_lcx1 [g, h, t] (-X 0) hh (add_nonneg k k)
  have w0 : 0 ≤ (-(2 * t)) := by
    have k := sub_nonneg k2
    exact le_shift [t] (add_nonneg k k)
  obtain ⟨b1, b2, b3⟩ := deg3_45_dominant_coeffs (K := K) hg h0
  have s := add_nonneg (add_nonneg (mul_nonneg (b1.eval u0 w0) (mul_nonneg (le_of_lt two_pos) p1))
    (mul_nonneg (b2.eval u0 w0) p2)) (mul_nonneg (b3.eval u0 w0) p3)
  rw [← deg3_45_dominant_dual hg hh] at s
  exact le_of_sub (nonneg_of_mul (c := 30) (nat_pos 29) s)

/-! ### Extremal cubics on their screens -/

/-- `p*_15` passes all six nodes of `{1, ..., 5}`. -/
theorem deg3_15_extremal_feasible {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    (∀ t : K, cosPolyEval [-g, -1, g] t = p_star_15 g t) ∧
    ∀ x, x ∈ [1, 0, -1, -h, (g - 1) * h, -(g * h)] → 0 ≤ cosPolyEval [-g, -1, g] x := by
  have hh0 := half_pos hh
  have e : ∀ t : K, cosPolyEval [-g, -1, g] t = p_star_15 g t := fun t => by
    rw [cubic_eq_cosPolyEval]; exact p_star_15_eq_cubic g t
  refine ⟨e, forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_nil))))))⟩
  · rw [e]; exact le_lcx2 [g, h] (0) (0) hg hh
          (le_refl 0)
  · rw [e]; exact le_lcx2 [g, h] (0) (0) hg hh
          (le_of_lt (nat_pos 1))
  · rw [e]; exact le_lcx2 [g, h] (0) (0) hg hh
          (le_refl 0)
  · rw [e]; exact le_lcx2 [g, h] (0) (-8*X 0*X 1^2 - 4*X 0*X 1 - 6*X 1^2 - 4*X 1 - 2) hg hh
          (mul_nonneg (le_of_lt (pow_pos hh0 3)) (le_of_lt (add_pos (mul_pos (nat_pos 11) h0) (nat_nonneg 12))))
  · rw [e]; exact le_lcx2 [g, h] (4*X 0^2*X 1^3 - 8*X 0*X 1^3 - 12*X 1^3) (10*X 0^2*X 1^2 + 4*X 0^2*X 1 - 12*X 0*X 1^2 - 4*X 0*X 1 - 6*X 1^2 - 4*X 1 - 2) hg hh
          (le_refl 0)
  · rw [e]; exact le_lcx2 [g, h] (-4*X 0^2*X 1^3 - 4*X 0*X 1^3 + 4*X 1^3) (-6*X 0^2*X 1^2 - 4*X 0^2*X 1 - 8*X 1^2 - 4*X 1 - 2) hg hh
          (mul_nonneg (le_of_lt (pow_pos hh0 3)) (le_of_lt (nat_pos 19)))

/-- `p*_45` passes all five nodes of `{4, 5}`. -/
theorem deg3_45_extremal_feasible {g h : K} (hg : g * g = g + 1) (hh : 2 * h = 1) :
    (∀ t : K, cosPolyEval [g - 1, 1, -(g ^ 2)] t = p_star_45 g t) ∧
    ∀ x, x ∈ [1, 0, -1, (g - 1) * h, -(g * h)] → 0 ≤ cosPolyEval [g - 1, 1, -(g ^ 2)] x := by
  have hh0 := half_pos hh
  have e : ∀ t : K, cosPolyEval [g - 1, 1, -(g ^ 2)] t = p_star_45 g t := fun t => by
    rw [cubic_eq_cosPolyEval]; exact p_star_45_eq_cubic hg t
  refine ⟨e, forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_nil)))))⟩
  · rw [e]; exact le_lcx2 [g, h] (0) (0) hg hh
          (le_refl 0)
  · rw [e]; exact le_lcx2 [g, h] (0) (0) hg hh
          (le_refl 0)
  · rw [e]; exact le_lcx2 [g, h] (4 - 4*X 0) (0) hg hh
          (le_of_lt (nat_pos 3))
  · rw [e]; exact le_lcx2 [g, h] (-8*X 0^3*X 1^3 + 28*X 0^2*X 1^3 - 20*X 0*X 1^3 + 20*X 1^3) (2*X 0^5*X 1^2 - 12*X 0^4*X 1^2 - 2*X 0^4*X 1 + 14*X 0^3*X 1^2 + 2*X 0^3*X 1 - 4*X 0^2*X 1^2) hg hh
          (mul_nonneg (le_of_lt (pow_pos hh0 3)) (le_of_lt (nat_pos 19)))
  · rw [e]; exact le_lcx2 [g, h] (0) (2*X 0^5*X 1^2 + 2*X 0^4*X 1) hg hh
          (le_refl 0)

/-- `p*_45` fails period `3`: `p*_45(-1/2) = -(3/2) phi < 0`. -/
theorem deg3_45_fails_period3 {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    2 * p_star_45 g (-h) = -(3 * g) ∧ p_star_45 g (-h) < 0 := by
  have e : 2 * p_star_45 g (-h) = -(3 * g) := lcx2 [g, h] (-3*X 0) (-2*X 0^3*X 1 - 3*X 0^3 + 4*X 0^2*X 1^2 + 6*X 0^2*X 1 + 3*X 0^2) hg hh
  refine ⟨e, ?_⟩
  have h1 : 0 < 2 * -(p_star_45 g (-h)) := by
    generalize p_star_45 g (-h) = p at *
    exact lt_lcx1 [g, p] (-1) e (mul_pos (nat_pos 2) h0)
  generalize p_star_45 g (-h) = p at *
  exact lt_shift [p] (pos_of_mul two_pos h1)

/-- `(phi - 1) / 2 = 1 / (2 phi)` and `(2 - phi) / 2 = 1 / (2 phi^2)`, in cleared form. -/
theorem golden_node_inverses {g h : K} (hg : g * g = g + 1) (hh : 2 * h = 1) :
    2 * g * ((g - 1) * h) = 1 ∧ 2 * g ^ 2 * ((2 - g) * h) = 1 :=
  ⟨lcx2 [g, h] (1) (X 0^2 - X 0) hg hh,
   lcx2 [g, h] (1 - X 0) (-X 0^3 + 2*X 0^2) hg hh⟩

/-! ### Exact algebraic minima -/

/-- Ten-digit bracket of `r_1 = sqrt (1 + 12 phi^2)`. -/
theorem root15_bracket {g : K} (hg : g * g = g + 1) (h0 : 0 < g) {r : K} (hr0 : 0 < r)
    (hr : r ^ 2 = 1 + 12 * g ^ 2) : nat 56935408899 < nat 10000000000 * r ∧ nat 10000000000 * r < nat 56935408900 := by
  constructor
  · refine lt_of_sq_lt (le_of_lt (mul_pos (nat_pos 9999999999) hr0)) ?_
    exact lt_lcx2 [g, r] (100000000000000000000) (1200000000000000000000) hr hg
      (sub_pos (nat_lt_golden hg h0 1200000000000000000000 1941640786496328392201))
  · refine lt_of_sq_lt (nat_nonneg _) ?_
    exact lt_lcx2 [g, r] (-100000000000000000000) (-1200000000000000000000) hr hg
      (sub_pos (golden_lt_nat hg h0 1200000000000000000000 1941640786610199210000))

/-- Ten-digit bracket of `r_2 = sqrt (1 + 6 phi^5)`. -/
theorem root45_bracket {g : K} (hg : g * g = g + 1) (h0 : 0 < g) {r : K} (hr0 : 0 < r)
    (hr : r ^ 2 = 1 + 6 * g ^ 5) : nat 82183343605 < nat 10000000000 * r ∧ nat 10000000000 * r < nat 82183343606 := by
  constructor
  · refine lt_of_sq_lt (le_of_lt (mul_pos (nat_pos 9999999999) hr0)) ?_
    exact lt_lcx2 [g, r] (100000000000000000000) (600000000000000000000*X 0^3 + 600000000000000000000*X 0^2 + 1200000000000000000000*X 0 + 1800000000000000000000) hr hg
      (sub_pos (nat_lt_golden hg h0 3000000000000000000000 4854101966097494396025))
  · refine lt_of_sq_lt (nat_nonneg _) ?_
    exact lt_lcx2 [g, r] (-100000000000000000000) (-600000000000000000000*X 0^3 - 600000000000000000000*X 0^2 - 1200000000000000000000*X 0 - 1800000000000000000000) hr hg
      (sub_pos (golden_lt_nat hg h0 3000000000000000000000 4854101966261861083236))

theorem critical15 {g r T : K} (h0 : 0 < g) (hr : r ^ 2 = 1 + 12 * g ^ 2)
    (hT : 6 * g * T = 1 + r) : 3 * g * T ^ 2 = T + g := by
  refine mul_cancel (a := 12 * g) (ne_of_gt (mul_pos (nat_pos 11) h0)) ?_
  exact lcx2 [g, T, r] 1 (6 * X 0 * X 1 - 1 + X 2) hr hT

theorem critical45 {g r T : K} (h0 : 0 < g) (hr : r ^ 2 = 1 + 6 * g ^ 5)
    (hT : 6 * g ^ 2 * T = 1 - r) : 6 * g ^ 2 * T ^ 2 = 2 * T + g ^ 3 := by
  refine mul_cancel (a := 6 * g ^ 2) (ne_of_gt (mul_pos (nat_pos 5) (pow_pos h0 2))) ?_
  exact lcx2 [g, T, r] 1 (6 * X 0 ^ 2 * X 1 - 1 - X 2) hr hT

/-- Position of the critical point `t_15`: `0 < t_15 ≤ 1`. -/
theorem critical15_range {g : K} (hg : g * g = g + 1) (h0 : 0 < g) {r T : K} (hr0 : 0 < r) (hr : r ^ 2 = 1 + 12 * g ^ 2) (hT : 6 * g * T = 1 + r) :
    0 < T ∧ T ≤ 1 := by
  have c0 : 0 < 6 * g := mul_pos (nat_pos 5) h0
  obtain ⟨_, b⟩ := root15_bracket hg h0 hr0 hr
  constructor
  · refine pos_of_mul c0 ?_
    rw [hT]; exact add_pos zero_lt_one (le_of_lt hr0)
  · refine le_of_mul_le (c := nat 10000000000 * (6 * g)) (mul_pos (nat_pos 9999999999) c0) ?_
    exact le_lcx1 [g, r, T] (-(10000000000)) hT (add_nonneg (le_of_lt (sub_pos b))
      (le_of_lt (sub_pos (nat_lt_golden hg h0 60000000000 66935408900))))

/-- Position of the critical point `t_45`: `-1 ≤ t_45 < 0`. -/
theorem critical45_range {g : K} (hg : g * g = g + 1) (h0 : 0 < g) {r T : K} (hr0 : 0 < r) (hr : r ^ 2 = 1 + 6 * g ^ 5) (hT : 6 * g ^ 2 * T = 1 - r) :
    -1 ≤ T ∧ T < 0 := by
  have c0 : 0 < 6 * g ^ 2 := mul_pos (nat_pos 5) (pow_pos h0 2)
  obtain ⟨a, b⟩ := root45_bracket hg h0 hr0 hr
  constructor
  · refine le_of_mul_le (c := nat 10000000000 * (6 * g ^ 2)) (mul_pos (nat_pos 9999999999) c0) ?_
    exact le_lcx2 [g, r, T] (10000000000) (60000000000) hT hg (add_nonneg (le_of_lt (sub_pos b))
      (le_of_lt (sub_pos (nat_lt_golden hg h0 60000000000 12183343606))))
  · refine lt_of_mul_lt (c := nat 10000000000 * (6 * g ^ 2)) (mul_pos (nat_pos 9999999999) c0) ?_
    exact lt_lcx1 [g, r, T] (-(10000000000)) hT (add_pos (sub_pos a) (nat_nonneg 72183343605))

/-- Exact minimum of `p*_15` at `t_15 = (1 + r_1) / (6 phi)`, `r_1^2 = 1 + 12 phi^2`: the cubic
factorisation, minimality on `[1/(2 phi), 1]` (in fact on `[1/(2 phi), ∞)`), and the closed form.
Here `(g - 1) * h = 1 / (2 phi)`. -/
theorem deg3_15_exact_min {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {r T : K} (hr0 : 0 < r) (hr : r ^ 2 = 1 + 12 * g ^ 2) (hT : 6 * g * T = 1 + r) :
    (∀ t, p_star_15 g t - p_star_15 g T = 4 * g * (t - T) ^ 2 * (t + 2 * T - (g - 1) * h)) ∧
    (∀ t, (g - 1) * h ≤ t → p_star_15 g T ≤ p_star_15 g t) ∧
    27 * g ^ 2 * -(p_star_15 g T) = (1 + 12 * g ^ 2) * r - (36 * g ^ 2 - 1) := by
  have hq := critical15 h0 hr hT
  have e : ∀ t, p_star_15 g t - p_star_15 g T = 4 * g * (t - T) ^ 2 * (t + 2 * T - (g - 1) * h) :=
    fun t => lcx3 [g, h, t, T] (-4*X 3 + 4*X 2)
      (4*X 3^2*X 1 - 8*X 3*X 1*X 2 + 4*X 1*X 2^2) (2*X 3^2 - 4*X 3*X 2 + 2*X 2^2) hq hg hh
  refine ⟨e, fun t ht => ?_, ?_⟩
  · have hT0 := (critical15_range hg h0 hr0 hr hT).1
    refine le_of_sub ?_
    rw [e]
    have h1 : 0 ≤ t + 2 * T - (g - 1) * h :=
      le_shift [g, h, t, T] (add_nonneg (sub_nonneg ht) (add_nonneg (le_of_lt hT0) (le_of_lt hT0)))
    have h2 : 0 ≤ (t - T) ^ 2 := le_trans (sq_nonneg (t - T)) (le_of_eq (ring_eq [t, T]))
    exact mul_nonneg (mul_nonneg (le_of_lt (mul_pos (nat_pos 3) h0)) h2) h1
  · exact lcx2 [g, T, r] (12*X 0^2 + 1) (-36*X 1*X 0^2 + 6*X 0) hT hq

/-- Exact minimum of `p*_45` at `t_45 = (1 - r_2) / (6 phi^2)`, `r_2^2 = 1 + 6 phi^5`: the cubic
factorisation, minimality on `[-phi/2, 0]` (in fact on `(-∞, 0]`), and the closed form.
Here `(2 - g) * h = 1 / (2 phi^2)`. -/
theorem deg3_45_exact_min {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {r T : K} (hr0 : 0 < r) (hr : r ^ 2 = 1 + 6 * g ^ 5) (hT : 6 * g ^ 2 * T = 1 - r) :
    (∀ t, p_star_45 g t - p_star_45 g T = 4 * g ^ 2 * (t - T) ^ 2 * ((2 - g) * h - 2 * T - t)) ∧
    (∀ t, t ≤ 0 → p_star_45 g T ≤ p_star_45 g t) ∧
    27 * g ^ 4 * -(p_star_45 g T) = (1 + 6 * g ^ 5) * r - (1 + 9 * g ^ 5) := by
  have hq := critical45 h0 hr hT
  have hh0 := half_pos hh
  have e : ∀ t, p_star_45 g t - p_star_45 g T
      = 4 * g ^ 2 * (t - T) ^ 2 * ((2 - g) * h - 2 * T - t) :=
    fun t => lcx3 [g, h, t, T] (2*X 3 - 2*X 2)
      (4*X 3^2*X 0*X 1 + 2*X 3^2*X 0 - 4*X 3^2*X 1 - 2*X 3^2 - 8*X 3*X 0*X 1*X 2 + 8*X 3*X 1*X 2 + 4*X 0*X 1*X 2^2 - 2*X 0*X 2^2 - 4*X 1*X 2^2 + 2*X 2^2) (-2*X 3^2 + 4*X 3*X 2 - 2*X 2^2) hq hg hh
  refine ⟨e, fun t ht => ?_, ?_⟩
  · have hT0 := sub_nonneg (le_of_lt (critical45_range hg h0 hr0 hr hT).2)
    refine le_of_sub ?_
    rw [e]
    have h3 : 0 < (2 - g) * h := mul_pos
      (lt_shift [g] (sub_pos (golden_lt_nat hg h0 1 2))) hh0
    have h1 : 0 ≤ (2 - g) * h - 2 * T - t :=
      le_shift [g, h, t, T] (add_nonneg (le_of_lt h3)
        (add_nonneg (sub_nonneg ht) (add_nonneg hT0 hT0)))
    have h2 : 0 ≤ (t - T) ^ 2 := le_trans (sq_nonneg (t - T)) (le_of_eq (ring_eq [t, T]))
    exact mul_nonneg (mul_nonneg (le_of_lt (mul_pos (nat_pos 3) (pow_pos h0 2))) h2) h1
  · exact lcx3 [g, T, r] (-6*X 0^5 - 1) (18*X 1*X 0^4 + 9*X 0^5 - 18*X 0^4 + 6*X 0^2)
      (18*X 1*X 0^3 - 18*X 1*X 0^2 + 9*X 0^6 - 9*X 0^5) hT hq hg

/-- `1.2918220 < -p*_15(t_15) < 1.2918221`. -/
theorem deg3_15_bracket {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {r T : K} (hr0 : 0 < r) (hr : r ^ 2 = 1 + 12 * g ^ 2) (hT : 6 * g * T = 1 + r) :
    12918220 < 10000000 * -(p_star_15 g T) ∧ 10000000 * -(p_star_15 g T) < 12918221 := by
  obtain ⟨_, _, e⟩ := deg3_15_exact_min hg h0 hh hr0 hr hT
  obtain ⟨a, b⟩ := root15_bracket hg h0 hr0 hr
  generalize -(p_star_15 g T) = V at *
  have cp : 0 < nat 10000000000 * (27 * g ^ 2) := mul_pos (nat_pos 9999999999) (mul_pos (nat_pos 26) (pow_pos h0 _))
  have cn : 0 ≤ nat 120000000 * g + nat 130000000 := add_nonneg (mul_nonneg (nat_nonneg _) (le_of_lt h0)) (nat_nonneg _)
  constructor
  · refine lt_of_mul_lt cp ?_
    exact lt_lcx2 [g, r, V] (100000000000000000)
      (1200000000000000000*X 1 - 7087919400000000000) e hg
      (add_pos' (mul_nonneg cn (le_of_lt (sub_pos a))) (sub_pos (golden_lt_nat hg h0 255670332120000000 413683756870000000)))
  · refine lt_of_mul_lt cp ?_
    exact lt_lcx2 [g, r, V] (-100000000000000000)
      (7087919670000000000 - 1200000000000000000*X 1) e hg
      (add_pos' (mul_nonneg cn (le_of_lt (sub_pos b))) (sub_pos (nat_lt_golden hg h0 255670602000000000 413683487000000000)))

/-- `2.4546704 < -p*_45(t_45) < 2.4546705`. -/
theorem deg3_45_bracket {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {r T : K} (hr0 : 0 < r) (hr : r ^ 2 = 1 + 6 * g ^ 5) (hT : 6 * g ^ 2 * T = 1 - r) :
    24546704 < 10000000 * -(p_star_45 g T) ∧ 10000000 * -(p_star_45 g T) < 24546705 := by
  obtain ⟨_, _, e⟩ := deg3_45_exact_min hg h0 hh hr0 hr hT
  obtain ⟨a, b⟩ := root45_bracket hg h0 hr0 hr
  generalize -(p_star_45 g T) = V at *
  have cp : 0 < nat 10000000000 * (27 * g ^ 4) := mul_pos (nat_pos 9999999999) (mul_pos (nat_pos 26) (pow_pos h0 _))
  have cn : 0 ≤ nat 300000000 * g + nat 190000000 := add_nonneg (mul_nonneg (nat_nonneg _) (le_of_lt h0)) (nat_nonneg _)
  constructor
  · refine lt_of_mul_lt cp ?_
    exact lt_lcx2 [g, r, V] (100000000000000000)
      (600000000000000000*X 0^3*X 1 - 900000000000000000*X 0^3 + 600000000000000000*X 0^2*X 1 - 7527610080000000000*X 0^2 + 1200000000000000000*X 0*X 1 - 8427610080000000000*X 0 + 1800000000000000000*X 1 - 15955220160000000000) e hg
      (add_pos' (mul_nonneg cn (le_of_lt (sub_pos a))) (sub_pos (nat_lt_golden hg h0 272172841500000000 440384875050000000)))
  · refine lt_of_mul_lt cp ?_
    exact lt_lcx2 [g, r, V] (-100000000000000000)
      (-600000000000000000*X 0^3*X 1 + 900000000000000000*X 0^3 - 600000000000000000*X 0^2*X 1 + 7527610350000000000*X 0^2 - 1200000000000000000*X 0*X 1 + 8427610350000000000*X 0 - 1800000000000000000*X 1 + 15955220700000000000) e hg
      (add_pos' (mul_nonneg cn (le_of_lt (sub_pos b))) (sub_pos (golden_lt_nat hg h0 272172031800000000 440385414860000000)))

/-- `p*_15(69/100) < -12918/10000`. -/
theorem deg3_15_rational_point {g q : K} (hg : g * g = g + 1) (h0 : 0 < g) (hq : 100 * q = 69) :
    10000 * p_star_15 g q < -12918 := by
  refine lt_of_mul_lt (c := 25) (nat_pos 24) ?_
  exact lt_lcx2 [g, q] (0) (-10000*X 0*X 1^2 - 6900*X 0*X 1 + 5239*X 0 + 5000*X 1 + 3450) hg hq
    (sub_pos (nat_lt_golden hg h0 361491 584900))

/-- `p*_45(-46/100) < -24546/10000`. -/
theorem deg3_45_rational_point {g q : K} (hg : g * g = g + 1) (h0 : 0 < g) (hq : 100 * q = 46) :
    10000 * p_star_45 g (-q) < -24546 := by
  refine lt_of_mul_lt (c := 25) (nat_pos 24) ?_
  exact lt_lcx2 [g, q] (335800*X 0 + 26864) (5000*X 0^3*X 1 + 7300*X 0^3 - 10000*X 0^2*X 1^2 - 14600*X 0^2*X 1 - 6716*X 0^2) hg hq
    (sub_pos (nat_lt_golden hg h0 362664 586786))

/-- Root-free uniform bound `p*_15 ≥ -13/10` on the dominant gap. -/
theorem p_star_15_ge {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {t : K} (k1 : (g - 1) * h ≤ t) (k2 : t ≤ 1) :
    0 ≤ 10 * p_star_15 g t + 13 := by
  have u0 : 0 ≤ 2 * t - (g - 1) := by
    have k := sub_nonneg k1
    exact le_lcx1 [g, h, t] (X 0 - 1) hh (add_nonneg k k)
  have w0 : 0 ≤ 2 - 2 * t := by
    have k := sub_nonneg k2
    exact le_shift [t] (add_nonneg k k)
  refine nonneg_of_mul (c := 125000) (nat_pos 124999) ?_
  exact le_lcx1 [g, t] (2500000*X 1^2 - 3450000*X 1 + 877146) hg
    (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (nat_nonneg 5) (le_of_lt h0)) (sq_nonneg (100 * t - 69)))
        (add_nonneg (mul_nonneg (nat_nonneg 50) u0) (nat_nonneg 138)))
      (mul_nonneg (le_of_lt (sub_pos (golden_lt_nat hg h0 1383854 2242382))) w0))
      (mul_nonneg (le_of_lt (sub_pos (golden_lt_nat hg h0 313104 517382))) u0))

/-! ### Exact depths and separation -/

/-- On `{1, ..., 5}` a passing curve is `≥ -1/2`, or it sits on the dominant gap above `p*_15`. -/
theorem deg3_15_cases {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {c : List K}
    (hc : c.length ≤ 3) (hS : ∀ x, x ∈ [1, 0, -1, -h, (g - 1) * h, -(g * h)] → 0 ≤ cosPolyEval c x)
    {t : K} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    0 ≤ 2 * cosPolyEval c t + 1 ∨ ((g - 1) * h ≤ t ∧ p_star_15 g t ≤ cosPolyEval c t) := by
  obtain ⟨c1, c2, c3, e⟩ := cosPolyEval_deg3 hc
  rw [e]
  have n_o : 0 ≤ cubic c1 c2 c3 1 := by rw [← e]; exact hS _ (.head _)
  have n_z : 0 ≤ cubic c1 c2 c3 0 := by rw [← e]; exact hS _ (.tail _ (.head _))
  have n_m1 : 0 ≤ cubic c1 c2 c3 (-1) := by rw [← e]; exact hS _ (.tail _ (.tail _ (.head _)))
  have n_mh : 0 ≤ cubic c1 c2 c3 (-h) := by rw [← e]; exact hS _ (.tail _ (.tail _ (.tail _ (.head _))))
  have n_x4 : 0 ≤ cubic c1 c2 c3 ((g - 1) * h) := by rw [← e]; exact hS _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have n_x1 : 0 ≤ cubic c1 c2 c3 (-(g * h)) := by rw [← e]; exact hS _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  cases lt_or_le t (-(g * h)) with
  | inl k => exact .inl (deg3_15_gap1 hg h0 hh n_m1 n_x1 n_o h1 (le_of_lt k))
  | inr k1 => cases lt_or_le t (-h) with
    | inl k => exact .inl (deg3_15_gap2 hg h0 hh n_x1 n_mh n_o k1 (le_of_lt k))
    | inr k2 => cases lt_or_le t 0 with
      | inl k => exact .inl (deg3_15_gap3 hh n_mh n_z n_o k2 (le_of_lt k))
      | inr k3 => cases lt_or_le t ((g - 1) * h) with
        | inl k => exact .inl (deg3_15_gap4 hg h0 hh n_m1 n_z n_x4 k3 (le_of_lt k))
        | inr k4 => exact .inr ⟨k4, deg3_15_dominant_pointwise hg h0 hh n_m1 n_x4 n_o k4 h2⟩

/-- On `{4, 5}` a passing curve is `≥ -13/10`, or it sits on `[-phi/2, 0]` above `p*_45`. -/
theorem deg3_45_cases {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {c : List K}
    (hc : c.length ≤ 3) (hS : ∀ x, x ∈ [1, 0, -1, (g - 1) * h, -(g * h)] → 0 ≤ cosPolyEval c x)
    {t : K} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    0 ≤ 10 * cosPolyEval c t + 13 ∨ (t ≤ 0 ∧ p_star_45 g t ≤ cosPolyEval c t) := by
  obtain ⟨c1, c2, c3, e⟩ := cosPolyEval_deg3 hc
  rw [e]
  have n_o : 0 ≤ cubic c1 c2 c3 1 := by rw [← e]; exact hS _ (.head _)
  have n_z : 0 ≤ cubic c1 c2 c3 0 := by rw [← e]; exact hS _ (.tail _ (.head _))
  have n_m1 : 0 ≤ cubic c1 c2 c3 (-1) := by rw [← e]; exact hS _ (.tail _ (.tail _ (.head _)))
  have n_x4 : 0 ≤ cubic c1 c2 c3 ((g - 1) * h) := by rw [← e]; exact hS _ (.tail _ (.tail _ (.tail _ (.head _))))
  have n_x1 : 0 ≤ cubic c1 c2 c3 (-(g * h)) := by rw [← e]; exact hS _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have weaken : ∀ p : K, 0 ≤ 2 * p + 1 → 0 ≤ 10 * p + 13 := fun p hp =>
    le_shift [p] (add_nonneg (mul_nonneg (nat_nonneg 5) hp) (nat_nonneg 8))
  cases lt_or_le t (-(g * h)) with
  | inl k => exact .inl (weaken _ (deg3_15_gap1 hg h0 hh n_m1 n_x1 n_o h1 (le_of_lt k)))
  | inr k1 => cases lt_or_le 0 t with
    | inr k => exact .inr ⟨k, deg3_45_dominant_pointwise hg h0 hh n_x1 n_z n_o k1 k⟩
    | inl k3 => cases lt_or_le t ((g - 1) * h) with
      | inl k => exact .inl (weaken _
          (deg3_15_gap4 hg h0 hh n_m1 n_z n_x4 (le_of_lt k3) (le_of_lt k)))
      | inr k4 =>
        have a := deg3_15_dominant_pointwise hg h0 hh n_m1 n_x4 n_o k4 h2
        have b := p_star_15_ge hg h0 hh k4 h2
        refine .inl ?_
        generalize p_star_15 g t = p at *
        generalize cubic c1 c2 c3 t = q at *
        exact le_shift [p, q] (add_nonneg b (mul_nonneg (nat_nonneg 10) (sub_nonneg a)))

/-- Root-free uniform bound: every passing cubic on `{1, ..., 5}` is `≥ -13/10` on `[-1, 1]`. -/
theorem deg3_15_uniform_bound {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {c : List K}
    (hc : c.length ≤ 3) (hS : ∀ x, x ∈ [1, 0, -1, -h, (g - 1) * h, -(g * h)] → 0 ≤ cosPolyEval c x)
    {t : K} (h1 : -1 ≤ t) (h2 : t ≤ 1) : 0 ≤ 10 * cosPolyEval c t + 13 := by
  cases deg3_15_cases hg h0 hh hc hS h1 h2 with
  | inl a =>
    generalize cosPolyEval c t = q at *
    exact le_shift [q] (add_nonneg (mul_nonneg (nat_nonneg 5) a) (nat_nonneg 8))
  | inr a =>
    have b := p_star_15_ge hg h0 hh a.1 h2
    have a := a.2
    generalize p_star_15 g t = p at *
    generalize cosPolyEval c t = q at *
    exact le_shift [p, q] (add_nonneg b (mul_nonneg (nat_nonneg 10) (sub_nonneg a)))

/-- Exact critical depth of `{1, ..., 5}` at `d = 3`: it is `-p*_15(t_15)`. -/
theorem deg3_15_depth {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {r T : K} (hr0 : 0 < r) (hr : r ^ 2 = 1 + 12 * g ^ 2) (hT : 6 * g * T = 1 + r) :
    IsWorstDepth 3 [1, 0, -1, -h, (g - 1) * h, -(g * h)] (-(p_star_15 g T)) := by
  obtain ⟨_, m, _⟩ := deg3_15_exact_min hg h0 hh hr0 hr hT
  obtain ⟨b, _⟩ := deg3_15_bracket hg h0 hh hr0 hr hT
  obtain ⟨f1, f2⟩ := deg3_15_extremal_feasible hg h0 hh
  have hR := critical15_range hg h0 hr0 hr hT
  have nn : ∀ x : K, - -x = x := fun x => ring_eq [x]
  refine ⟨fun c hc hS t h1 h2 => ?_, [-g, -1, g], T, Nat.le_refl 3, f2,
    le_shift [T] (add_nonneg (le_of_lt hR.1) zero_le_one), hR.2, by rw [f1, nn]⟩
  rw [nn]
  cases deg3_15_cases hg h0 hh hc hS h1 h2 with
  | inr a => exact le_trans (m t a.1) a.2
  | inl a =>
    generalize cosPolyEval c t = q at *
    generalize p_star_15 g T = p at *
    refine le_of_mul_le (c := 10000000) (nat_pos 9999999) ?_
    exact le_shift [p, q] (add_nonneg (add_nonneg (mul_nonneg (nat_nonneg 5000000) a)
      (le_of_lt (sub_pos b))) (nat_nonneg 7918220))

/-- Exact critical depth of `{4, 5}` at `d = 3`: it is `-p*_45(t_45)`. -/
theorem deg3_45_depth {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {r T : K} (hr0 : 0 < r) (hr : r ^ 2 = 1 + 6 * g ^ 5) (hT : 6 * g ^ 2 * T = 1 - r) :
    IsWorstDepth 3 [1, 0, -1, (g - 1) * h, -(g * h)] (-(p_star_45 g T)) := by
  obtain ⟨_, m, _⟩ := deg3_45_exact_min hg h0 hh hr0 hr hT
  obtain ⟨b, _⟩ := deg3_45_bracket hg h0 hh hr0 hr hT
  obtain ⟨f1, f2⟩ := deg3_45_extremal_feasible hg hh
  have hR := critical45_range hg h0 hr0 hr hT
  have nn : ∀ x : K, - -x = x := fun x => ring_eq [x]
  refine ⟨fun c hc hS t h1 h2 => ?_, [g - 1, 1, -(g ^ 2)], T, Nat.le_refl 3, f2, hR.1,
    le_trans (le_of_lt hR.2) zero_le_one, by rw [f1, nn]⟩
  rw [nn]
  cases deg3_45_cases hg h0 hh hc hS h1 h2 with
  | inr a => exact le_trans (m t a.1) a.2
  | inl a =>
    generalize cosPolyEval c t = q at *
    generalize p_star_45 g T = p at *
    refine le_of_mul_le (c := 10000000) (nat_pos 9999999) ?_
    exact le_shift [p, q] (add_nonneg (add_nonneg (mul_nonneg (nat_nonneg 1000000) a)
      (le_of_lt (sub_pos b))) (nat_nonneg 11546704))

/-- Strict separation of the exact depths, `Delta(3, {1..5}) < 13/10 < 24/10 < Delta(3, {4, 5})`. -/
theorem deg3_P5_separation {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {r1 t1 r2 t2 : K}
    (hr1 : 0 < r1) (e1 : r1 ^ 2 = 1 + 12 * g ^ 2) (k1 : 6 * g * t1 = 1 + r1)
    (hr2 : 0 < r2) (e2 : r2 ^ 2 = 1 + 6 * g ^ 5) (k2 : 6 * g ^ 2 * t2 = 1 - r2) :
    IsWorstDepth 3 [1, 0, -1, -h, (g - 1) * h, -(g * h)] (-(p_star_15 g t1)) ∧
    IsWorstDepth 3 [1, 0, -1, (g - 1) * h, -(g * h)] (-(p_star_45 g t2)) ∧
    10 * -(p_star_15 g t1) < 13 ∧ 24 < 10 * -(p_star_45 g t2) := by
  refine ⟨deg3_15_depth hg h0 hh hr1 e1 k1, deg3_45_depth hg h0 hh hr2 e2 k2, ?_, ?_⟩
  · have b := (deg3_15_bracket hg h0 hh hr1 e1 k1).2
    generalize -(p_star_15 g t1) = p at *
    refine lt_of_mul_lt (c := 1000000) (nat_pos 999999) ?_
    exact lt_shift [p] (add_pos (sub_pos b) (nat_nonneg 81779))
  · have b := (deg3_45_bracket hg h0 hh hr2 e2 k2).1
    generalize -(p_star_45 g t2) = p at *
    refine lt_of_mul_lt (c := 1000000) (nat_pos 999999) ?_
    exact lt_shift [p] (add_pos (sub_pos b) (nat_nonneg 546704))

/-- Root-free separation, valid already in `Q(sqrt 5)`: every cubic passing `{1, ..., 5}` is
`≥ -13/10` on `[-1, 1]`, while some cubic passing `{4, 5}` is `< -24/10` at `t = -1/2`. -/
theorem deg3_P5_separation_rootfree {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    (∀ c : List K, c.length ≤ 3 → (∀ x, x ∈ [1, 0, -1, -h, (g - 1) * h, -(g * h)] → 0 ≤ cosPolyEval c x) →
      ∀ t, -1 ≤ t → t ≤ 1 → 0 ≤ 10 * cosPolyEval c t + 13) ∧
    ∃ c : List K, c.length ≤ 3 ∧ (∀ x, x ∈ [1, 0, -1, (g - 1) * h, -(g * h)] → 0 ≤ cosPolyEval c x) ∧
      10 * cosPolyEval c (-h) < -24 := by
  obtain ⟨f1, f2⟩ := deg3_45_extremal_feasible hg hh
  refine ⟨fun c hc hS t h1 h2 => deg3_15_uniform_bound hg h0 hh hc hS h1 h2,
    [g - 1, 1, -(g ^ 2)], Nat.le_refl 3, f2, ?_⟩
  rw [f1]
  have e := (deg3_45_fails_period3 hg h0 hh).1
  generalize p_star_45 g (-h) = p at *
  exact lt_lcx1 [g, p] (-5) e (sub_pos (nat_lt_golden hg h0 15 24))
end Cubic

end BlochSupercell
