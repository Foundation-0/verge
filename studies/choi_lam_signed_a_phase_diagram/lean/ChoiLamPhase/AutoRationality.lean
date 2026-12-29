import ChoiLamPhase.Primal
import ChoiLamPhase.RatSquares
/-
Pillar 4: rationality of the coefficients of the boundary form forces rationality of all
parameters. Purely elementary biquadratic algebra with a four-way case split.
-/
universe u
set_option genInjectivity false
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 0

namespace ChoiLam

variable {K : Type u} [OField K]
open OField

/-- A subfield, as a predicate. -/
structure SubF (P : K → Prop) : Prop where
  one : P 1
  add : ∀ {x y}, P x → P y → P (x + y)
  mul : ∀ {x y}, P x → P y → P (x * y)
  neg : ∀ {x}, P x → P (-x)
  inv : ∀ {x}, x ≠ 0 → P x → P (inv x)

/-- Transport membership along an equation. -/
theorem SubF.of_eq {P : K → Prop} (_ : SubF P) {x y : K} (h : P y) (e : x = y) : P x := by
  rw [e]; exact h

namespace SubF
variable {P : K → Prop} (hP : SubF P)
include hP

theorem zero : P 0 := of_eq hP (hP.add hP.one (hP.neg hP.one)) (ring_eq [])
theorem sub {x y : K} (hx : P x) (hy : P y) : P (x - y) := of_eq hP (hP.add hx (hP.neg hy)) (ring_eq [x, y])
theorem two : P 2 := of_eq hP (hP.add hP.one hP.one) (ring_eq [])
theorem four : P 4 := of_eq hP (hP.add hP.two hP.two) (ring_eq [])
/-- Divide a membership by a nonzero member. -/
theorem of_mul {x y : K} (hx : P x) (h0 : x ≠ 0) (h : P (x * y)) : P y :=
  of_eq hP (hP.mul (hP.inv h0 hx) h) (lc1 [x, y, OField.inv x] (-y) (mul_inv' h0))
end SubF

section Core
variable {P : K → Prop} (hP : SubF P) {s r a : K}
include hP

/-- A combination `x + y s` with `s` irrational vanishes only trivially. -/
theorem coeff_zero (hs : ¬ P s) {x y : K} (hx : P x) (hy : P y) (h : P (x + y * s)) : y = 0 := by
  cases eq_or_ne y 0 with
  | inl e => exact e
  | inr e =>
    refine absurd (hP.of_mul hy e (hP.of_eq (hP.sub h hx) ?_)) hs
    exact ring_eq [x, y, s]

/-- The square of `(1 + s + r)^2 + 2 a` reduces rationality of the threshold to one linear relation
in `s`, `r` and `s r`. -/
theorem linear_relation (h1 : P (s * s)) (h2 : P (r * r)) (ha : P a)
    (hρ : P ((1 + s + r) * (1 + s + r) * ((1 + s + r) * (1 + s + r) + 4 * a))) :
    P ((1 + s * s + r * r + 2 * a + 2 * (r * r)) * s + (1 + s * s + r * r + 2 * a + 2 * (s * s)) * r +
      (1 + s * s + r * r + 2 * a + 2) * (s * r)) := by
  have hm : P (1 + s * s + r * r + 2 * a) := hP.add (hP.add (hP.add hP.one h1) h2) (hP.mul hP.two ha)
  have h4 : (4 : K) ≠ 0 := ne_of_pos four_pos
  apply hP.of_mul hP.four h4
  have hq : P (4 * (a * a)) := hP.mul hP.four (hP.mul ha ha)
  have hc : P (4 * (s * s + r * r + s * s * (r * r))) := hP.mul hP.four (hP.add (hP.add h1 h2) (hP.mul h1 h2))
  refine hP.of_eq (hP.sub (hP.sub (hP.add hρ hq) (hP.mul hm hm)) hc) ?_
  exact ring_eq [s, r, a]

/-- Case `s` rational: either `r` is rational or `1 + s^2 + r^2 + 2 a = -2 s`, which contradicts
`(1+s+r)^2 + 4 a > 0` because the latter is then `-(1 + s - r)^2`. -/
theorem case_left (hs0 : 0 < s) (hs : P s) (h2 : P (r * r)) (ha : P a)
    (hpos : 0 < (1 + s + r) * (1 + s + r) + 4 * a)
    (hz : P ((1 + s * s + r * r + 2 * a + 2 * (r * r)) * s + (1 + s * s + r * r + 2 * a + 2 * (s * s)) * r +
      (1 + s * s + r * r + 2 * a + 2) * (s * r))) : P r := by
  have h1 := hP.mul hs hs
  have hm : P (1 + s * s + r * r + 2 * a) := hP.add (hP.add (hP.add hP.one h1) h2) (hP.mul hP.two ha)
  have hk : P ((1 + s) * (1 + s * s + r * r + 2 * a + 2 * s)) :=
    hP.mul (hP.add hP.one hs) (hP.add hm (hP.mul hP.two hs))
  cases eq_or_ne ((1 + s) * (1 + s * s + r * r + 2 * a + 2 * s)) 0 with
  | inr hne =>
    apply hP.of_mul hk hne
    refine hP.of_eq (hP.sub hz (hP.mul (hP.add hm (hP.mul hP.two h2)) hs)) ?_
    exact ring_eq [s, r, a]
  | inl h0 =>
    have hm0 := (mul_eq_zero' h0).elim (fun e => absurd e (ne_of_pos (add_pos one_pos hs0))) id
    have e : (1 + s + r) * (1 + s + r) + 4 * a = -((1 + s - r) * (1 + s - r)) :=
      stepc 2 hm0 (ring_eq [s, r, a])
    rw [e] at hpos
    exact (not_lt_of_le (sq_nn (1 + s - r)) (neg_of_neg_pos hpos)).elim

/-- Case `s r` rational with `s` irrational: impossible, because `(1+s+r)^2 + 4 a = -(1-s-r)^2`. -/
theorem case_prod (hs0 : 0 < s) (hr0 : 0 < r) (hs : ¬ P s) (hsr : P (s * r)) (h1 : P (s * s)) (h2 : P (r * r))
    (ha : P a) (hpos : 0 < (1 + s + r) * (1 + s + r) + 4 * a)
    (hz : P ((1 + s * s + r * r + 2 * a + 2 * (r * r)) * s + (1 + s * s + r * r + 2 * a + 2 * (s * s)) * r +
      (1 + s * s + r * r + 2 * a + 2) * (s * r))) : False := by
  have hm : P (1 + s * s + r * r + 2 * a) := hP.add (hP.add (hP.add hP.one h1) h2) (hP.mul hP.two ha)
  have hz' : P ((1 + s * s + r * r + 2 * a + 2 * (r * r)) * s + (1 + s * s + r * r + 2 * a + 2 * (s * s)) * r) :=
    hP.of_eq (hP.sub hz (hP.mul (hP.add hm hP.two) hsr)) (ring_eq [s, r, a])
  have hprod : P (0 + ((1 + s * s + r * r + 2 * a + 2 * (r * r)) * s + (1 + s * s + r * r + 2 * a + 2 * (s * s)) * r) * s) := by
    refine hP.of_eq (hP.add (hP.mul (hP.add hm (hP.mul hP.two h2)) h1)
      (hP.mul (hP.add hm (hP.mul hP.two h1)) hsr)) ?_
    exact ring_eq [s, r, a]
  have h0 := coeff_zero hP hs hP.zero hz' hprod
  have h0' : (s + r) * (1 + s * s + r * r + 2 * a + 2 * (s * r)) = 0 := (ring_eq [s, r, a]).trans h0
  have hm0 := (mul_eq_zero' h0').elim (fun e => absurd e (ne_of_pos (add_pos hs0 hr0))) id
  have e : (1 + s + r) * (1 + s + r) + 4 * a = -((1 - s - r) * (1 - s - r)) :=
    stepc 2 hm0 (ring_eq [s, r, a])
  rw [e] at hpos
  exact not_lt_of_le (sq_nn (1 - s - r)) (neg_of_neg_pos hpos)

/-- Linear independence of `1, s, r, s r` when none of `s, r, s r` is rational. -/
theorem biquadratic_independence (hs : ¬ P s) (hr : ¬ P r) (hsr : ¬ P (s * r)) (h1 : P (s * s))
    (h2 : P (r * r)) {x y z w : K} (hx : P x) (hy : P y) (hz : P z) (hw : P w)
    (h : x * s + y * r + z * (s * r) = w) : x = 0 ∧ y = 0 ∧ z = 0 := by
  cases eq_or_ne (y + z * s) 0 with
  | inl h0 =>
    have hz0 : z = 0 := coeff_zero hP hs hy hz (hP.of_eq hP.zero h0)
    rw [hz0] at h0 h
    have hy0 : y = 0 := lc1 [y, s] 1 h0
    rw [hy0] at h
    have hx0 : x = 0 := coeff_zero hP hs hP.zero hx (hP.of_eq hw (lc1 [x, s, r, w] 1 h))
    exact ⟨hx0, hy0, hz0⟩
  | inr h0 =>
    have h0' : y - z * s ≠ 0 := by
      intro e
      have hz0 : -z = 0 := coeff_zero hP hs hy (hP.neg hz) (hP.of_eq hP.zero (lc1 [y, z, s] 1 e))
      have hz0 : z = 0 := lc1 [z] (-1) hz0
      rw [hz0] at e h0
      exact h0 (lc1 [y, s] 1 e)
    have hN : P ((y + z * s) * (y - z * s)) :=
      hP.of_eq (hP.sub (hP.mul hy hy) (hP.mul (hP.mul hz hz) h1)) (ring_eq [y, z, s])
    have hN0 := mul_ne h0 h0'
    generalize hNe : (y + z * s) * (y - z * s) = N at *
    have hNi := hP.inv hN0 hN
    have eN := mul_inv' hN0
    -- `r = g + f s` with rational `g`, `f`
    have hg : P ((w * y + x * z * (s * s)) * inv N) :=
      hP.mul (hP.add (hP.mul hw hy) (hP.mul (hP.mul hx hz) h1)) hNi
    have hf : P (-(w * z + x * y) * inv N) :=
      hP.mul (hP.neg (hP.add (hP.mul hw hz) (hP.mul hx hy))) hNi
    have hr' : r = (w * y + x * z * (s * s)) * inv N + -(w * z + x * y) * inv N * s := by
      refine stepc (-r) eN (stepc (-(r * inv N)) hNe (stepc (inv N * (y - z * s)) h ?_))
      exact ring_eq [x, y, z, w, s, r, N, inv N]
    generalize (w * y + x * z * (s * s)) * inv N = g at *
    generalize -(w * z + x * y) * inv N = f at *
    have hgf : 2 * (g * f) = 0 := by
      refine coeff_zero hP hs (hP.add (hP.mul hg hg) (hP.mul (hP.mul hf hf) h1))
        (hP.mul hP.two (hP.mul hg hf)) (hP.of_eq h2 ?_)
      rw [hr']; exact ring_eq [g, f, s]
    have hgf := (mul_eq_zero' hgf).elim (fun e => absurd e (ne_of_pos two_pos)) id
    cases mul_eq_zero' hgf with
    | inl hg0 =>
      refine absurd (hP.of_eq (hP.mul hf h1) ?_) hsr
      rw [hr', hg0]; exact ring_eq [f, s]
    | inr hf0 =>
      refine absurd (hP.of_eq hg ?_) hr
      rw [hr', hf0]; exact ring_eq [g, s]

/-- The biquadratic core of automatic rationality. -/
theorem core_rational (dec : ∀ x : K, 0 < x → P (x * x) → P x ∨ ¬ P x)
    (hs0 : 0 < s) (hr0 : 0 < r) (h1 : P (s * s)) (h2 : P (r * r)) (ha : P a)
    (hpos : 0 < (1 + s + r) * (1 + s + r) + 4 * a)
    (hρ : P ((1 + s + r) * (1 + s + r) * ((1 + s + r) * (1 + s + r) + 4 * a))) : P s ∧ P r := by
  have hz := linear_relation hP h1 h2 ha hρ
  cases dec s hs0 h1 with
  | inl hs => exact ⟨hs, case_left hP hs0 hs h2 ha hpos hz⟩
  | inr hs =>
    cases dec r hr0 h2 with
    | inl hr =>
      refine ⟨case_left hP hr0 hr h1 ha (pos_of_eq hpos (ring_eq [s, r, a])) (hP.of_eq hz (ring_eq [s, r, a])), hr⟩
    | inr hr =>
      cases dec (s * r) (pos_mul hs0 hr0) (hP.of_eq (hP.mul h1 h2) (ring_eq [s, r])) with
      | inl hsr => exact (case_prod hP hs0 hr0 hs hsr h1 h2 ha hpos hz).elim
      | inr hsr =>
        have hm : P (1 + s * s + r * r + 2 * a) := hP.add (hP.add (hP.add hP.one h1) h2) (hP.mul hP.two ha)
        obtain ⟨_, y0, z0⟩ := biquadratic_independence hP hs hr hsr h1 h2
          (hP.add hm (hP.mul hP.two h2)) (hP.add hm (hP.mul hP.two h1)) (hP.add hm hP.two) hz rfl
        have hss : 2 * (s * s) = 2 * 1 := by
          generalize 1 + s * s + r * r + 2 * a = m at *
          exact stepc 1 y0 (stepc (-1) z0 (ring_eq [m, s]))
        have hss := cancel (ne_of_pos two_pos) hss
        have hs1 : s = 1 := sq_inj hs0 one_pos (hss.trans (ring_eq []))
        exact absurd (hP.of_eq hP.one hs1) hs
end Core

/-! ### Embeddings of the rationals -/

/-- An ordered-field embedding of `RatQ` into `K`. -/
structure Emb (φ : RatQ → K) : Prop where
  map_one : φ 1 = 1
  map_add : ∀ x y, φ (x + y) = φ x + φ y
  map_mul : ∀ x y, φ (x * y) = φ x * φ y
  map_lt : ∀ x y, x < y → φ x < φ y

/-- The identity is an embedding, so the hypothesis class is inhabited. -/
theorem emb_id : Emb (fun q : RatQ => q) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩

/-- Membership in the image of `Q`. -/
def InQ (φ : RatQ → K) (x : K) : Prop := ∃ q, φ q = x

/-- Being the image of the square of a rational. -/
def IsRatSquare (φ : RatQ → K) (x : K) : Prop := ∃ q, φ (q * q) = x

section Embed
variable {φ : RatQ → K} (hφ : Emb φ)
include hφ

theorem Emb.map_zero : φ 0 = 0 := by
  have h := hφ.map_add 0 0
  have e : (0 : RatQ) + 0 = 0 := ring_eq []
  rw [e] at h
  generalize φ 0 = z at h
  exact lc1 [z] (-1) h

theorem Emb.map_neg (x : RatQ) : φ (-x) = -φ x := by
  have h := hφ.map_add x (-x)
  have e : x + -x = 0 := ring_eq [x]
  rw [e, hφ.map_zero] at h
  exact lc1 [φ x, φ (-x)] (-1) h

theorem Emb.pos_iff {x : RatQ} (h : 0 < φ x) : 0 < x := by
  cases lt_tri 0 x with
  | inl h1 => exact h1
  | inr h1 => cases h1 with
    | inl h1 => rw [← h1, hφ.map_zero] at h; exact absurd h (lt_irrefl _)
    | inr h1 =>
      have h2 := hφ.map_lt _ _ h1
      rw [hφ.map_zero] at h2; exact (lt_asymm h h2).elim

theorem Emb.inj {x y : RatQ} (h : φ x = φ y) : x = y := by
  cases lt_tri x y with
  | inl h1 => have h2 := hφ.map_lt _ _ h1; rw [h] at h2; exact absurd h2 (lt_irrefl _)
  | inr h1 => cases h1 with
    | inl h1 => exact h1
    | inr h1 => have h2 := hφ.map_lt _ _ h1; rw [h] at h2; exact absurd h2 (lt_irrefl _)

/-- The image of `Q` is a subfield. -/
theorem inQ_subfield : SubF (InQ φ) where
  one := ⟨1, hφ.map_one⟩
  add := fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p + q, by rw [hφ.map_add, hp, hq]⟩
  mul := fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p * q, by rw [hφ.map_mul, hp, hq]⟩
  neg := fun ⟨p, hp⟩ => ⟨-p, by rw [hφ.map_neg, hp]⟩
  inv := fun {x} hx ⟨p, hp⟩ => ⟨inv p, by
    have hp0 : p ≠ 0 := fun e => hx (by rw [← hp, e, hφ.map_zero])
    apply inv_unique
    rw [← hp, ← hφ.map_mul, mul_inv' hp0, hφ.map_one]⟩

/-- For positive `x` with rational square, rationality of `x` is decidable. -/
theorem inQ_dec (x : K) (hx : 0 < x) (h : InQ φ (x * x)) : InQ φ x ∨ ¬ InQ φ x := by
  obtain ⟨q, hq⟩ := h
  have hq0 : 0 < q := hφ.pos_iff (by rw [hq]; exact pos_mul hx hx)
  cases isSquare_dec q hq0 with
  | inl h =>
    obtain ⟨y, hy⟩ := h
    have h1 : φ y * φ y = x * x := by rw [← hφ.map_mul, hy, hq]
    have h2 : (φ y - x) * (φ y + x) = 0 := by
      generalize φ y = z at *
      exact lc1 [x, z] 1 h1
    refine .inl ?_
    cases mul_eq_zero' h2 with
    | inl h3 => exact ⟨y, lc1 [φ y, x] 1 h3⟩
    | inr h3 => exact ⟨-y, by rw [hφ.map_neg]; exact lc1 [φ y, x] (-1) h3⟩
  | inr h =>
    refine .inr (fun ⟨y, hy⟩ => h ⟨y, hφ.inj ?_⟩)
    rw [hφ.map_mul, hy, hq]
end Embed

/-- All 35 coefficients satisfy `P`. -/
def Quartic4.All (P : K → Prop) (F : Quartic4 K) : Prop :=
  P F.q4000 ∧ P F.q3100 ∧ P F.q3010 ∧ P F.q3001 ∧ P F.q2200 ∧ P F.q2110 ∧ P F.q2101 ∧ P F.q2020 ∧ P F.q2011 ∧ P F.q2002 ∧ P F.q1300 ∧ P F.q1210 ∧ P F.q1201 ∧ P F.q1120 ∧ P F.q1111 ∧ P F.q1102 ∧ P F.q1030 ∧ P F.q1021 ∧ P F.q1012 ∧ P F.q1003 ∧ P F.q0400 ∧ P F.q0310 ∧ P F.q0301 ∧ P F.q0220 ∧ P F.q0211 ∧ P F.q0202 ∧ P F.q0130 ∧ P F.q0121 ∧ P F.q0112 ∧ P F.q0103 ∧ P F.q0040 ∧ P F.q0031 ∧ P F.q0022 ∧ P F.q0013 ∧ P F.q0004

/-- Automatic rationality on the boundary. If `B = b^2`, `C = c^2`, `D = d^2`, `4 A + L^2 > 0`, and
all 35 coefficients of `F = Q_CL + eps_* R^2` are rational, then `C/B` and `D/B` are squares of
rationals and `L^2/B`, `u1`, `u2`, `u3`, `t` are rational. -/
theorem automatic_rationality {φ : RatQ → K} (hφ : Emb φ) {A B C D b c d L : K}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hB : b * b = B) (hC : c * c = C) (hD : d * d = D)
    (hL : L = b + c + d) (hA : 0 < 4 * A + L * L)
    (hF : (QCL + epsStar A L • (Rgen A B C D * Rgen A B C D)).All (InQ φ)) :
    IsRatSquare φ (C / B) ∧ IsRatSquare φ (D / B) ∧ InQ φ (L * L / B) ∧
      InQ φ (2 * b / L) ∧ InQ φ (2 * c / L) ∧ InQ φ (2 * d / L) ∧ InQ φ (4 * A / (L * L)) := by
  have hP := inQ_subfield hφ
  have hL0 : 0 < L := by rw [hL]; exact add_pos (add_pos hb hc) hd
  have hM := pos_mul hL0 hL0
  have hA' : 0 < L * L + 4 * A := by rw [CSemi.add_comm]; exact hA
  have hB0 : 0 < B := by rw [← hB]; exact pos_mul hb hb
  have hden := pos_mul hM hA'
  have hE : 0 < epsStar A L := pos_mul four_pos (inv_pos hden)
  have eE : epsStar A L * (L * L * (L * L + 4 * A)) = 4 := by
    unfold epsStar
    have h := mul_inv' (ne_of_pos hden)
    generalize L * L * (L * L + 4 * A) = q at *
    exact lc1 [q, inv q] 4 h
  generalize epsStar A L = E at *
  obtain ⟨_, _, _, _, q2200, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q0400, _, _, q0220, _, q0202, _, _, _, _, _, _, _, _, _⟩ := hF
  have two := ne_of_pos (two_pos (K := K))
  -- the relevant coefficients
  have cBB : InQ φ (E * (B * B)) := hP.of_eq q0400 (by
    dsimp only [quartic_add_def, quartic_smul_def, quad_mul_def, Quartic4.add, Quartic4.smul, Quad4.mul, QCL, Rgen]
    exact ring_eq [E, B])
  have cBC : InQ φ (E * (B * C)) := by
    refine hP.of_mul hP.two two (hP.of_eq (hP.sub q0220 hP.one) ?_)
    dsimp only [quartic_add_def, quartic_smul_def, quad_mul_def, Quartic4.add, Quartic4.smul, Quad4.mul, QCL, Rgen]
    exact ring_eq [E, B, C]
  have cBD : InQ φ (E * (B * D)) := by
    refine hP.of_mul hP.two two (hP.of_eq (hP.sub q0202 hP.one) ?_)
    dsimp only [quartic_add_def, quartic_smul_def, quad_mul_def, Quartic4.add, Quartic4.smul, Quad4.mul, QCL, Rgen]
    exact ring_eq [E, B, D]
  have cAB : InQ φ (E * (B * A)) := by
    refine hP.of_mul hP.two two (hP.of_eq q2200 ?_)
    dsimp only [quartic_add_def, quartic_smul_def, quad_mul_def, Quartic4.add, Quartic4.smul, Quad4.mul, QCL, Rgen]
    exact ring_eq [E, B, A]
  have hEB := pos_mul hE (pos_mul hB0 hB0)
  have eb := mul_inv' (ne_of_pos hb)
  -- normalise by `b`: `s = c / b`, `r = d / b`, `a = A / b^2`
  have sq_rat : ∀ {X x : K}, X = B * x → InQ φ (E * (B * X)) → InQ φ x := by
    intro X x hX h
    refine hP.of_mul cBB (ne_of_pos hEB) (hP.of_eq h ?_)
    rw [hX]; exact ring_eq [E, B, x]
  have h1 : InQ φ (c * inv b * (c * inv b)) := sq_rat (by
    rw [← hC, ← hB]; exact lc1 [b, c, inv b] (-(c * c * (b * inv b + 1))) eb) cBC
  have h2 : InQ φ (d * inv b * (d * inv b)) := sq_rat (by
    rw [← hD, ← hB]; exact lc1 [b, d, inv b] (-(d * d * (b * inv b + 1))) eb) cBD
  have ha : InQ φ (A * (inv b * inv b)) := sq_rat (by
    rw [← hB]; exact lc1 [b, A, inv b] (-(A * (b * inv b + 1))) eb) cAB
  have hcs : c = b * (c * inv b) := lc1 [b, c, inv b] (-c) eb
  have hdr : d = b * (d * inv b) := lc1 [b, d, inv b] (-d) eb
  have hs0 := pos_mul hc (inv_pos hb)
  have hr0 := pos_mul hd (inv_pos hb)
  have hLb : L = b * (1 + c * inv b + d * inv b) := by
    rw [hL]; exact lc1 [b, c, d, inv b] (-(c + d)) eb
  have hAb : A = b * b * (A * (inv b * inv b)) := lc1 [b, A, inv b] (-(A * (b * inv b + 1))) eb
  have hbb := pos_mul hb hb
  generalize c * inv b = s at *
  generalize d * inv b = r at *
  generalize A * (inv b * inv b) = a at *
  have hpos : 0 < (1 + s + r) * (1 + s + r) + 4 * a := by
    refine pos_of_mul_pos hbb (pos_of_eq hA' ?_)
    rw [hLb, hAb]; exact ring_eq [b, s, r, a]
  have hρ : InQ φ ((1 + s + r) * (1 + s + r) * ((1 + s + r) * (1 + s + r) + 4 * a)) := by
    refine hP.of_mul cBB (ne_of_pos hEB) (hP.of_eq hP.four (Eq.trans ?_ eE))
    rw [hLb, hAb, ← hB]; exact ring_eq [E, b, s, r, a]
  obtain ⟨hs, hr⟩ := core_rational hP (fun x hx h => inQ_dec hφ x hx h) hs0 hr0 h1 h2 ha hpos hρ
  have hl : InQ φ (1 + s + r) := hP.add (hP.add hP.one hs) hr
  have hl0 : 0 < 1 + s + r := add_pos (add_pos one_pos hs0) hr0
  have el := mul_inv' (ne_of_pos hl0)
  have hli := hP.inv (ne_of_pos hl0) hl
  have ratio : ∀ {x y : K}, y ≠ 0 → x = y * (x / y) := fun {x y} hy =>
    lc1 [x, y, inv y] (-x) (mul_inv' hy)
  have uniq : ∀ {x y z : K}, y ≠ 0 → x = y * z → x / y = z := fun {x y z} hy h =>
    cancel hy ((ratio hy).symm.trans h)
  have hBn := ne_of_pos hB0
  have hLn := ne_of_pos hL0
  have hMn := ne_of_pos hM
  obtain ⟨p, hp⟩ := hs
  obtain ⟨q, hq⟩ := hr
  refine ⟨⟨p, ?_⟩, ⟨q, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hφ.map_mul, hp]
    refine (uniq hBn ?_).symm
    rw [← hC, ← hB, hcs]; exact ring_eq [b, s]
  · rw [hφ.map_mul, hq]
    refine (uniq hBn ?_).symm
    rw [← hD, ← hB, hdr]; exact ring_eq [b, r]
  · refine hP.of_eq (hP.mul hl hl) (uniq hBn ?_)
    rw [← hB, hLb]; exact ring_eq [b, s, r]
  · refine hP.of_eq (hP.mul hP.two hli) (uniq hLn ?_)
    rw [hLb]
    generalize inv (1 + s + r) = v at *
    exact lc1 [b, s, r, v] (-(2 * b)) el
  · refine hP.of_eq (hP.mul (hP.mul hP.two ⟨p, hp⟩) hli) (uniq hLn ?_)
    rw [hLb, hcs]
    generalize inv (1 + s + r) = v at *
    exact lc1 [b, s, r, v] (-(2 * (b * s))) el
  · refine hP.of_eq (hP.mul (hP.mul hP.two ⟨q, hq⟩) hli) (uniq hLn ?_)
    rw [hLb, hdr]
    generalize inv (1 + s + r) = v at *
    exact lc1 [b, s, r, v] (-(2 * (b * r))) el
  · refine hP.of_eq (hP.mul (hP.mul hP.four ha) (hP.mul hli hli)) (uniq hMn ?_)
    rw [hLb, hAb]
    generalize inv (1 + s + r) = v at *
    exact lc1 [b, s, r, a, v] (-(4 * (b * b * a) * ((1 + s + r) * v + 1))) el

end ChoiLam
