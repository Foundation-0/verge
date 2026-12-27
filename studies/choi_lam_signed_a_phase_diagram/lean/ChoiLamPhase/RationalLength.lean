import ChoiLamPhase.GramUniqueness
import ChoiLamPhase.RatSquares
/-
Pillar 5: the rational length law, by three explicit Householder reflections.
-/
universe u
set_option genInjectivity false
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 0

namespace ChoiLam

section General
variable {K : Type u} [OField K]
open OField

/-! ### Dot products and Householder reflections -/

theorem dot_comm (n : Nat) (x y : Nat → K) : dot n x y = dot n y x :=
  sumN_congr n (fun _ _ => CSemi.mul_comm _ _)

/-- Dot products are linear in a combination `x + c v`. -/
theorem dot_lin (n : Nat) (x v z : Nat → K) (c : K) :
    dot n (fun i => x i + c * v i) z = dot n x z + c * dot n v z := by
  unfold dot
  rw [← sumN_mul, ← sumN_add]
  exact sumN_congr n (fun i _ => ring_eq [x i, c, v i, z i])

/-- The Householder reflection `x ↦ x - 2 (x·v)/(v·v) v`. -/
def refl (n : Nat) (v x : Nat → K) : Nat → K := fun i => x i + -(2 * dot n x v / dot n v v) * v i

/-- Householder reflections preserve dot products. -/
theorem refl_isometry (n : Nat) (v x y : Nat → K) (hv : dot n v v ≠ 0) :
    dot n (refl n v x) (refl n v y) = dot n x y := by
  have r : ∀ (x' : Nat → K) (c : K), dot n x' (fun i => y i + c * v i) = dot n x' y + c * dot n x' v := by
    intro x' c
    rw [dot_comm, dot_lin, dot_comm n y, dot_comm n v]
  show dot n (fun i => x i + -(2 * dot n x v / dot n v v) * v i)
    (fun i => y i + -(2 * dot n y v / dot n v v) * v i) = dot n x y
  rw [dot_lin, r, r, dot_comm n v y]
  have e := mul_inv' hv
  generalize dot n v v = N at *
  exact lc1 [dot n x y, dot n x v, dot n y v, N, inv N] (4 * (dot n x v * dot n y v) * inv N) e

/-- First basis vector. -/
def e1 : Nat → K
  | 0 => 1
  | _ + 1 => 0

theorem sumN_zeros : ∀ n : Nat, sumN n (fun _ => (0 : K)) = 0
  | 0 => rfl
  | n + 1 => by
    show 0 + sumN n (fun _ => (0 : K)) = 0
    rw [sumN_zeros n]; exact ring_eq []

theorem dot_e1 (n : Nat) (x : Nat → K) : dot (n + 1) x e1 = x 0 := by
  show x 0 * 1 + sumN n (fun i => x (i + 1) * 0) = x 0
  have e : sumN n (fun i => x (i + 1) * 0) = 0 :=
    (sumN_congr n (fun i _ => mul_zero' _)).trans (sumN_zeros n)
  rw [e]; exact ring_eq [x 0]

/-- One reduction step: given a unit vector `b` in dimension `n`, the dimension is a successor and an
explicit Householder reflection followed by dropping the first coordinate maps `b^⊥` isometrically
to dimension `n - 1`. -/
theorem householder_step (n : Nat) (b : Nat → K) (hb : dot n b b = 1) :
    ∃ (m : Nat) (v : Nat → K), n = m + 1 ∧ dot n v v ≠ 0 ∧ ∀ x y, dot n x b = 0 → dot n y b = 0 →
      dot m (fun i => refl n v x (i + 1)) (fun i => refl n v y (i + 1)) = dot n x y := by
  cases n with
  | zero => exact absurd hb.symm (ne_of_pos one_pos)
  | succ m =>
    -- choose a sign `σ` with `σ b_0 ≠ 1`
    have hσ : ∃ σ : K, σ * σ = 1 ∧ σ * b 0 ≠ 1 := by
      cases eq_or_ne (b 0) 1 with
      | inr h => exact ⟨1, ring_eq [], fun e => h ((ring_eq [b 0]).trans e)⟩
      | inl h =>
        refine ⟨-1, ring_eq [], fun e => ne_of_pos (two_pos (K := K)) ?_⟩
        rw [h] at e; exact lc1 [] (-1) e
    obtain ⟨σ, hσ1, hσ2⟩ := hσ
    have hbv : ∀ x : Nat → K, dot (m + 1) x (fun i => b i + -σ * e1 i) = dot (m + 1) x b + -σ * x 0 := by
      intro x
      rw [dot_comm, dot_lin, dot_comm _ b, dot_comm _ e1, dot_e1]
    have hvv : dot (m + 1) (fun i => b i + -σ * e1 i) (fun i => b i + -σ * e1 i) = 2 * (1 - σ * b 0) := by
      rw [hbv, dot_comm, hbv, hb]
      show 1 + -σ * b 0 + -σ * (b 0 + -σ * 1) = _
      exact stepc 1 hσ1 (ring_eq [σ, b 0])
    have hne : dot (m + 1) (fun i => b i + -σ * e1 i) (fun i => b i + -σ * e1 i) ≠ 0 := by
      rw [hvv]
      exact mul_ne (ne_of_pos two_pos) (fun e => hσ2 (lc1 [σ, b 0] (-1) e))
    refine ⟨m, fun i => b i + -σ * e1 i, rfl, hne, fun x y hx hy => ?_⟩
    -- the first coordinate of a reflected vector orthogonal to `b` vanishes
    have first : ∀ x : Nat → K, dot (m + 1) x b = 0 →
        refl (m + 1) (fun i => b i + -σ * e1 i) x 0 = 0 := by
      intro x hx
      show x 0 + -(2 * dot (m + 1) x (fun i => b i + -σ * e1 i) /
        dot (m + 1) (fun i => b i + -σ * e1 i) (fun i => b i + -σ * e1 i)) * (b 0 + -σ * 1) = 0
      have e := mul_inv' hne
      rw [hvv] at e
      rw [hvv, hbv, hx]
      generalize hw : inv (2 * (1 - σ * b 0)) = w at e
      rw [div_def', hw]
      exact stepc (-(x 0)) e (stepc (-(2 * x 0 * w)) hσ1 (ring_eq [x 0, σ, b 0, w]))
    have h := refl_isometry (m + 1) (fun i => b i + -σ * e1 i) x y hne
    have h' : refl (m + 1) (fun i => b i + -σ * e1 i) x 0 * refl (m + 1) (fun i => b i + -σ * e1 i) y 0 +
      dot m (fun i => refl (m + 1) (fun i => b i + -σ * e1 i) x (i + 1))
        (fun i => refl (m + 1) (fun i => b i + -σ * e1 i) y (i + 1)) = dot (m + 1) x y := h
    rw [first x hx, first y hy] at h'
    have drop : ∀ {p q : K}, 0 * 0 + p = q → p = q := fun {p q} e => lc1 [p, q] 1 e
    exact drop h'

/-- Three orthonormal vectors orthogonal to `a` use up three dimensions: `|a|^2` is a sum of `n - 3`
squares. -/
theorem three_reflections (n : Nat) (a b1 b2 b3 : Nat → K) (h11 : dot n b1 b1 = 1)
    (h22 : dot n b2 b2 = 1) (h33 : dot n b3 b3 = 1) (h12 : dot n b1 b2 = 0) (h13 : dot n b1 b3 = 0)
    (h23 : dot n b2 b3 = 0) (ha1 : dot n a b1 = 0) (ha2 : dot n a b2 = 0) (ha3 : dot n a b3 = 0) :
    ∃ j, n = j + 3 ∧ SumSq j (dot n a a) := by
  obtain ⟨m, v, hm, _, T⟩ := householder_step n b1 h11
  have h21 := (dot_comm n b2 b1).trans h12
  have h31 := (dot_comm n b3 b1).trans h13
  have g22 := (T b2 b2 h21 h21).trans h22
  have g33 := (T b3 b3 h31 h31).trans h33
  have g32 := ((T b3 b2 h31 h21).trans (dot_comm n b3 b2)).trans h23
  have ga2 := (T a b2 ha1 h21).trans ha2
  have ga3 := (T a b3 ha1 h31).trans ha3
  have gaa := T a a ha1 ha1
  obtain ⟨m', v', hm', _, T'⟩ := householder_step m _ g22
  have k33 := (T' _ _ g32 g32).trans g33
  have ka3 := (T' _ _ ga2 g32).trans ga3
  have kaa := (T' _ _ ga2 ga2).trans gaa
  obtain ⟨j, v'', hj, _, T''⟩ := householder_step m' _ k33
  refine ⟨j, by rw [hm, hm', hj], _, (T'' _ _ ka3 ka3).trans kaa⟩

/-! ### The length law -/

theorem sumSq_scale_iff {c : K} (hc : 0 < c) (k : Nat) : SumSq k (1 / (4 * c)) ↔ SumSq k c := by
  have h4 := pos_mul four_pos hc
  have e := mul_inv' (ne_of_pos h4)
  constructor
  · intro h
    have h2 := h.scale (2 * c)
    refine (?_ : 2 * c * (2 * c) * (1 / (4 * c)) = c) ▸ h2
    generalize hv : inv (4 * c) = v at e
    rw [div_def' 1, hv]
    exact lc1 [c, v] c e
  · intro h
    have h2 := h.scale (2 * inv (4 * c))
    refine (?_ : 2 * inv (4 * c) * (2 * inv (4 * c)) * c = 1 / (4 * c)) ▸ h2
    generalize hv : inv (4 * c) = v at e
    rw [div_def' 1, hv]
    exact lc1 [c, v] v e

theorem sqsum_multiples (H : Quad4 K) : ∀ (j : Nat) (g : Nat → K),
    sqsum j (fun i => g i • H) = sumN j (fun i => g i * g i) • (H * H)
  | 0, _ => (q_zero_smul _).symm
  | j + 1, g => by
    show (g 0 • H) * (g 0 • H) + sqsum j (fun i => g (i + 1) • H) = (g 0 * g 0 + sumN j _) • (H * H)
    rw [sqsum_multiples H j (fun i => g (i + 1)), q_smul_sq, q_add_smul]

/-- Three prescribed forms followed by a sequence. -/
def cons3 {α : Type u} (a b c : α) (f : Nat → α) : Nat → α
  | 0 => a
  | 1 => b
  | 2 => c
  | i + 3 => f i

section Law
variable {t u1 u2 u3 : K} (ht : -1 < t) (h1 : 0 < u1) (h2 : 0 < u2) (h3 : 0 < u3)
  (hs : u1 + u2 + u3 = 2)
include ht h1 h2 h3 hs

omit h1 h2 h3 in
/-- Constructing `j + 3` squares from `t + 1 = Σ_(i<j) g_i^2`. -/
theorem length_upper {j : Nat} (h : SumSq j (t + 1)) : IsSqSum (j + 3) (Fb t u1 u2 u3) := by
  obtain ⟨g, hg⟩ := (sumSq_scale_iff (t1_pos ht) j).2 h
  refine ⟨cons3 (Y1 u1) (Y2 u2) (Y3 u3) (fun i => g i • Hh (t + 2) u1 u2 u3), ?_⟩
  show Y1 u1 * Y1 u1 + (Y2 u2 * Y2 u2 + (Y3 u3 * Y3 u3 + sqsum j (fun i => g i • Hh (t + 2) u1 u2 u3))) = _
  rw [sqsum_multiples, hg, boundary_four_squares ht hs, ← q_add_assoc (Y2 u2 * Y2 u2),
    ← q_add_assoc (Y1 u1 * Y1 u1), ← q_add_assoc (Y1 u1 * Y1 u1), q_add_comm]

/-- Any representation has at least three squares, and the excess represents `t + 1`. -/
theorem length_lower {k : Nat} (h : IsSqSum k (Fb t u1 u2 u3)) : ∃ j, k = j + 3 ∧ SumSq j (t + 1) := by
  obtain ⟨f, hF⟩ := h
  obtain ⟨a, b1, b2, b3, _, haa, ha1, ha2, ha3, h11, h12, h13, h22, h23, h33⟩ :=
    gram_rigidity ht h1 h2 h3 hs hF
  obtain ⟨j, hj, hq⟩ := three_reflections k a b1 b2 b3 h11 h22 h33 h12 h13 h23 ha1 ha2 ha3
  rw [haa] at hq
  exact ⟨j, hj, (sumSq_scale_iff (t1_pos ht) j).1 hq⟩

/-- Length law: `F` is a sum of `k` squares of quadratic forms over `K` exactly when `k ≥ 3` and
`t + 1` is a sum of `k - 3` squares in `K`. -/
theorem length_law (k : Nat) :
    IsSqSum k (Fb t u1 u2 u3) ↔ ∃ j, k = j + 3 ∧ SumSq j (t + 1) := by
  constructor
  · exact length_lower ht h1 h2 h3 hs
  · intro ⟨j, hj, h⟩
    rw [hj]; exact length_upper ht hs h

/-- The same law phrased through the threshold value `eps = 1/(4(t+1))`. -/
theorem length_law_eps (k : Nat) :
    IsSqSum k (Fb t u1 u2 u3) ↔ ∃ j, k = j + 3 ∧ SumSq j (1 / (4 * (t + 1))) := by
  refine (length_law ht h1 h2 h3 hs k).trans ⟨?_, ?_⟩
  · intro ⟨j, hj, h⟩; exact ⟨j, hj, (sumSq_scale_iff (t1_pos ht) j).2 h⟩
  · intro ⟨j, hj, h⟩; exact ⟨j, hj, (sumSq_scale_iff (t1_pos ht) j).1 h⟩
/-- Literal form of the length law: `k ≥ 3` and `t + 1` is a sum of `k - 3` squares. -/
theorem length_law_literal (k : Nat) :
    IsSqSum k (Fb t u1 u2 u3) ↔ 3 ≤ k ∧ SumSq (k - 3) (t + 1) := by
  refine (length_law ht h1 h2 h3 hs k).trans ⟨?_, ?_⟩
  · intro ⟨j, hj, h⟩
    rw [hj]; exact ⟨Nat.le_add_left 3 j, h⟩
  · intro ⟨hk, h⟩
    obtain ⟨j, hj⟩ := Nat.le.dest hk
    have hj : k = j + 3 := hj.symm.trans (Nat.add_comm 3 j)
    rw [hj] at h; exact ⟨j, hj, h⟩

/-- Literal form of the length law through `eps = 1/(4(t+1))`. -/
theorem length_law_literal_eps (k : Nat) :
    IsSqSum k (Fb t u1 u2 u3) ↔ 3 ≤ k ∧ SumSq (k - 3) (1 / (4 * (t + 1))) := by
  refine (length_law_literal ht h1 h2 h3 hs k).trans ⟨?_, ?_⟩
  · intro ⟨hk, h⟩; exact ⟨hk, (sumSq_scale_iff (t1_pos ht) _).2 h⟩
  · intro ⟨hk, h⟩; exact ⟨hk, (sumSq_scale_iff (t1_pos ht) _).1 h⟩
end Law

/-- `n` is the exact length: `n` squares suffice and no smaller number does. -/
def IsLength (F : Quartic4 K) (n : Nat) : Prop := IsSqSum n F ∧ ∀ m, m < n → ¬ IsSqSum m F

theorem SumSq.succ {k : Nat} {c : K} : SumSq k c → SumSq (k + 1) c
  | ⟨g, h⟩ => ⟨fun i => match i with
      | 0 => 0
      | i + 1 => g i, by
    show 0 * 0 + sumN k (fun i => g i * g i) = c
    rw [h]; exact ring_eq [c]⟩

theorem SumSq.mono {k : Nat} {c : K} (h : SumSq k c) : ∀ d, SumSq (k + d) c
  | 0 => h
  | d + 1 => (SumSq.mono h d).succ

/-- Exact length `j + 4` from representability by `j + 1` squares but not `j`. -/
theorem length_of {t u1 u2 u3 : K} (ht : -1 < t) (h1 : 0 < u1) (h2 : 0 < u2) (h3 : 0 < u3)
    (hs : u1 + u2 + u3 = 2) {j : Nat} (hy : SumSq (j + 1) (t + 1)) (hn : ¬ SumSq j (t + 1)) :
    IsLength (Fb t u1 u2 u3) (j + 4) := by
  refine ⟨length_upper ht hs hy, fun m hm h => ?_⟩
  obtain ⟨i, hi, h⟩ := length_lower ht h1 h2 h3 hs h
  rw [hi] at hm
  obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_lt_succ (Nat.lt_of_add_lt_add_right hm : i < j + 1))
  exact hn (by rw [← hd]; exact h.mono d)

theorem not_sumSq_zero {c : K} (hc : 0 < c) : ¬ SumSq 0 c := fun ⟨_, h⟩ => ne_of_pos hc h.symm
end General

/-! ### Lengths over the rationals -/

section Rational
variable {t u1 u2 u3 : RatQ} (h1 : 0 < u1) (h2 : 0 < u2) (h3 : 0 < u3) (hs : u1 + u2 + u3 = 2)
include h1 h2 h3 hs

/-- Universal bounds: seven rational squares always suffice and three never do. -/
theorem length_bounds (ht : -1 < t) :
    IsSqSum 7 (Fb t u1 u2 u3) ∧ ∀ m, m ≤ 3 → ¬ IsSqSum m (Fb t u1 u2 u3) := by
  refine ⟨length_upper ht hs (sumSq_four _ (t1_pos ht)), fun m hm h => ?_⟩
  obtain ⟨j, hj, h⟩ := length_lower ht h1 h2 h3 hs h
  rw [hj] at hm
  have h0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hm)))
  rw [h0] at h
  exact not_sumSq_zero (t1_pos ht) h

/-- The rational length of the boundary form exists and lies between 4 and 7. -/
theorem length_exists (ht : -1 < t) : ∃ n, IsLength (Fb t u1 u2 u3) n ∧ 4 ≤ n ∧ n ≤ 7 := by
  have hc := t1_pos ht
  have L := fun {j : Nat} => length_of (j := j) ht h1 h2 h3 hs
  cases sumSq_dec (k := 1) (by decide) hc with
  | inl y1 => exact ⟨4, L y1 (not_sumSq_zero hc), by decide, by decide⟩
  | inr n1 => cases sumSq_dec (k := 2) (by decide) hc with
    | inl y2 => exact ⟨5, L y2 n1, by decide, by decide⟩
    | inr n2 => cases sumSq_dec (k := 3) (by decide) hc with
      | inl y3 => exact ⟨6, L y3 n2, by decide, by decide⟩
      | inr n3 => exact ⟨7, L (sumSq_four _ hc) n3, by decide, by decide⟩

omit h1 h2 h3 hs in
/-- The length is unique. -/
theorem length_unique {F : Quartic4 RatQ} {m n : Nat} (hm : IsLength F m) (hn : IsLength F n) : m = n := by
  cases Nat.lt_trichotomy m n with
  | inl h => exact absurd hm.1 (hn.2 m h)
  | inr h => cases h with
    | inl h => exact h
    | inr h => exact absurd hn.1 (hm.2 n h)

/-- `t = 3`: rational length 4. -/
theorem length_t3 : IsLength (Fb 3 u1 u2 u3) 4 :=
  length_of (by decide +kernel) h1 h2 h3 hs ⟨fun _ => 2, by decide +kernel⟩
    (not_sumSq_zero (by decide +kernel))

/-- `t = 1`: rational length 5, since 2 is not a rational square. -/
theorem length_t1 : IsLength (Fb 1 u1 u2 u3) 5 :=
  length_of (by decide +kernel) h1 h2 h3 hs ⟨fun _ => 1, by decide +kernel⟩
    (fun h => no_sumSq (by decide) evenForced_2_1 ((by decide +kernel : (1 : RatQ) + 1 = ratI ((2 : Nat) : Int)) ▸ h))

/-- `t = 2`: rational length 6, since 3 is not a sum of two rational squares. -/
theorem length_t2 : IsLength (Fb 2 u1 u2 u3) 6 :=
  length_of (by decide +kernel) h1 h2 h3 hs ⟨fun _ => 1, by decide +kernel⟩
    (fun h => no_sumSq (by decide) evenForced_3_2 ((by decide +kernel : (2 : RatQ) + 1 = ratI ((3 : Nat) : Int)) ▸ h))

/-- `t = 6`: rational length 7, since 7 is not a sum of three rational squares. -/
theorem length_t6 : IsLength (Fb 6 u1 u2 u3) 7 :=
  length_of (by decide +kernel) h1 h2 h3 hs ⟨seq4 2 1 1 1, by decide +kernel⟩
    (fun h => no_sumSq (by decide) evenForced_7_3 ((by decide +kernel : (6 : RatQ) + 1 = ratI ((7 : Nat) : Int)) ▸ h))

/-- `t = 4/9`: rational length 5, since `13/9 = (2/3)^2 + 1` and 13 is not a rational square. -/
theorem length_t49 : IsLength (Fb (4 / 9) u1 u2 u3) 5 :=
  length_of (by decide +kernel) h1 h2 h3 hs ⟨seq4 (2 / 3) 1 0 0, by decide +kernel⟩
    (fun h => no_sumSq (by decide) evenForced_13_1
      ((by decide +kernel : (3 : RatQ) * 3 * (4 / 9 + 1) = ratI ((13 : Nat) : Int)) ▸ h.scale 3))
end Rational

/-- The radial Capello point `A = B = C = D = 1`: `F = Q_CL + (4/117)(w^2+x^2+y^2+z^2)^2` has exact
rational length 5. -/
theorem length_radial :
    IsLength (QCL + (4 / 117 : RatQ) • (Rgen (1 : RatQ) 1 1 1 * Rgen (1 : RatQ) 1 1 1)) 5 := by
  have h := length_t49 (u1 := 2 / 3) (u2 := 2 / 3) (u3 := 2 / 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have e : Rgen (1 : RatQ) 1 1 1 = (9 / 4 : RatQ) • Rt (4 / 9 : RatQ) (2 / 3) (2 / 3) (2 / 3) := by
    refine Quad4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  have e2 : (QCL + (4 / 117 : RatQ) • (Rgen (1 : RatQ) 1 1 1 * Rgen (1 : RatQ) 1 1 1)) = Fb (4 / 9) (2 / 3) (2 / 3) (2 / 3) := by
    unfold Fb
    rw [e, q_smul_sq, q_smul_smul]
    refine congrArg (fun c : RatQ => QCL + c • (Rt (4 / 9) (2 / 3) (2 / 3) (2 / 3) * Rt (4 / 9) (2 / 3) (2 / 3) (2 / 3))) ?_
    decide +kernel
  rw [e2]; exact h

end ChoiLam
