import BlochSupercell.Chebyshev
/-
Theorems Z1-B.1 and Z1-B.2: exact quadrature on root-of-unity orbits, exact node counts, the
supercritical rigidity and finite bounds, and the subcritical infinite-depth witnesses.
-/
universe u

namespace BlochSupercell
open CSemi CRing ORing

/-! ### Rotation orbits -/

section Orbit
variable {K : Type u} [CRing K]

/-- The orbit `(C_k, S_k)` of `(1, 0)` under rotation by `(c, s)`. -/
def rot (c s : K) : Nat → K × K
  | 0 => (1, 0)
  | k + 1 => (c * (rot c s k).1 - s * (rot c s k).2, s * (rot c s k).1 + c * (rot c s k).2)

/-- `C_k`. -/
def cosO (c s : K) (k : Nat) : K := (rot c s k).1
/-- `S_k`. -/
def sinO (c s : K) (k : Nat) : K := (rot c s k).2

/-- `(c, s)` lies on the unit circle and its rotation orbit closes after `m` steps. -/
structure CosSinOrbit (m : Nat) (c s : K) : Prop where
  circle : c ^ 2 + s ^ 2 = 1
  close_cos : cosO c s m = 1
  close_sin : sinO c s m = 0

/-- Sine-free form of a closed orbit: `T_m(c) = 1` and `T_{m+1}(c) = c`. -/
structure ChebOrbit (m : Nat) (c : K) : Prop where
  close : chebT m c = 1
  next : chebT (m + 1) c = c

theorem cosO_zero (c s : K) : cosO c s 0 = 1 := rfl
theorem sinO_zero (c s : K) : sinO c s 0 = 0 := rfl
theorem cosO_succ (c s : K) (k : Nat) : cosO c s (k + 1) = c * cosO c s k - s * sinO c s k := rfl
theorem sinO_succ (c s : K) (k : Nat) : sinO c s (k + 1) = s * cosO c s k + c * sinO c s k := rfl
theorem cosO_one (c s : K) : cosO c s 1 = c := show c * 1 - s * 0 = c from ring_eq [c, s]
theorem sinO_one (c s : K) : sinO c s 1 = s := show s * 1 + c * 0 = s from ring_eq [c, s]

theorem orbit_circle {c s : K} (h : c ^ 2 + s ^ 2 = 1) : ∀ k,
    cosO c s k * cosO c s k + sinO c s k * sinO c s k = 1
  | 0 => show (1 : K) * 1 + 0 * 0 = 1 from ring_eq []
  | k + 1 => by
    have ih := orbit_circle h k
    rw [cosO_succ, sinO_succ]
    exact lc2 [c, s, cosO c s k, sinO c s k] 1 ih
      (cosO c s k * cosO c s k + sinO c s k * sinO c s k) h

theorem cosO_rec {c s : K} (h : c ^ 2 + s ^ 2 = 1) (k : Nat) :
    cosO c s (k + 2) = 2 * c * cosO c s (k + 1) - cosO c s k := by
  rw [cosO_succ c s (k + 1), sinO_succ, cosO_succ]
  exact lc1 [c, s, cosO c s k, sinO c s k] (-(cosO c s k)) h

theorem sinO_rec {c s : K} (h : c ^ 2 + s ^ 2 = 1) (k : Nat) :
    sinO c s (k + 2) = 2 * c * sinO c s (k + 1) - sinO c s k := by
  rw [sinO_succ c s (k + 1), sinO_succ, cosO_succ]
  exact lc1 [c, s, cosO c s k, sinO c s k] (-(sinO c s k)) h

/-- `C_k = T_k(c)`. -/
theorem cosO_eq_chebT {c s : K} (h : c ^ 2 + s ^ 2 = 1) : ∀ k,
    cosO c s k = chebT k c ∧ cosO c s (k + 1) = chebT (k + 1) c
  | 0 => ⟨rfl, cosO_one c s⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := cosO_eq_chebT h k
    refine ⟨h2, ?_⟩
    rw [cosO_rec h, h1, h2, chebT_succ_succ]

/-- Chebyshev product-to-sum, `T_{n+2r} + T_n = 2 T_{n+r} T_r`. -/
theorem chebT_prod (x : K) : ∀ r : Nat,
    (∀ n, chebT (n + r + r) x + chebT n x = 2 * chebT (n + r) x * chebT r x) ∧
    (∀ n, chebT (n + (r + 1) + (r + 1)) x + chebT n x = 2 * chebT (n + (r + 1)) x * chebT (r + 1) x)
  | 0 => by
    refine ⟨fun n => ?_, fun n => ?_⟩
    · show chebT n x + chebT n x = 2 * chebT n x * 1
      exact ring_eq [chebT n x]
    · show 2 * x * chebT (n + 1) x - chebT n x + chebT n x = 2 * chebT (n + 1) x * x
      exact ring_eq [x, chebT (n + 1) x, chebT n x]
  | r + 1 => by
    obtain ⟨h1, h2⟩ := chebT_prod x r
    refine ⟨h2, fun n => ?_⟩
    have a1 := h2 (n + 1)
    have a2 := h1 (n + 2)
    have i0 : ∀ a b : Nat, a + 2 + b = a + b + 2 := fun a b =>
      (Nat.succ_add (a + 1) b).trans (congrArg Nat.succ (Nat.succ_add a b))
    have i2 : n + 1 + (r + 1) = n + r + 2 := congrArg Nat.succ (Nat.succ_add n r)
    have i1 : n + 1 + (r + 1) + (r + 1) = n + r + r + 3 := by
      rw [i2]; exact congrArg Nat.succ (i0 (n + r) r)
    have i4 : n + 2 + r = n + r + 2 := i0 n r
    have i3 : n + 2 + r + r = n + r + r + 2 := by rw [i4]; exact i0 (n + r) r
    have i6 : n + (r + 1 + 1) = n + r + 2 := rfl
    have i5 : n + (r + 1 + 1) + (r + 1 + 1) = n + r + r + 2 + 2 :=
      congrArg (fun k => k + 2) (i0 (n + r) r)
    rw [i1, i2] at a1
    rw [i3, i4] at a2
    rw [i5, i6, chebT_succ_succ (n + r + r + 2), chebT_succ_succ r]
    have e := chebT_succ_succ n x
    exact lc3 [x, chebT (n + r + r + 2 + 1) x, chebT (n + r + r + 2) x, chebT (n + r + 2) x,
      chebT (r + 1) x, chebT r x, chebT (n + 1) x, chebT (n + 2) x, chebT n x]
      (2 * x) a1 (-1) a2 1 e

/-- Cosine product-to-sum on the orbit: `C_{k+r} + C_{k-r} = 2 C_k C_r`. -/
theorem cosO_prod {c s : K} (h : c ^ 2 + s ^ 2 = 1) {k r : Nat} (hr : r ≤ k) :
    cosO c s (k + r) + cosO c s (k - r) = 2 * cosO c s k * cosO c s r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, (cosO_eq_chebT h _).1, (cosO_eq_chebT h _).1, (cosO_eq_chebT h _).1,
    (cosO_eq_chebT h _).1]
  exact (chebT_prod c r).1 n

/-- Composition law `T_j(T_r(x)) = T_{jr}(x)`. -/
theorem chebT_comp (x : K) (r : Nat) : ∀ j : Nat,
    chebT j (chebT r x) = chebT (j * r) x ∧ chebT (j + 1) (chebT r x) = chebT ((j + 1) * r) x
  | 0 => ⟨by rw [Nat.zero_mul]; rfl, by rw [Nat.zero_add, Nat.one_mul]; rfl⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := chebT_comp x r j
    refine ⟨h2, ?_⟩
    have h3 := (chebT_prod x r).1 (j * r)
    have e1 : j * r + r = (j + 1) * r := (Nat.succ_mul j r).symm
    have e2 : (j + 1) * r + r = (j + 1 + 1) * r := (Nat.succ_mul (j + 1) r).symm
    rw [e1, e2] at h3
    rw [chebT_succ_succ, h1, h2]
    exact lc1 [chebT r x, chebT ((j + 1) * r) x, chebT (j * r) x, chebT ((j + 1 + 1) * r) x] (-1) h3

/-- `T_j` and `T_r` commute under composition. -/
theorem chebT_comm (x : K) (j r : Nat) : chebT j (chebT r x) = chebT r (chebT j x) := by
  rw [(chebT_comp x r j).1, (chebT_comp x j r).1, Nat.mul_comm]

/-- A closed cosine-sine orbit is a closed Chebyshev orbit. -/
theorem CosSinOrbit.cheb {m : Nat} {c s : K} (h : CosSinOrbit m c s) : ChebOrbit m c := by
  have h1 := cosO_eq_chebT h.circle m
  refine ⟨by rw [← h1.1]; exact h.close_cos, ?_⟩
  rw [← h1.2, cosO_succ, h.close_cos, h.close_sin]; exact ring_eq [c, s]

theorem ChebOrbit.period {m : Nat} {c : K} (h : ChebOrbit m c) : ∀ k,
    chebT (m + k) c = chebT k c ∧ chebT (m + (k + 1)) c = chebT (k + 1) c
  | 0 => ⟨h.close, h.next⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := ChebOrbit.period h k
    refine ⟨h2, ?_⟩
    show chebT (m + k + 2) c = _
    have h2 : chebT (m + k + 1) c = chebT (k + 1) c := h2
    rw [chebT_succ_succ, h1, h2, chebT_succ_succ]

/-- Reflection `T_{m-k}(c) = T_k(c)` on a closed orbit. -/
theorem ChebOrbit.reflect {m : Nat} {c : K} (h : ChebOrbit m c) {k : Nat} (hk : k ≤ m) :
    chebT (m - k) c = chebT k c := by
  have h1 := (chebT_prod c k).1 (m - k)
  rw [Nat.sub_add_cancel hk, (h.period k).1, h.close] at h1
  exact lc1 [chebT (m - k) c, chebT k c] 1 h1

/-- Every power of a closed orbit is closed with the same period. -/
theorem ChebOrbit.power {m : Nat} {c : K} (h : ChebOrbit m c) (j : Nat) :
    ChebOrbit m (chebT j c) :=
  ⟨by rw [chebT_comm, h.close]; exact (chebT_at_one j).1, by rw [chebT_comm, h.next]⟩

/-- Telescoped truncated Chebyshev sums. -/
theorem chebT_sum (x : K) : ∀ n : Nat,
    (1 - x) * (2 * sumN n (fun r => chebT r x)) = 1 - x - chebT n x + 2 * x * chebT n x
      - chebT (n + 1) x
  | 0 => show (1 - x) * (2 * 0) = 1 - x - 1 + 2 * x * 1 - x from ring_eq [x]
  | n + 1 => by
    have ih := chebT_sum x n
    show (1 - x) * (2 * (sumN n (fun r => chebT r x) + chebT n x)) = _
    rw [chebT_succ_succ]
    exact lc1 [x, sumN n (fun r => chebT r x), chebT n x, chebT (n + 1) x] 1 ih
end Orbit

/-! ### Exact discrete Chebyshev quadrature -/

section Quadrature
variable {K : Type u} [ORing K]

/-- The first `m - 1` nontrivial steps of the orbit avoid `1`. -/
def Primitive (m : Nat) (c : K) : Prop := ∀ j, 1 ≤ j → j < m → chebT j c ≠ 1

/-- The telescoping identity `(1 - C_j) sum_r T_j(C_r) = 0`. -/
theorem cheb_quad_telescope {m : Nat} {c : K} (h : ChebOrbit m c) (j : Nat) :
    (1 - chebT j c) * sumN m (fun r => chebT j (chebT r c)) = 0 := by
  have h1 := chebT_sum (chebT j c) m
  have hp := h.power j
  rw [hp.close, hp.next] at h1
  rw [sumN_congr (fun r _ => chebT_comm c j r)]
  refine eq_zero_of_mul (ne_of_gt (two_pos (K := K))) ?_
  exact lc1 [chebT j c, sumN m (fun r => chebT r (chebT j c))] 1 h1

theorem cheb_quad_core {m : Nat} {c : K} (h : ChebOrbit m c) (hp : Primitive m c) {j : Nat}
    (h1 : 1 ≤ j) (h2 : j < m) : sumN m (fun r => chebT j (chebT r c)) = 0 := by
  refine eq_zero_of_mul (fun e => hp j h1 h2 ?_) (cheb_quad_telescope h j)
  exact lc1 [chebT j c] (-1) e

/-- Exact discrete Chebyshev quadrature on a primitive cosine-sine orbit. -/
theorem cheb_quad_exact {m : Nat} {c s : K} (h : CosSinOrbit m c s)
    (hp : ∀ j, 1 ≤ j → j < m → cosO c s j ≠ 1) {j : Nat} (h1 : 1 ≤ j) (h2 : j < m) :
    sumN m (fun r => chebT j (cosO c s r)) = 0 := by
  have hp' : Primitive m c := fun j h1 h2 => by
    rw [← (cosO_eq_chebT h.circle j).1]; exact hp j h1 h2
  have hq := cheb_quad_core h.cheb hp' h1 h2
  rw [sumN_congr (g := fun r => chebT j (cosO c s r))
    (fun r _ => by rw [(cosO_eq_chebT h.circle r).1])] at hq
  exact hq

theorem meanZeroFrom_quad {m : Nat} {c : K} (h : ChebOrbit m c) (hp : Primitive m c) :
    ∀ (a : List K) (j : Nat), 1 ≤ j → j + a.length ≤ m →
      sumN m (fun r => meanZeroFrom j a (chebT r c)) = 0
  | [], _, _, _ => sumN_zero (fun _ _ => rfl)
  | b :: bs, j, h1, h2 => by
    have h2 : j + (bs.length + 1) ≤ m := h2
    have ih := meanZeroFrom_quad h hp bs (j + 1) (Nat.le_succ_of_le h1)
      (by rw [Nat.succ_add]; exact h2)
    have hq := cheb_quad_core h hp h1
      (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right j bs.length)) h2)
    show sumN m (fun r => b * chebT j (chebT r c) + meanZeroFrom (j + 1) bs (chebT r c)) = 0
    rw [sumN_add, sumN_mul, ih, hq]; exact ring_eq [b]

theorem mean_zero_quad_core {m : Nat} {c : K} (h : ChebOrbit m c) (hp : Primitive m c)
    {a : List K} (ha : a.length < m) : sumN m (fun r => meanZeroEval a (chebT r c)) = 0 :=
  meanZeroFrom_quad h hp a 1 (Nat.le_refl 1) (by rw [Nat.add_comm]; exact ha)

theorem mean_one_quad_core {m : Nat} {c : K} (h : ChebOrbit m c) (hp : Primitive m c)
    {a : List K} (ha : a.length < m) : sumN m (fun r => cosPolyEval a (chebT r c)) = nat m := by
  show sumN m (fun r => 1 + meanZeroEval a (chebT r c)) = nat m
  rw [sumN_add, sumN_const_one, mean_zero_quad_core h hp ha]; exact add_zero' _

/-- Mean-zero quadrature: `sum_r h(C_r) = 0` in degree `< m`. -/
theorem mean_zero_quadrature {m : Nat} {c s : K} (h : CosSinOrbit m c s)
    (hp : ∀ j, 1 ≤ j → j < m → cosO c s j ≠ 1) {a : List K} (ha : a.length < m) :
    sumN m (fun r => meanZeroEval a (cosO c s r)) = 0 := by
  rw [sumN_congr (g := fun r => meanZeroEval a (chebT r c))
    (fun r _ => by rw [(cosO_eq_chebT h.circle r).1])]
  exact mean_zero_quad_core h.cheb
    (fun j h1 h2 => by rw [← (cosO_eq_chebT h.circle j).1]; exact hp j h1 h2) ha

/-- Mean-one quadrature: `sum_r p(C_r) = m` in degree `< m`. -/
theorem mean_one_quadrature {m : Nat} {c s : K} (h : CosSinOrbit m c s)
    (hp : ∀ j, 1 ≤ j → j < m → cosO c s j ≠ 1) {a : List K} (ha : a.length < m) :
    sumN m (fun r => cosPolyEval a (cosO c s r)) = nat m := by
  show sumN m (fun r => 1 + meanZeroEval a (cosO c s r)) = nat m
  rw [sumN_add, sumN_const_one, mean_zero_quadrature h hp ha]; exact add_zero' _

/-- A nonnegative mean-zero polynomial of degree `< m` vanishes on the whole orbit. -/
theorem mean_zero_nonneg_vanish {m : Nat} {c s : K} (h : CosSinOrbit m c s)
    (hp : ∀ j, 1 ≤ j → j < m → cosO c s j ≠ 1) {a : List K} (ha : a.length < m)
    (h0 : ∀ r, r < m → 0 ≤ meanZeroEval a (cosO c s r)) :
    ∀ r, r < m → meanZeroEval a (cosO c s r) = 0 := fun r hr =>
  le_antisymm (by
    have := le_sumN hr h0
    rw [mean_zero_quadrature h hp ha] at this; exact this) (h0 r hr)
end Quadrature

/-! ### Folded rational angles and exact node counts -/

/-- The folded angles `r / m`, `0 ≤ r ≤ m / 2`, as pairs `(r, m)`. -/
def foldedGrid (m : Nat) : List (Nat × Nat) := (List.range (m / 2 + 1)).map (fun r => (r, m))

/-- Equality of rational angles `r / m = r' / m'` in cleared form `r m' = r' m`. -/
def angEq (p q : Nat × Nat) : Bool := p.1 * q.2 == q.1 * p.2

/-- Union of angle lists, dropping angles of the second list already present in the first. -/
def gridUnion (l l' : List (Nat × Nat)) : List (Nat × Nat) :=
  l ++ l'.filter (fun q => !(l.any (angEq q)))

theorem mem_foldedGrid {m : Nat} {q : Nat × Nat} : q ∈ foldedGrid m ↔ q.1 ≤ m / 2 ∧ q.2 = m := by
  constructor
  · intro h
    obtain ⟨r, h1, h2⟩ := List.mem_map.1 h
    rw [← h2]; exact ⟨Nat.le_of_lt_succ (List.mem_range.1 h1), rfl⟩
  · intro h
    exact List.mem_map.2 ⟨q.1, List.mem_range.2 (Nat.lt_succ_of_le h.1), by rw [← h.2]⟩

/-- `|S({m})| = m / 2 + 1`. -/
theorem single_period_node_count (m : Nat) : (foldedGrid m).length = m / 2 + 1 := by
  unfold foldedGrid; rw [List.length_map, List.length_range]

theorem angEq_iff {p q : Nat × Nat} : angEq p q = true ↔ p.1 * q.2 = q.1 * p.2 :=
  ⟨fun h => Nat.eq_of_beq_eq_true h, fun h => (by unfold angEq; rw [h]; exact Nat.beq_refl _)⟩

/-- Two folded angles `r / a` and `t / b` coincide exactly on the grid of `gcd a b`. -/
theorem folded_angle_coincide {a b : Nat} (ha : 1 ≤ a) {r t : Nat} :
    (r ≤ a / 2 ∧ t ≤ b / 2 ∧ r * b = t * a) ↔
      ∃ k, k ≤ Nat.gcd a b / 2 ∧ r = a / Nat.gcd a b * k ∧ t = b / Nat.gcd a b * k := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
  have e1 : a / Nat.gcd a b * Nat.gcd a b = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have e2 : b / Nat.gcd a b * Nat.gcd a b = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hc : Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 :=
    Nat.gcd_div_gcd_div_gcd_of_pos_left ha
  generalize Nat.gcd a b = g at *
  generalize a / g = a' at *
  generalize b / g = b' at *
  subst e1 e2
  have ha' : 0 < a' := by
    cases a' with
    | zero => rw [Nat.zero_mul] at ha; exact absurd ha (by decide)
    | succ n => exact Nat.succ_pos n
  constructor
  · intro ⟨h1, _, h3⟩
    have h4 : r * b' = t * a' := by
      apply Nat.eq_of_mul_eq_mul_right hg
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact h3
    have h5 : a' ∣ r := Nat.Coprime.dvd_of_dvd_mul_right hc ⟨t, by rw [h4, Nat.mul_comm]⟩
    obtain ⟨k, rfl⟩ := h5
    refine ⟨k, ?_, rfl, ?_⟩
    · have h6 : a' * k * 2 ≤ a' * g := (Nat.le_div_iff_mul_le (by decide)).1 h1
      rw [Nat.mul_assoc] at h6
      exact (Nat.le_div_iff_mul_le (by decide)).2 (Nat.le_of_mul_le_mul_left h6 ha')
    · apply Nat.eq_of_mul_eq_mul_right ha'
      rw [← h4, Nat.mul_assoc, Nat.mul_comm k b', ← Nat.mul_assoc, Nat.mul_comm a' b',
        Nat.mul_assoc, Nat.mul_comm a' k, ← Nat.mul_assoc]
  · intro ⟨k, h1, h2, h3⟩
    subst h2 h3
    have h1 : k * 2 ≤ g := (Nat.le_div_iff_mul_le (by decide)).1 h1
    refine ⟨(Nat.le_div_iff_mul_le (by decide)).2 ?_, (Nat.le_div_iff_mul_le (by decide)).2 ?_, ?_⟩
    · rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
    · rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
    · rw [Nat.mul_mul_mul_comm a' k, Nat.mul_mul_mul_comm b' k, Nat.mul_comm a' b']

theorem filter_not_length {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.filter (fun x => !(p x))).length + (l.filter p).length = l.length
  | [] => rfl
  | x :: l => by
    have ih := filter_not_length p l
    cases h : p x with
    | true =>
      have e : (!(p x)) = false := by rw [h]; rfl
      rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (p := fun x => !(p x))
        (fun h' => Bool.false_ne_true (e.symm.trans h'))]
      show _ + (_ + 1) = _ + 1
      rw [← Nat.add_assoc, ih]
    | false =>
      have e : (!(p x)) = true := by rw [h]; rfl
      rw [List.filter_cons_of_neg (fun h' => Bool.false_ne_true (h.symm.trans h')),
        List.filter_cons_of_pos (p := fun x => !(p x)) e]
      show _ + 1 + _ = _ + 1
      rw [Nat.add_right_comm, ih]

/-- The number of multiples of `d` in `{0, ..., n}` is `n / d + 1`. -/
theorem count_multiples {d : Nat} (hd : 0 < d) (n : Nat) :
    ((List.range (n + 1)).filter (fun t => decide (d ∣ t))).length = n / d + 1 := by
  have key : ∃ q, ((List.range (n + 1)).filter (fun t => decide (d ∣ t))).length = q + 1 ∧
      q * d ≤ n ∧ n < (q + 1) * d := by
    induction n with
    | zero =>
      refine ⟨0, ?_, by rw [Nat.zero_mul]; exact Nat.le_refl 0, by rw [Nat.zero_add, Nat.one_mul]; exact hd⟩
      show ((0 :: List.nil).filter (fun t => decide (d ∣ t))).length = 1
      rw [List.filter_cons_of_pos (p := fun t => decide (d ∣ t)) (decide_eq_true (Nat.dvd_zero d))]; rfl
    | succ n ih =>
      obtain ⟨q, h1, h2, h3⟩ := ih
      rw [List.range_succ, List.filter_append, List.length_append, h1]
      by_cases h : d ∣ n + 1
      · obtain ⟨k, hk⟩ := h
        have hk1 : k ≤ q + 1 := Nat.le_of_mul_le_mul_left
          (by rw [← hk, Nat.mul_comm d]; exact h3) hd
        have hk2 : q < k := Nat.lt_of_not_ge (fun hle => by
          have h4 := Nat.mul_le_mul_left d hle
          rw [← hk, Nat.mul_comm d] at h4
          exact Nat.not_succ_le_self n (Nat.le_trans h4 h2))
        have hk3 : k = q + 1 := Nat.le_antisymm hk1 hk2
        subst hk3
        refine ⟨q + 1, ?_, ?_, ?_⟩
        · rw [List.filter_cons_of_pos (p := fun t => decide (d ∣ t))
            (decide_eq_true (⟨q + 1, hk⟩ : d ∣ n + 1))]; rfl
        · rw [hk, Nat.mul_comm]; exact Nat.le_refl _
        · rw [hk, Nat.succ_mul (q + 1), Nat.mul_comm d]; exact Nat.lt_add_of_pos_right hd
      · refine ⟨q, ?_, Nat.le_succ_of_le h2, ?_⟩
        · rw [List.filter_cons_of_neg (p := fun t => decide (d ∣ t))
            (fun h' => h (of_decide_eq_true h'))]; rfl
        · refine Nat.lt_of_le_of_ne h3 (fun e => h ⟨q + 1, ?_⟩)
          rw [Nat.mul_comm]; exact e
  obtain ⟨q, h1, h2, h3⟩ := key
  have h4 : n / d = q := Nat.le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).2 h3)) ((Nat.le_div_iff_mul_le hd).2 h2)
  rw [h1, h4]

/-- Exact union size of two folded grids, by inclusion-exclusion on the gcd grid. -/
theorem two_period_node_count {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (gridUnion (foldedGrid a) (foldedGrid b)).length = a / 2 + b / 2 - Nat.gcd a b / 2 + 1 := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
  have hb' : 0 < b / Nat.gcd a b := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
  have hq : ∀ t, t ∈ List.range (b / 2 + 1) →
      ((foldedGrid a).any (angEq (t, b))) = decide (b / Nat.gcd a b ∣ t) := by
    intro t ht
    have ht := Nat.le_of_lt_succ (List.mem_range.1 ht)
    by_cases h : b / Nat.gcd a b ∣ t
    · rw [decide_eq_true h]
      obtain ⟨k, hk⟩ := h
      have hk2 : k ≤ Nat.gcd a b / 2 := by
        refine (Nat.le_div_iff_mul_le (by decide)).2 (Nat.le_of_mul_le_mul_left ?_ hb')
        have h1 := (Nat.le_div_iff_mul_le (by decide)).1 ht
        rw [hk] at h1
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_right a b), ← Nat.mul_assoc]; exact h1
      obtain ⟨h1, _, h3⟩ := (folded_angle_coincide ha).2 ⟨k, hk2, rfl, hk⟩
      exact List.any_eq_true.2 ⟨(a / Nat.gcd a b * k, a), mem_foldedGrid.2 ⟨h1, rfl⟩,
        angEq_iff.2 h3.symm⟩
    · rw [decide_eq_false h]
      cases hc : (foldedGrid a).any (angEq (t, b)) with
      | false => rfl
      | true =>
        obtain ⟨p, hp1, hp2⟩ := List.any_eq_true.1 hc
        have hp3 := mem_foldedGrid.1 hp1
        have hp4 : t * p.2 = p.1 * b := angEq_iff.1 hp2
        rw [hp3.2] at hp4
        obtain ⟨k, _, _, h5⟩ := (folded_angle_coincide ha).1 ⟨hp3.1, ht, hp4.symm⟩
        exact absurd ⟨k, h5⟩ h
  have h1 : ((foldedGrid b).filter (fun q => (foldedGrid a).any (angEq q))).length
      = Nat.gcd a b / 2 + 1 := by
    rw [show foldedGrid b = (List.range (b / 2 + 1)).map (fun r => (r, b)) from rfl,
      List.filter_map, List.length_map]
    rw [List.filter_congr (p := (fun q => (foldedGrid a).any (angEq q)) ∘ fun r => (r, b))
      (q := fun t => decide (b / Nat.gcd a b ∣ t)) hq, count_multiples hb']
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2, ← Nat.div_div_eq_div_mul]
    have e2 : b / (b / Nat.gcd a b) = Nat.gcd a b := by
      refine Nat.div_eq_of_eq_mul_right hb' ?_
      exact (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
    rw [e2]
  have h2 := filter_not_length (fun q => (foldedGrid a).any (angEq q)) (foldedGrid b)
  rw [h1, single_period_node_count] at h2
  unfold gridUnion
  rw [List.length_append, single_period_node_count]
  omega

/-- Adjacent periods `{P - 1, P}` have exactly `P` distinct folded nodes. -/
theorem adjacent_pair_node_count {P : Nat} (hP : 2 ≤ P) :
    (gridUnion (foldedGrid (P - 1)) (foldedGrid P)).length = P := by
  have hg : Nat.gcd (P - 1) P = 1 := by
    have h1 : Nat.gcd (P - 1) P ∣ (P - 1) + 1 := by
      rw [Nat.sub_add_cancel (Nat.le_of_succ_le hP)]; exact Nat.gcd_dvd_right _ _
    exact Nat.dvd_one.1 ((Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).1 h1)
  rw [two_period_node_count (by omega) (by omega), hg]; omega

theorem range_pairwise : ∀ n : Nat, (List.range n).Pairwise (fun a b => a ≠ b)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [List.range_succ]
    refine List.pairwise_append.2 ⟨range_pairwise n, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb e
    rw [List.mem_singleton.1 hb] at e
    rw [e] at ha; exact Nat.lt_irrefl _ (List.mem_range.1 ha)

/-- All angles of a union of folded grids are pairwise distinct. -/
theorem gridUnion_distinct {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (gridUnion (foldedGrid a) (foldedGrid b)).Pairwise (fun p q => p.1 * q.2 ≠ q.1 * p.2) := by
  have h1 : ∀ m, 1 ≤ m → (foldedGrid m).Pairwise (fun p q => p.1 * q.2 ≠ q.1 * p.2) := by
    intro m hm
    refine List.pairwise_map.2 ((range_pairwise _).imp ?_)
    intro r t h e
    exact h (Nat.eq_of_mul_eq_mul_right hm e)
  refine List.pairwise_append.2 ⟨h1 a ha, (h1 b hb).filter _, ?_⟩
  intro p hp q hq e
  have h2 := (List.mem_filter.1 hq).2
  have h3 : (foldedGrid a).any (angEq q) = true := List.any_eq_true.2 ⟨p, hp, angEq_iff.2 e.symm⟩
  rw [h3] at h2; exact nomatch h2

/-! ### Cosine maps and screens -/

/-- The rational angle `r / m`, in turns. -/
def ratAngle (r m : Nat) : Rat := if h : 0 < m then mkQ (r : Int) m h else ratNat 0

theorem ratAngle_rep (r : Nat) {m : Nat} (h : 0 < m) : Rep (ratAngle r m) (r : Int) m := by
  unfold ratAngle; rw [dite_eq_left h]; exact mkQ_rep _ _ _

theorem ratAngle_lt {r m r' m' : Nat} (h : 0 < m) (h' : 0 < m') (hr : r * m' < r' * m) :
    ratAngle r m < ratAngle r' m' :=
  ((ratAngle_rep r h).lt_iff (ratAngle_rep r' h')).2 (Int.ofNat_lt.2 hr)

theorem ratAngle_eq {r m r' m' : Nat} (h : 0 < m) (h' : 0 < m') (hr : r * m' = r' * m) :
    ratAngle r m = ratAngle r' m' :=
  Rep.uniq (ratAngle_rep r h) (ratAngle_rep r' h') (congrArg Int.ofNat hr)

theorem ratAngle_le {r m r' m' : Nat} (h : 0 < m) (h' : 0 < m') (hr : r * m' ≤ r' * m) :
    ratAngle r m ≤ ratAngle r' m' := by
  cases Nat.lt_or_eq_of_le hr with
  | inl hl => exact (rat_le_iff _ _).2 (.inl (ratAngle_lt h h' hl))
  | inr he => exact (rat_le_iff _ _).2 (.inr (ratAngle_eq h h' he))

section Screen
variable {K : Type u} [ORing K]

/-- `φ` behaves like `x ↦ cos (2 pi x)` on `[0, 1/2]`: strictly decreasing from `1` to `-1`. -/
structure CosMap (φ : Rat → K) : Prop where
  anti : ∀ x y : Rat, ratAngle 0 1 ≤ x → x < y → y ≤ ratAngle 1 2 → φ y < φ x
  zero : φ (ratAngle 0 1) = 1
  half : φ (ratAngle 1 2) = -1

/-- The values `φ (r / m)` are the first half of a closed orbit with step cosine `c`. -/
structure ScreenPeriod (φ : Rat → K) (m : Nat) (c : K) : Prop where
  orbit : ChebOrbit m c
  node : ∀ r, r ≤ m / 2 → φ (ratAngle r m) = chebT r c

/-- `f` is nonnegative on the folded cosine screen `S({m})`. -/
def Passes (φ : Rat → K) (m : Nat) (f : K → K) : Prop :=
  ∀ r, r ≤ m / 2 → 0 ≤ f (φ (ratAngle r m))

/-- The distinct cosine nodes of `S({a, b})`, enumerated through `gridUnion`. -/
def twoNodes (φ : Rat → K) (a b : Nat) (i : Nat) : K :=
  φ (ratAngle (((gridUnion (foldedGrid a) (foldedGrid b))[i]?).getD (0, 1)).1
    (((gridUnion (foldedGrid a) (foldedGrid b))[i]?).getD (0, 1)).2)

/-- A cosine-sine orbit supplies the sine-free screen data. -/
theorem ScreenPeriod.of_cosSin {φ : Rat → K} {m : Nat} {c s : K} (h : CosSinOrbit m c s)
    (hn : ∀ r, r ≤ m / 2 → φ (ratAngle r m) = cosO c s r) : ScreenPeriod φ m c :=
  ⟨h.cheb, fun r hr => by rw [hn r hr, (cosO_eq_chebT h.circle r).1]⟩

theorem CosMap.lt {φ : Rat → K} (hφ : CosMap φ) {r m r' m' : Nat} (h : 0 < m) (h' : 0 < m')
    (hr : r * m' < r' * m) (hr' : r' ≤ m' / 2) : φ (ratAngle r' m') < φ (ratAngle r m) := by
  refine hφ.anti _ _ (ratAngle_le Nat.one_pos h ?_) (ratAngle_lt h h' hr)
    (ratAngle_le h' (by decide) ?_)
  · rw [Nat.zero_mul]; exact Nat.zero_le _
  · rw [Nat.one_mul]; exact (Nat.le_div_iff_mul_le (by decide)).1 hr'

theorem CosMap.zero' {φ : Rat → K} (hφ : CosMap φ) {m : Nat} (h : 0 < m) :
    φ (ratAngle 0 m) = 1 := by
  rw [ratAngle_eq (r' := 0) (m' := 1) h Nat.one_pos (by rw [Nat.zero_mul, Nat.zero_mul])]
  exact hφ.zero

/-- Folded nodes lie in `[-1, 1]`. -/
theorem CosMap.range {φ : Rat → K} (hφ : CosMap φ) {r m : Nat} (h : 0 < m) (hr : r ≤ m / 2) :
    -1 ≤ φ (ratAngle r m) ∧ φ (ratAngle r m) ≤ 1 := by
  have hr2 := (Nat.le_div_iff_mul_le (by decide)).1 hr
  constructor
  · cases Nat.lt_or_eq_of_le hr2 with
    | inl hl =>
      rw [← hφ.half]
      exact le_of_lt (hφ.lt h (by decide) (by rw [Nat.one_mul]; exact hl) (by decide))
    | inr he =>
      rw [ratAngle_eq (r' := 1) (m' := 2) h (by decide) (by rw [Nat.one_mul]; exact he), hφ.half]
      exact le_refl _
  · cases r with
    | zero => rw [hφ.zero' h]; exact le_refl _
    | succ r =>
      rw [← hφ.zero' h]
      refine le_of_lt (hφ.lt h h ?_ hr)
      rw [Nat.zero_mul]; exact Nat.mul_pos (Nat.succ_pos r) h

/-- Strict monotonicity makes the orbit primitive. -/
theorem ScreenPeriod.primitive {φ : Rat → K} (hφ : CosMap φ) {m : Nat} {c : K}
    (h : ScreenPeriod φ m c) : Primitive m c := by
  have key : ∀ j, 1 ≤ j → j ≤ m / 2 → chebT j c ≠ 1 := fun j h1 h2 => by
    have hm : 0 < m := by omega
    rw [← h.node j h2, ← hφ.zero' hm]
    refine ne_of_lt (hφ.lt hm hm ?_ h2)
    rw [Nat.zero_mul]; exact Nat.mul_pos h1 hm
  intro j h1 h2
  cases Nat.lt_or_ge (m / 2) j with
  | inr h3 => exact key j h1 h3
  | inl h3 =>
    rw [← h.orbit.reflect (Nat.le_of_lt h2)]
    exact key (m - j) (by omega) (by omega)

/-- Screen nonnegativity extends from the folded half to the full orbit. -/
theorem Passes.orbit {φ : Rat → K} {m : Nat} {c : K} (h : ScreenPeriod φ m c) {f : K → K}
    (hf : Passes φ m f) : ∀ r, r < m → 0 ≤ f (chebT r c) := by
  intro r hr
  cases Nat.lt_or_ge (m / 2) r with
  | inr h3 => rw [← h.node r h3]; exact hf r h3
  | inl h3 =>
    rw [← h.orbit.reflect (Nat.le_of_lt hr), ← h.node (m - r) (by omega)]
    exact hf (m - r) (by omega)

/-- Quadrature bounds: a mean-one polynomial of degree `< m` passing `{m}` is `≤ m` at its nodes. -/
theorem node_value_bounds {φ : Rat → K} (hφ : CosMap φ) {m : Nat} {c : K}
    (h : ScreenPeriod φ m c) {a : List K} (ha : a.length < m) (hf : Passes φ m (cosPolyEval a))
    {r : Nat} (hr : r ≤ m / 2) : 0 ≤ cosPolyEval a (φ (ratAngle r m)) ∧
      cosPolyEval a (φ (ratAngle r m)) ≤ nat m := by
  refine ⟨hf r hr, ?_⟩
  rw [h.node r hr, ← mean_one_quad_core h.orbit (h.primitive hφ) ha]
  exact le_sumN (f := fun r => cosPolyEval a (chebT r c)) (by omega) (hf.orbit h)

/-- A mean-zero polynomial of degree `< m` that is nonnegative on `S({m})` vanishes there. -/
theorem node_value_zero {φ : Rat → K} (hφ : CosMap φ) {m : Nat} {c : K}
    (h : ScreenPeriod φ m c) {a : List K} (ha : a.length < m) (hf : Passes φ m (meanZeroEval a))
    {r : Nat} (hr : r ≤ m / 2) : meanZeroEval a (φ (ratAngle r m)) = 0 := by
  refine le_antisymm ?_ (hf r hr)
  rw [h.node r hr, ← mean_zero_quad_core h.orbit (h.primitive hφ) ha]
  exact le_sumN (f := fun r => meanZeroEval a (chebT r c)) (by omega) (hf.orbit h)

/-- Every enumerated node is a genuine folded node of period `a` or `b`. -/
theorem twoNodes_spec {K : Type u} (φ : Rat → K) {a b i : Nat}
    (hi : i < (gridUnion (foldedGrid a) (foldedGrid b)).length) :
    ∃ r m, (m = a ∨ m = b) ∧ r ≤ m / 2 ∧ twoNodes φ a b i = φ (ratAngle r m) := by
  have hm := List.getElem_mem hi
  have e : twoNodes φ a b i = φ (ratAngle ((gridUnion (foldedGrid a) (foldedGrid b))[i]).1
      ((gridUnion (foldedGrid a) (foldedGrid b))[i]).2) := by
    unfold twoNodes; rw [List.getElem?_eq_getElem hi]; rfl
  generalize (gridUnion (foldedGrid a) (foldedGrid b))[i] = q at *
  cases List.mem_append.1 hm with
  | inl h =>
    have h := mem_foldedGrid.1 h
    exact ⟨q.1, q.2, .inl h.2, by rw [h.2]; exact h.1, e⟩
  | inr h =>
    have h := mem_foldedGrid.1 (List.mem_filter.1 h).1
    exact ⟨q.1, q.2, .inr h.2, by rw [h.2]; exact h.1, e⟩

/-- Injectivity of the cosine map turns distinct angles into distinct nodes. -/
theorem twoNodes_distinct {φ : Rat → K} (hφ : CosMap φ) {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Distinct (gridUnion (foldedGrid a) (foldedGrid b)).length (twoNodes φ a b) := by
  intro i j hij hj
  have hi := Nat.lt_trans hij hj
  have hp := List.pairwise_iff_getElem.1 (gridUnion_distinct ha hb) i j hi hj hij
  have e : ∀ i (hi : i < (gridUnion (foldedGrid a) (foldedGrid b)).length),
      twoNodes φ a b i = φ (ratAngle ((gridUnion (foldedGrid a) (foldedGrid b))[i]).1
      ((gridUnion (foldedGrid a) (foldedGrid b))[i]).2) ∧
      0 < ((gridUnion (foldedGrid a) (foldedGrid b))[i]).2 ∧
      ((gridUnion (foldedGrid a) (foldedGrid b))[i]).1 ≤
        ((gridUnion (foldedGrid a) (foldedGrid b))[i]).2 / 2 := by
    intro i hi
    refine ⟨by unfold twoNodes; rw [List.getElem?_eq_getElem hi]; rfl, ?_⟩
    have hm := List.getElem_mem hi
    generalize (gridUnion (foldedGrid a) (foldedGrid b))[i] = q at *
    cases List.mem_append.1 hm with
    | inl h =>
      have h := mem_foldedGrid.1 h
      rw [h.2]; exact ⟨ha, h.1⟩
    | inr h =>
      have h := mem_foldedGrid.1 (List.mem_filter.1 h).1
      rw [h.2]; exact ⟨hb, h.1⟩
  obtain ⟨e1, p1, q1⟩ := e i hi
  obtain ⟨e2, p2, q2⟩ := e j hj
  rw [e1, e2]
  generalize (gridUnion (foldedGrid a) (foldedGrid b))[i] = p at *
  generalize (gridUnion (foldedGrid a) (foldedGrid b))[j] = q at *
  cases Nat.lt_or_gt_of_ne hp with
  | inl h => exact ne_of_gt (hφ.lt p1 p2 h q2)
  | inr h => exact ne_of_lt (hφ.lt p2 p1 h q1)

/-! ### Supercritical rigidity -/

/-- General two-period rigidity: no nonzero mean-zero ray survives the screen `{a, b}`. -/
theorem two_period_supercritical_no_ray {φ : Rat → K} (hφ : CosMap φ) {d a b : Nat} {ca cb : K}
    (hA : ScreenPeriod φ a ca) (hB : ScreenPeriod φ b cb) (hda : d < a) (hdb : d < b)
    (hcount : d ≤ a / 2 + b / 2 - Nat.gcd a b / 2) {h : List K} (hh : h.length ≤ d)
    (pa : Passes φ a (meanZeroEval h)) (pb : Passes φ b (meanZeroEval h)) (t : K) :
    meanZeroEval h t = 0 := by
  have hlen := two_period_node_count (a := a) (b := b) (by omega) (by omega)
  have hD := twoNodes_distinct hφ (a := a) (b := b) (by omega) (by omega)
  refine isPoly_vanish (meanZeroEval_isPoly hh) (x := twoNodes φ a b)
    (fun i j hij hj => hD i j hij (by omega)) (fun i hi => ?_) t
  obtain ⟨r, m, hm, hr, e⟩ := twoNodes_spec φ (a := a) (b := b) (i := i) (by omega)
  rw [e]
  cases hm with
  | inl hm => subst hm; exact node_value_zero hφ hA (by omega) pa hr
  | inr hm => subst hm; exact node_value_zero hφ hB (by omega) pb hr

/-- Adjacent periods `{P - 1, P}` with `P ≥ d + 2` carry no nonzero ray. -/
theorem adjacent_supercritical_no_ray {φ : Rat → K} (hφ : CosMap φ) {d P : Nat} {c c' : K}
    (hA : ScreenPeriod φ (P - 1) c) (hB : ScreenPeriod φ P c') (hP : d + 2 ≤ P)
    {h : List K} (hh : h.length ≤ d) (pa : Passes φ (P - 1) (meanZeroEval h))
    (pb : Passes φ P (meanZeroEval h)) (t : K) : meanZeroEval h t = 0 := by
  have h1 := adjacent_pair_node_count (P := P) (by omega)
  rw [two_period_node_count (by omega) (by omega)] at h1
  exact two_period_supercritical_no_ray hφ hA hB (by omega) (by omega) (by omega) hh pa pb t

/-- A single period `P ≥ 2 d` carries no nonzero ray. -/
theorem single_supercritical_no_ray {φ : Rat → K} (hφ : CosMap φ) {d P : Nat} {c : K}
    (hP1 : 1 ≤ P) (hA : ScreenPeriod φ P c) (hP : 2 * d ≤ P) {h : List K} (hh : h.length ≤ d)
    (pa : Passes φ P (meanZeroEval h)) (t : K) : meanZeroEval h t = 0 :=
  two_period_supercritical_no_ray hφ hA hA (by omega) (by omega)
    (by rw [Nat.gcd_self]; omega) hh pa pa t

/-! ### Degree one -/

/-- Degree one: `p(1) ≥ 0` and `p(-1) ≥ 0` force `p ≥ 0` on all of `[-1, 1]`. -/
theorem deg1_exact_zero_depth {c : List K} (hc : c.length ≤ 1) (h1 : 0 ≤ cosPolyEval c 1)
    (h2 : 0 ≤ cosPolyEval c (-1)) {t : K} (ht : -1 ≤ t ∧ t ≤ 1) : 0 ≤ cosPolyEval c t := by
  match c, hc with
  | [], _ => exact le_shift [] (zero_le_one (K := K)) |> fun (h : (0 : K) ≤ 1 + 0) => h
  | [a], _ =>
    have h1 : 0 ≤ 1 + (a * 1 + 0) := h1
    have h2 : 0 ≤ 1 + (a * -1 + 0) := h2
    show 0 ≤ 1 + (a * t + 0)
    refine nonneg_of_mul two_pos ?_
    exact le_shift [a, t] (add_nonneg (mul_nonneg (sub_nonneg ht.1) h1)
      (mul_nonneg (sub_nonneg ht.2) h2))
  | _ :: _ :: _, h => exact absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)

/-- The depth `0` in degree one is attained, by `1 + T_1` at `t = -1`. -/
theorem deg1_zero_attained : cosPolyEval [(1 : K)] 1 = 2 ∧ cosPolyEval [(1 : K)] (-1) = 0 :=
  ⟨show (1 : K) + (1 * 1 + 0) = 2 from ring_eq [], show (1 : K) + (1 * -1 + 0) = 0 from ring_eq []⟩

/-- Scope boundary: a single odd period does not contain the node `-1`. On `S({3}) = {1, -1/2}`
the curve `1 + 2 T_1` passes and still equals `-1` at `t = -1`. -/
theorem deg1_single_period3_counterexample {h : K} (hh : 2 * h = 1) :
    cosPolyEval [(2 : K)] 1 = 3 ∧ cosPolyEval [(2 : K)] (-h) = 0 ∧ cosPolyEval [(2 : K)] (-1) = -1 :=
  ⟨show (1 : K) + (2 * 1 + 0) = 3 from ring_eq [],
   show (1 : K) + (2 * -h + 0) = 0 from lc1 [h] (-1) hh,
   show (1 : K) + (2 * -1 + 0) = -1 from ring_eq []⟩
end Screen

section FiniteBound
variable {K : Type u} [OField K]

/-- Constructive finite depth bound for a general two-period screen. -/
theorem two_period_supercritical_finite_bound {φ : Rat → K} (hφ : CosMap φ) {d a b : Nat}
    {ca cb : K} (hA : ScreenPeriod φ a ca) (hB : ScreenPeriod φ b cb) (hda : d < a) (hdb : d < b)
    (hcount : d ≤ a / 2 + b / 2 - Nat.gcd a b / 2) {p : List K} (hp : p.length ≤ d)
    (pa : Passes φ a (cosPolyEval p)) (pb : Passes φ b (cosPolyEval p)) {t : K}
    (ht : -1 ≤ t ∧ t ≤ 1) :
    -(lagrangeBound (d + 1) (twoNodes φ a b) (nat (Nat.max a b))) ≤ cosPolyEval p t := by
  have hlen := two_period_node_count (a := a) (b := b) (by omega) (by omega)
  have hD := twoNodes_distinct hφ (a := a) (b := b) (by omega) (by omega)
  have mono : ∀ {m n : Nat}, m ≤ n → (nat m : K) ≤ nat n := by
    intro m n h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [nat_add]; exact le_shift [nat m, (nat k : K)] (nat_nonneg k)
  refine lagrange_lower_bound (cosPolyEval_isPoly hp)
    (fun i j hij hj => hD i j hij (by omega)) (fun i hi => ?_) (fun i hi => ?_) ht
  · obtain ⟨r, m, hm, hr, e⟩ := twoNodes_spec φ (a := a) (b := b) (i := i) (by omega)
    rw [e]; exact hφ.range (by omega) hr
  · obtain ⟨r, m, hm, hr, e⟩ := twoNodes_spec φ (a := a) (b := b) (i := i) (by omega)
    rw [e]
    cases hm with
    | inl hm =>
      subst hm
      have h := node_value_bounds hφ hA (by omega) pa hr
      exact ⟨h.1, le_trans h.2 (mono (Nat.le_max_left _ _))⟩
    | inr hm =>
      subst hm
      have h := node_value_bounds hφ hB (by omega) pb hr
      exact ⟨h.1, le_trans h.2 (mono (Nat.le_max_right _ _))⟩

/-- Constructive finite depth bound for `{P - 1, P}`, `P ≥ d + 2`. -/
theorem adjacent_supercritical_finite_bound {φ : Rat → K} (hφ : CosMap φ) {d P : Nat} {c c' : K}
    (hA : ScreenPeriod φ (P - 1) c) (hB : ScreenPeriod φ P c') (hP : d + 2 ≤ P)
    {p : List K} (hp : p.length ≤ d) (pa : Passes φ (P - 1) (cosPolyEval p))
    (pb : Passes φ P (cosPolyEval p)) {t : K} (ht : -1 ≤ t ∧ t ≤ 1) :
    -(lagrangeBound (d + 1) (twoNodes φ (P - 1) P) (nat P)) ≤ cosPolyEval p t := by
  have h1 := adjacent_pair_node_count (P := P) (by omega)
  rw [two_period_node_count (by omega) (by omega)] at h1
  have h2 := two_period_supercritical_finite_bound hφ hA hB (by omega) (by omega) (by omega)
    hp pa pb ht
  rw [show Nat.max (P - 1) P = P from Nat.max_eq_right (Nat.sub_le P 1)] at h2
  exact h2

/-- Constructive finite depth bound for a single period `P ≥ 2 d`. -/
theorem single_supercritical_finite_bound {φ : Rat → K} (hφ : CosMap φ) {d P : Nat} {c : K}
    (hP1 : 1 ≤ P) (hA : ScreenPeriod φ P c) (hP : 2 * d ≤ P) {p : List K} (hp : p.length ≤ d)
    (pa : Passes φ P (cosPolyEval p)) {t : K} (ht : -1 ≤ t ∧ t ≤ 1) :
    -(lagrangeBound (d + 1) (twoNodes φ P P) (nat P)) ≤ cosPolyEval p t := by
  have h2 := two_period_supercritical_finite_bound hφ hA hA (by omega) (by omega)
    (by rw [Nat.gcd_self]; omega) hp pa pa ht
  rw [show Nat.max P P = P from Nat.max_self P] at h2
  exact h2
end FiniteBound

/-! ### Subcritical witnesses -/

section CoefLists
variable {K : Type u} [CRing K]

/-- Coefficient list `[f j, f (j+1), ..., f (j+n-1)]`. -/
def coefList (f : Nat → K) (j : Nat) : Nat → List K
  | 0 => []
  | n + 1 => f j :: coefList f (j + 1) n

theorem coefList_length {K : Type u} (f : Nat → K) : ∀ (n j : Nat), (coefList f j n).length = n
  | 0, _ => rfl
  | n + 1, j => congrArg Nat.succ (coefList_length f n (j + 1))

theorem coefList_eval (f : Nat → K) (t : K) : ∀ (n j : Nat),
    meanZeroFrom j (coefList f j n) t = sumN n (fun i => f (j + i) * chebT (j + i) t)
  | 0, _ => rfl
  | n + 1, j => by
    rw [sumN_shift]
    show f j * chebT j t + meanZeroFrom (j + 1) (coefList f (j + 1) n) t = _
    rw [coefList_eval f t n (j + 1)]
    exact congrArg (f j * chebT j t + ·)
      (sumN_congr (fun i _ => by rw [Nat.add_right_comm, Nat.add_assoc]))

theorem meanZeroFrom_add (t : K) : ∀ (a b : List K) (j : Nat),
    meanZeroFrom j (polyAdd a b) t = meanZeroFrom j a t + meanZeroFrom j b t
  | [], _, _ => (zero_add _).symm
  | _ :: _, [], _ => (add_zero' _).symm
  | a :: as, b :: bs, j => by
    show (a + b) * chebT j t + meanZeroFrom (j + 1) (polyAdd as bs) t = (a * chebT j t + meanZeroFrom (j + 1) as t) + (b * chebT j t + meanZeroFrom (j + 1) bs t)
    rw [meanZeroFrom_add t as bs]
    exact ring_eq [a, b, chebT j t, meanZeroFrom (j + 1) as t, meanZeroFrom (j + 1) bs t]

/-- Coefficients of the single harmonic `T_n`, `n ≥ 1`. -/
def unitCoef (n : Nat) : List K := coefList (fun i => if i = n then 1 else 0) 1 n

theorem unitCoef_length (n : Nat) : (unitCoef n : List K).length = n := coefList_length _ _ _

theorem unitCoef_eval {n : Nat} (hn : 1 ≤ n) (t : K) :
    meanZeroEval (unitCoef n) t = chebT n t := by
  show meanZeroFrom 1 (coefList _ 1 n) t = _
  rw [coefList_eval, sumN_single (i := n - 1) (by omega) (fun j hj hne => by
    show (if 1 + j = n then (1 : K) else 0) * chebT (1 + j) t = 0
    rw [ite_eq_right (by omega)]; exact zero_mul _)]
  show (if 1 + (n - 1) = n then (1 : K) else 0) * chebT (1 + (n - 1)) t = _
  rw [show 1 + (n - 1) = n by omega, ite_eq_left rfl]; exact one_mul _

/-- Coefficients of `T_d - T_e`. -/
def diffCoef (d e : Nat) : List K := polyAdd (unitCoef d) (polySmul (-1) (unitCoef e))

theorem diffCoef_length {d e : Nat} (h : e ≤ d) : (diffCoef d e : List K).length ≤ d :=
  polyAdd_length (by rw [unitCoef_length]; exact Nat.le_refl d)
    (by rw [polySmul_length, unitCoef_length]; exact h)

theorem diffCoef_eval {d e : Nat} (hd : 1 ≤ d) (he : 1 ≤ e) (t : K) :
    meanZeroEval (diffCoef d e) t = chebT d t - chebT e t := by
  show meanZeroFrom 1 (polyAdd _ _) t = _
  rw [meanZeroFrom_add, meanZeroFrom_smul]
  show meanZeroEval (unitCoef d) t + (-1) * meanZeroEval (unitCoef e) t = _
  rw [unitCoef_eval hd, unitCoef_eval he]; exact ring_eq [chebT d t, chebT e t]

/-- The Farey kernel `w_P(t) = - sum_{k=1}^{P-1} S_k T_k(t)`. -/
def fareyKernel (P : Nat) (c s t : K) : K :=
  -(sumN (P - 1) (fun k => sinO c s (k + 1) * chebT (k + 1) t))

/-- Coefficients of the Farey kernel. -/
def fareyCoef (P : Nat) (c s : K) : List K := coefList (fun k => -(sinO c s k)) 1 (P - 1)

theorem fareyCoef_length (P : Nat) (c s : K) : (fareyCoef P c s).length = P - 1 :=
  coefList_length _ _ _

/-- The Farey kernel is a mean-zero cosine polynomial of degree `≤ P - 1`. -/
theorem fareyCoef_eval (P : Nat) (c s t : K) :
    meanZeroEval (fareyCoef P c s) t = fareyKernel P c s t := by
  show meanZeroFrom 1 (coefList _ 1 (P - 1)) t = _
  rw [coefList_eval]
  rw [sumN_congr (g := fun k => (-1) * (sinO c s (k + 1) * chebT (k + 1) t)) (fun i _ => by
    rw [Nat.add_comm 1 i]; exact ring_eq [sinO c s (i + 1), chebT (i + 1) t]), sumN_mul]
  show _ = -(sumN (P - 1) (fun k => sinO c s (k + 1) * chebT (k + 1) t))
  exact ring_eq [sumN (P - 1) (fun k => sinO c s (k + 1) * chebT (k + 1) t)]

/-- Telescoped truncated sums of the kernel. -/
theorem farey_telescope {c s : K} (h : c ^ 2 + s ^ 2 = 1) (t : K) : ∀ n : Nat,
    2 * (c - t) * sumN n (fun k => sinO c s (k + 1) * chebT (k + 1) t)
      = sinO c s (n + 1) * chebT n t - sinO c s n * chebT (n + 1) t - s
  | 0 => by
    rw [sinO_one, sinO_zero]
    show 2 * (c - t) * 0 = s * 1 - 0 * t - s
    exact ring_eq [c, t, s]
  | n + 1 => by
    have ih := farey_telescope h t n
    show 2 * (c - t) * (sumN n (fun k => sinO c s (k + 1) * chebT (k + 1) t)
      + sinO c s (n + 1) * chebT (n + 1) t) = _
    rw [sinO_rec h, chebT_succ_succ]
    exact lc1 [c, t, s, sumN n (fun k => sinO c s (k + 1) * chebT (k + 1) t), sinO c s n,
      sinO c s (n + 1), chebT n t, chebT (n + 1) t] 1 ih

/-- One step back from a closed orbit: `C_{P-1} = c` and `S_{P-1} = -s`. -/
theorem CosSinOrbit.pred {n : Nat} {c s : K} (h : CosSinOrbit (n + 1) c s) :
    cosO c s n = c ∧ sinO c s n = -s := by
  have h1 := h.close_cos
  have h2 := h.close_sin
  have h3 := h.circle
  rw [cosO_succ] at h1
  rw [sinO_succ] at h2
  exact ⟨lc3 [c, s, cosO c s n, sinO c s n] c h1 s h2 (-(cosO c s n)) h3,
    lc3 [c, s, cosO c s n, sinO c s n] (-s) h1 c h2 (-(sinO c s n)) h3⟩

/-- Exact telescoping identity `2 (c - t) w_P(t) = s (1 - T_P(t))` over any commutative ring. -/
theorem fareyKernel_identity {P : Nat} (hP : 1 ≤ P) {c s : K} (h : CosSinOrbit P c s) (t : K) :
    2 * (c - t) * fareyKernel P c s t = s * (1 - chebT P t) := by
  obtain ⟨n, rfl⟩ : ∃ n, P = n + 1 := match P, hP with
    | n + 1, _ => ⟨n, rfl⟩
  have h1 := farey_telescope h.circle t n
  rw [h.close_sin, h.pred.2] at h1
  show 2 * (c - t) * -(sumN n (fun k => sinO c s (k + 1) * chebT (k + 1) t)) = _
  exact lc1 [c, t, s, sumN n (fun k => sinO c s (k + 1) * chebT (k + 1) t), chebT n t,
    chebT (n + 1) t] (-1) h1

/-- Truncated sums of `S_k C_k`, telescoped through `cos ((2k+1) phi)`. -/
theorem sin_cos_telescope {c s : K} (h : c ^ 2 + s ^ 2 = 1) : ∀ n : Nat,
    4 * s * sumN n (fun k => sinO c s (k + 1) * cosO c s (k + 1))
      = c - (cosO c s (n + 1) * cosO c s n - sinO c s (n + 1) * sinO c s n)
  | 0 => by
    rw [cosO_one, sinO_one]
    show 4 * s * 0 = c - (c * 1 - s * 0)
    exact ring_eq [c, s]
  | n + 1 => by
    have ih := sin_cos_telescope h n
    show 4 * s * (sumN n (fun k => sinO c s (k + 1) * cosO c s (k + 1))
      + sinO c s (n + 1) * cosO c s (n + 1)) = _
    rw [cosO_succ c s (n + 1), sinO_succ c s (n + 1)]
    have hc := cosO_succ c s n
    have hs := sinO_succ c s n
    have b1 : cosO c s n = c * cosO c s (n + 1) + s * sinO c s (n + 1) := by
      rw [hc, hs]; exact lc1 [c, s, cosO c s n, sinO c s n] (-(cosO c s n)) h
    have b2 : sinO c s n = c * sinO c s (n + 1) - s * cosO c s (n + 1) := by
      rw [hc, hs]; exact lc1 [c, s, cosO c s n, sinO c s n] (-(sinO c s n)) h
    exact lc3 [c, s, sumN n (fun k => sinO c s (k + 1) * cosO c s (k + 1)), cosO c s n,
      sinO c s n, cosO c s (n + 1), sinO c s (n + 1)] 1 ih (-(cosO c s (n + 1))) b1
      (sinO c s (n + 1)) b2

/-- Pell identity `T_n(t)^2 + (1 - t^2) U_{n-1}(t)^2 = 1`, with an existential second kind part. -/
theorem chebT_pell (t : K) : ∀ n : Nat, ∃ u : K,
    chebT n t * chebT n t + (1 - t * t) * (u * u) = 1 ∧
    chebT (n + 1) t = t * chebT n t - (1 - t * t) * u
  | 0 => ⟨0, show (1 : K) * 1 + (1 - t * t) * (0 * 0) = 1 from ring_eq [t],
      show t = t * 1 - (1 - t * t) * 0 from ring_eq [t]⟩
  | n + 1 => by
    obtain ⟨u, h1, h2⟩ := chebT_pell t n
    refine ⟨t * u + chebT n t, ?_, ?_⟩
    · rw [h2]; exact lc1 [t, u, chebT n t] 1 h1
    · rw [chebT_succ_succ, h2]; exact ring_eq [t, u, chebT n t]
end CoefLists

section Subcritical
variable {K : Type u} [ORing K]

/-- `|T_n(t)| ≤ 1` for `|t| ≤ 1`. -/
theorem chebT_range {t : K} (ht : -1 ≤ t ∧ t ≤ 1) (n : Nat) :
    -1 ≤ chebT n t ∧ chebT n t ≤ 1 := by
  obtain ⟨u, h, _⟩ := chebT_pell t n
  have h1 : (0 : K) ≤ 1 - t * t := le_shift [t] (add_nonneg
    (mul_nonneg (sub_nonneg ht.1) (sub_nonneg ht.2)) (le_refl 0))
  have h2 := mul_nonneg h1 (sq_nonneg u)
  have h3 : chebT n t * chebT n t ≤ 1 * 1 :=
    le_shift1 [t, u, chebT n t] h2 (-1) h
  constructor
  · cases lt_or_le (chebT n t) (-1) with
    | inr k => exact k
    | inl k =>
      have k1 := sub_pos k
      have k2 := mul_pos k1 (add_pos k1 (le_of_lt two_pos))
      exact absurd h3 (not_le_of_lt (lt_shift [chebT n t] k2))
  · cases lt_or_le 1 (chebT n t) with
    | inr k => exact k
    | inl k =>
      have k1 := sub_pos k
      have k2 := mul_pos k1 (add_pos k1 (le_of_lt two_pos))
      exact absurd h3 (not_le_of_lt (lt_shift [chebT n t] k2))

/-- Single period, `1 ≤ P ≤ d`: `T_P = 1` at every node of `Z/P`. -/
theorem single_subcritical_small_P {P : Nat} {c s : K} (h : CosSinOrbit P c s) (r : Nat) :
    chebT P (cosO c s r) = 1 := by
  rw [(cosO_eq_chebT h.circle r).1]; exact (h.cheb.power r).close

/-- Single period, half step: if the orbit of `(c', s')` reaches `-1` after `P` steps then
`T_P(c') = -1`, so `1 + l T_P` equals `1 - l` there. -/
theorem single_subcritical_half_step {P : Nat} {c' s' : K} (h : c' ^ 2 + s' ^ 2 = 1)
    (hh : cosO c' s' P = -1) (l : K) :
    chebT P c' = -1 ∧ 1 + l * chebT P c' = 1 - l := by
  have e : chebT P c' = -1 := by rw [← (cosO_eq_chebT h P).1]; exact hh
  exact ⟨e, by rw [e]; exact ring_eq [l]⟩

/-- Single period, `d + 1 ≤ P ≤ 2 d - 1`: `T_d - T_{P-d}` vanishes on all of `Z/P`. -/
theorem single_subcritical_mid_P {P d : Nat} {c s : K} (h : CosSinOrbit P c s) (hd : d ≤ P)
    (r : Nat) : chebT d (cosO c s r) - chebT (P - d) (cosO c s r) = 0 := by
  rw [(cosO_eq_chebT h.circle r).1, (h.cheb.power r).reflect hd]
  exact ring_eq [chebT d (chebT r c)]

/-- In the same regime both signs of the ray are free: `1 ± l h` equals `1` on the screen. -/
theorem single_subcritical_mid_P_ray {P d : Nat} {c s : K} (h : CosSinOrbit P c s) (hd1 : 1 ≤ d)
    (hd : d < P) (r : Nat) (l : K) :
    cosPolyEval (polySmul l (diffCoef d (P - d))) (cosO c s r) = 1 := by
  rw [cosPolyEval_smul, diffCoef_eval hd1 (by omega),
    single_subcritical_mid_P h (Nat.le_of_lt hd)]
  exact ring_eq [l]

/-- Smallest nonzero Farey node: `1 / P ≤ r / m` in cleared form. -/
theorem farey_smallest_nonzero_node {P m r : Nat} (_h1 : 1 ≤ m) (h2 : m ≤ P) (h3 : 1 ≤ r)
    (_h4 : r ≤ m / 2) : m ≤ r * P :=
  Nat.le_trans h2 (Nat.le_mul_of_pos_left P h3)

theorem fareyKernel_at_one {P : Nat} (hP : 1 ≤ P) {c s : K} (h : CosSinOrbit P c s)
    (hc : c ≠ 1) : fareyKernel P c s 1 = 0 := by
  have h1 := fareyKernel_identity hP h 1
  rw [(chebT_at_one P).1] at h1
  have h2 : (c - 1) * fareyKernel P c s 1 = 0 := by
    refine eq_zero_of_mul (ne_of_gt (two_pos (K := K))) ?_
    exact lc1 [c, s, fareyKernel P c s 1] 1 h1
  exact eq_zero_of_mul (fun e => hc (lc1 [c] 1 e)) h2

/-- The kernel vanishes at its own step node `c = C_1`. -/
theorem fareyKernel_at_step {P : Nat} (hP : 1 ≤ P) {c s : K} (h : CosSinOrbit P c s)
    (hs : 0 < s) : fareyKernel P c s c = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, P = n + 1 := match P, hP with
    | n + 1, _ => ⟨n, rfl⟩
  have h1 := sin_cos_telescope h.circle n
  rw [h.close_cos, h.close_sin, h.pred.1] at h1
  rw [sumN_congr (g := fun k => sinO c s (k + 1) * chebT (k + 1) c)
    (fun i _ => by rw [(cosO_eq_chebT h.circle (i + 1)).1])] at h1
  have h2 : s * sumN n (fun k => sinO c s (k + 1) * chebT (k + 1) c) = 0 := by
    refine eq_zero_of_mul (a := 4) (ne_of_gt (nat_pos 3)) ?_
    exact lc1 [c, s, sinO c s n, sumN n (fun k => sinO c s (k + 1) * chebT (k + 1) c)] 1 h1
  show -(sumN n (fun k => sinO c s (k + 1) * chebT (k + 1) c)) = 0
  rw [eq_zero_of_mul (ne_of_gt hs) h2]; exact ring_eq []

/-- `w_P(1) = 0` and `w_P(t) ≥ 0` for every `t ≤ c` in `[-1, 1]`. -/
theorem fareyKernel_nonneg_on_screen {P : Nat} (hP : 1 ≤ P) {c s : K} (h : CosSinOrbit P c s)
    (hs : 0 < s) (hc : c ≠ 1) : fareyKernel P c s 1 = 0 ∧
      ∀ t, -1 ≤ t → t ≤ 1 → t ≤ c → 0 ≤ fareyKernel P c s t := by
  refine ⟨fareyKernel_at_one hP h hc, fun t h1 h2 h3 => ?_⟩
  cases le_iff.1 h3 with
  | inr e => rw [e]; exact le_of_eq (fareyKernel_at_step hP h hs).symm
  | inl h4 =>
    refine nonneg_of_mul (mul_pos two_pos (sub_pos h4)) ?_
    rw [fareyKernel_identity hP h]
    exact mul_nonneg (le_of_lt hs) (sub_nonneg (chebT_range ⟨h1, h2⟩ P).2)

/-- `w_P(t) < 0` strictly above the step node wherever `T_P(t) < 1`. -/
theorem fareyKernel_neg_on_arc {P : Nat} (hP : 1 ≤ P) {c s : K} (h : CosSinOrbit P c s)
    (hs : 0 < s) {t : K} (h1 : c < t) (h2 : chebT P t < 1) : fareyKernel P c s t < 0 := by
  have h3 : 0 < 2 * (t - c) * -(fareyKernel P c s t) := by
    have e := fareyKernel_identity hP h t
    exact lt_shift1 [c, t, s, fareyKernel P c s t, chebT P t] (mul_pos hs (sub_pos h2)) (-1) e.symm
  exact lt_shift [fareyKernel P c s t] (pos_of_mul (mul_pos two_pos (sub_pos h1)) h3)

/-- Every node of `S({1, ..., P})` is accepted by the Farey kernel. -/
theorem farey_screen_passes {φ : Rat → K} (hφ : CosMap φ) {P : Nat} (hP : 3 ≤ P) {c s : K}
    (h : CosSinOrbit P c s) (hs : 0 < s) (hn : φ (ratAngle 1 P) = c) {m : Nat} (h1 : 1 ≤ m)
    (h2 : m ≤ P) : Passes φ m (fareyKernel P c s) := by
  have hP2 : 1 ≤ P / 2 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
  have hP0 : 0 < P := by omega
  have hc : c ≠ 1 := by
    rw [← hn, ← hφ.zero' hP0]
    exact ne_of_lt (hφ.lt hP0 hP0 (by rw [Nat.zero_mul, Nat.one_mul]; exact hP0) hP2)
  obtain ⟨k1, k2⟩ := fareyKernel_nonneg_on_screen (by omega) h hs hc
  intro r hr
  cases r with
  | zero => rw [hφ.zero' h1, k1]; exact le_refl _
  | succ r =>
    have hrg := hφ.range h1 hr
    refine k2 _ hrg.1 hrg.2 ?_
    have hf := farey_smallest_nonzero_node h1 h2 (Nat.succ_le_succ (Nat.zero_le r)) hr
    rw [← hn]
    cases Nat.lt_or_eq_of_le hf with
    | inl hl => exact le_of_lt (hφ.lt hP0 h1 (by rw [Nat.one_mul]; exact hl) hr)
    | inr he =>
      rw [ratAngle_eq (r' := r + 1) (m' := m) hP0 h1 (by rw [Nat.one_mul]; exact he)]
      exact le_refl _

/-! ### Explicit rational witnesses for `P = 1, 2, 3, 4` -/

/-- `P = 1`: `T_1` equals `1` on `{1}` and `-1` at `t = -1`. -/
theorem witness_P1 : chebT 1 (1 : K) = 1 ∧ chebT 1 (-1 : K) = -1 := ⟨rfl, rfl⟩

/-- `P = 2`: `T_2` equals `1` on `{1, -1}` and `-1` at `t = 0`. -/
theorem witness_P2 : chebT 2 (1 : K) = 1 ∧ chebT 2 (-1 : K) = 1 ∧ chebT 2 (0 : K) = -1 :=
  ⟨show (2 : K) * 1 * 1 - 1 = 1 from ring_eq [], show (2 : K) * -1 * -1 - 1 = 1 from ring_eq [],
   show (2 : K) * 0 * 0 - 1 = -1 from ring_eq []⟩

/-- `P = 3`: `h_3 = T_2 - T_1 = 2 t^2 - t - 1` passes `{1, 2, 3}` (nodes `1, -1, -1/2`) and equals
`-9/8` at `t = 1/4`. -/
theorem witness_P3 {h q : K} (hh : 2 * h = 1) (hq : 4 * q = 1) :
    (∀ t : K, chebT 2 t - chebT 1 t = 2 * t ^ 2 - t - 1) ∧
    chebT 2 (1 : K) - chebT 1 1 = 0 ∧ chebT 2 (-1 : K) - chebT 1 (-1) = 2 ∧
    chebT 2 (-h) - chebT 1 (-h) = 0 ∧ 8 * (chebT 2 q - chebT 1 q) = -9 :=
  ⟨fun t => show 2 * t * t - 1 - t = _ from ring_eq [t],
   show (2 : K) * 1 * 1 - 1 - 1 = 0 from ring_eq [],
   show (2 : K) * -1 * -1 - 1 - -1 = 2 from ring_eq [],
   show (2 : K) * -h * -h - 1 - -h = 0 from lc1 [h] (h + 1) hh,
   show 8 * (2 * q * q - 1 - q) = -9 from lc1 [q] (4 * q - 1) hq⟩

/-- `P = 4`: `h_4 = T_3 - T_1 = 4 t^3 - 4 t` passes `{1, 2, 3, 4}` (nodes `1, -1, -1/2, 0`) and
equals `-3/2` at `t = 1/2`. -/
theorem witness_P4 {h : K} (hh : 2 * h = 1) :
    (∀ t : K, chebT 3 t - chebT 1 t = 4 * t ^ 3 - 4 * t) ∧
    chebT 3 (1 : K) - chebT 1 1 = 0 ∧ chebT 3 (-1 : K) - chebT 1 (-1) = 0 ∧
    chebT 3 (0 : K) - chebT 1 0 = 0 ∧ 2 * (chebT 3 (-h) - chebT 1 (-h)) = 3 ∧
    2 * (chebT 3 h - chebT 1 h) = -3 :=
  ⟨fun t => show 2 * t * (2 * t * t - 1) - t - t = _ from ring_eq [t],
   show (2 : K) * 1 * (2 * 1 * 1 - 1) - 1 - 1 = 0 from ring_eq [],
   show (2 : K) * -1 * (2 * -1 * -1 - 1) - -1 - -1 = 0 from ring_eq [],
   show (2 : K) * 0 * (2 * 0 * 0 - 1) - 0 - 0 = 0 from ring_eq [],
   show 2 * (2 * -h * (2 * -h * -h - 1) - -h - -h) = 3 from
     lc1 [h] (-(4 * h * h) - 2 * h + 3) hh,
   show 2 * (2 * h * (2 * h * h - 1) - h - h) = -3 from
     lc1 [h] (4 * h * h + 2 * h - 3) hh⟩
end Subcritical

/-! ### Packaged threshold theorems -/

section Threshold
variable {K : Type u} [OField K]

/-- A cosine map together with, for every period `m ≥ 1`, its cosine-sine orbit. -/
structure CosModel (φ : Rat → K) (c s : Nat → K) : Prop where
  cosMap : CosMap φ
  orbit : ∀ m, 1 ≤ m → CosSinOrbit m (c m) (s m)
  node : ∀ m, 1 ≤ m → ∀ r, r ≤ m / 2 → φ (ratAngle r m) = cosO (c m) (s m) r
  sin_pos : ∀ m, 3 ≤ m → 0 < s m

/-- Finite blind-spot depth of the screen `{m : S m}` over mean-one polynomials of degree `≤ d`. -/
def FiniteDepth (φ : Rat → K) (S : Nat → Prop) (d : Nat) : Prop :=
  ∃ B : K, ∀ p : List K, p.length ≤ d → (∀ m, S m → Passes φ m (cosPolyEval p)) →
    ∀ t, -1 ≤ t → t ≤ 1 → -B ≤ cosPolyEval p t

/-- A mean-zero ray that passes the screen and is negative somewhere forces infinite depth. -/
theorem infinite_depth_of_ray {φ : Rat → K} {S : Nat → Prop} {d : Nat} {h : List K}
    (hd : h.length ≤ d) (hS : ∀ m, S m → Passes φ m (meanZeroEval h)) {t : K} (h1 : -1 ≤ t)
    (h2 : t ≤ 1) (hneg : meanZeroEval h t < 0) (M : K) :
    ∃ p : List K, p.length ≤ d ∧ (∀ m, S m → Passes φ m (cosPolyEval p)) ∧
      ∃ t, -1 ≤ t ∧ t ≤ 1 ∧ cosPolyEval p t < -M := by
  have hv : 0 < -(meanZeroEval h t) := lt_shift [meanZeroEval h t] hneg
  have hinv := OField.mul_inv _ (ne_of_gt hv)
  have hinv : -(meanZeroEval h t) * (-(meanZeroEval h t))⁻¹ = 1 := hinv
  generalize (-(meanZeroEval h t))⁻¹ = w at hinv
  have hw : 0 < w := by
    refine pos_of_mul hv ?_
    rw [hinv]; exact zero_lt_one
  have hN : 0 < 1 + M * M + (1 + 1) :=
    add_pos (add_pos zero_lt_one (sq_nonneg M)) (add_nonneg zero_le_one zero_le_one)
  refine ⟨polySmul ((1 + M * M + (1 + 1)) * w) h, by rw [polySmul_length]; exact hd,
    fun m hm r hr => ?_, t, h1, h2, ?_⟩
  · rw [cosPolyEval_smul]
    exact add_nonneg zero_le_one (mul_nonneg (mul_nonneg (le_of_lt hN) (le_of_lt hw)) (hS m hm r hr))
  · rw [cosPolyEval_smul]
    have hM := sub_nonneg (abs_le_one_add_sq M).2
    exact lt_shift1 [meanZeroEval h t, w, M] (add_pos' hM zero_lt_one) (1 + M * M + (1 + 1)) hinv

theorem not_finite_of_ray {φ : Rat → K} {S : Nat → Prop} {d : Nat} {h : List K}
    (hd : h.length ≤ d) (hS : ∀ m, S m → Passes φ m (meanZeroEval h)) {t : K} (h1 : -1 ≤ t)
    (h2 : t ≤ 1) (hneg : meanZeroEval h t < 0) : ¬ FiniteDepth φ S d := by
  intro ⟨B, hB⟩
  obtain ⟨p, p1, p2, t', p3, p4, p5⟩ := infinite_depth_of_ray hd hS h1 h2 hneg B
  exact not_le_of_lt p5 (hB p p1 p2 t' p3 p4)

theorem CosModel.period {φ : Rat → K} {c s : Nat → K} (M : CosModel φ c s) {m : Nat}
    (hm : 1 ≤ m) : ScreenPeriod φ m (c m) :=
  ScreenPeriod.of_cosSin (M.orbit m hm) (M.node m hm)

/-- The half step `cos (pi / P)`: harmonics there are the nodes of period `2 P`. -/
theorem CosModel.half_step {φ : Rat → K} {c s : Nat → K} (M : CosModel φ c s) {P : Nat}
    (hP : 1 ≤ P) {j : Nat} (hj : j ≤ P) :
    chebT j (φ (ratAngle 1 (2 * P))) = φ (ratAngle j (2 * P)) := by
  have h := M.period (m := 2 * P) (by omega)
  rw [h.node 1 (by omega), h.node j (by omega)]; rfl

theorem CosModel.half_step_self {φ : Rat → K} {c s : Nat → K} (M : CosModel φ c s) {P : Nat}
    (hP : 1 ≤ P) : chebT P (φ (ratAngle 1 (2 * P))) = -1 := by
  rw [M.half_step hP (Nat.le_refl P), ratAngle_eq (r' := 1) (m' := 2) (by omega) (by decide)
    (by omega)]
  exact M.cosMap.half

/-- Single-period threshold: for `d ≥ 2` the depth of `{P}` is finite iff `P ≥ 2 d`. -/
theorem single_threshold_iff {φ : Rat → K} {c s : Nat → K} (M : CosModel φ c s) {d P : Nat}
    (hd : 2 ≤ d) (hP : 1 ≤ P) : FiniteDepth φ (fun m => m = P) d ↔ 2 * d ≤ P := by
  have hφ := M.cosMap
  have hrg := hφ.range (r := 1) (m := 2 * P) (by omega) (by omega)
  constructor
  · intro hF
    cases Nat.lt_or_ge P (2 * d) with
    | inr h => exact h
    | inl h =>
      refine absurd hF ?_
      cases Nat.lt_or_ge d P with
      | inr h1 =>
        refine not_finite_of_ray (h := unitCoef P) (by rw [unitCoef_length]; exact h1)
          (fun m hm r hr => ?_) hrg.1 hrg.2 ?_
        · subst hm
          rw [unitCoef_eval hP, M.node m hP r hr, single_subcritical_small_P (M.orbit m hP)]
          exact zero_le_one
        · rw [unitCoef_eval hP, M.half_step_self hP]
          exact lt_shift [] (zero_lt_one (K := K))
      | inl h1 =>
        refine not_finite_of_ray (h := diffCoef d (P - d)) (diffCoef_length (by omega))
          (fun m hm r hr => ?_) hrg.1 hrg.2 ?_
        · subst hm
          rw [diffCoef_eval (by omega) (by omega), M.node m hP r hr,
            single_subcritical_mid_P (M.orbit m hP) (Nat.le_of_lt h1)]
          exact le_refl _
        · rw [diffCoef_eval (by omega) (by omega), M.half_step hP (Nat.le_of_lt h1),
            M.half_step hP (Nat.sub_le P d)]
          have hl := hφ.lt (r := P - d) (m := 2 * P) (r' := d) (m' := 2 * P) (by omega) (by omega)
            (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) (by omega)
          exact lt_shift [φ (ratAngle d (2 * P)), φ (ratAngle (P - d) (2 * P))] hl
  · intro h
    exact ⟨_, fun p hp hS t h1 h2 => single_supercritical_finite_bound hφ hP (M.period hP) h hp
      (hS P rfl) ⟨h1, h2⟩⟩

/-- Cumulative subcritical blow-up for every `1 ≤ P ≤ d + 1`. -/
theorem cumulative_subcritical_infinite {φ : Rat → K} {c s : Nat → K} (M : CosModel φ c s)
    {d P : Nat} (hd : 2 ≤ d) (hP : 1 ≤ P) (h : P ≤ d + 1) :
    ¬ FiniteDepth φ (fun m => 1 ≤ m ∧ m ≤ P) d := by
  have hφ := M.cosMap
  have hrg := hφ.range (r := 1) (m := 2 * P) (by omega) (by omega)
  cases Nat.lt_or_ge P 3 with
  | inl h3 =>
    refine not_finite_of_ray (h := unitCoef P) (by rw [unitCoef_length]; omega)
      (fun m hm r hr => ?_) hrg.1 hrg.2 ?_
    · have hmP : ∃ k, P = k * m := by
        have : m = 1 ∨ m = P := by omega
        cases this with
        | inl e => exact ⟨P, by rw [e, Nat.mul_one]⟩
        | inr e => exact ⟨1, by rw [e, Nat.one_mul]⟩
      obtain ⟨k, hk⟩ := hmP
      have hc := ((M.orbit m hm.1).cheb.power r).close
      rw [unitCoef_eval hP, (M.period hm.1).node r hr, hk, ← (chebT_comp _ m k).1, hc,
        (chebT_at_one k).1]
      exact zero_le_one
    · rw [unitCoef_eval hP, M.half_step_self hP]
      exact lt_shift [] (zero_lt_one (K := K))
  | inr h3 =>
    have hn : φ (ratAngle 1 P) = c P := by rw [M.node P hP 1 (by omega), cosO_one]
    refine not_finite_of_ray (h := fareyCoef P (c P) (s P)) (by rw [fareyCoef_length]; omega)
      (fun m hm r hr => ?_) hrg.1 hrg.2 ?_
    · rw [fareyCoef_eval]
      exact farey_screen_passes hφ h3 (M.orbit P hP) (M.sin_pos P h3) hn hm.1 hm.2 r hr
    · rw [fareyCoef_eval]
      refine fareyKernel_neg_on_arc hP (M.orbit P hP) (M.sin_pos P h3) ?_ ?_
      · rw [← hn]
        exact hφ.lt (by omega) (by omega) (by omega) (by omega)
      · rw [M.half_step_self hP]
        exact lt_shift [] (two_pos (K := K))

/-- Adjacent-pair threshold: for `d ≥ 2`, `{P - 1, P}` has finite depth iff `P ≥ d + 2`. -/
theorem adjacent_threshold_iff {φ : Rat → K} {c s : Nat → K} (M : CosModel φ c s) {d P : Nat}
    (hd : 2 ≤ d) (hP : 2 ≤ P) :
    FiniteDepth φ (fun m => m = P - 1 ∨ m = P) d ↔ d + 2 ≤ P := by
  constructor
  · intro ⟨B, hB⟩
    cases Nat.lt_or_ge P (d + 2) with
    | inr h => exact h
    | inl h =>
      refine absurd ⟨B, fun p hp hS => hB p hp (fun m hm => hS m ?_)⟩
        (cumulative_subcritical_infinite M hd (P := P) (by omega) (by omega))
      cases hm with
      | inl e => exact ⟨by omega, by omega⟩
      | inr e => exact ⟨by omega, by omega⟩
  · intro h
    exact ⟨_, fun p hp hS t h1 h2 => adjacent_supercritical_finite_bound M.cosMap
      (M.period (by omega)) (M.period (by omega)) h hp (hS _ (.inl rfl)) (hS _ (.inr rfl)) ⟨h1, h2⟩⟩

/-- Cumulative threshold: for `d ≥ 2`, `{1, ..., P}` has finite depth iff `P ≥ d + 2`. -/
theorem cumulative_threshold_iff {φ : Rat → K} {c s : Nat → K} (M : CosModel φ c s) {d P : Nat}
    (hd : 2 ≤ d) (hP : 1 ≤ P) :
    FiniteDepth φ (fun m => 1 ≤ m ∧ m ≤ P) d ↔ d + 2 ≤ P := by
  constructor
  · intro hF
    cases Nat.lt_or_ge P (d + 2) with
    | inr h => exact h
    | inl h => exact absurd hF (cumulative_subcritical_infinite M hd hP (by omega))
  · intro h
    obtain ⟨B, hB⟩ := (adjacent_threshold_iff M hd (P := P) (by omega)).2 h
    refine ⟨B, fun p hp hS => hB p hp (fun m hm => hS m ?_)⟩
    cases hm with
    | inl e => exact ⟨by omega, by omega⟩
    | inr e => exact ⟨by omega, by omega⟩
end Threshold

end BlochSupercell
