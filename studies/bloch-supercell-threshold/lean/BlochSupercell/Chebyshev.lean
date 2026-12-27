import BlochSupercell.Golden
/-
Chebyshev polynomials, cosine-polynomial evaluation, the vanishing-roots lemma by synthetic
division, and Lagrange interpolation with an explicit finite lower bound.
-/
universe u

namespace BlochSupercell
open CSemi CRing ORing

section Defs
variable {K : Type u} [CRing K]

/-- Chebyshev polynomials of the first kind, as functions. -/
def chebT : Nat → K → K
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

/-- `sum_i c_i T_{j+i}(t)`. -/
def meanZeroFrom (j : Nat) : List K → K → K
  | [], _ => 0
  | c :: cs, t => c * chebT j t + meanZeroFrom (j + 1) cs t

/-- The mean-zero cosine polynomial `sum_{j=1}^d c_j T_j(t)`, with `d = c.length`. -/
def meanZeroEval (c : List K) (t : K) : K := meanZeroFrom 1 c t

/-- The mean-one cosine polynomial `1 + sum_{j=1}^d c_j T_j(t)`, with `d = c.length`. -/
def cosPolyEval (c : List K) (t : K) : K := 1 + meanZeroEval c t

/-- Horner evaluation of a coefficient list, constant term first. -/
def polyEval : List K → K → K
  | [], _ => 0
  | c :: cs, t => c + t * polyEval cs t

/-- Quotient coefficients of `t * a(t)` minus its value at `r`, by synthetic division. -/
def quotAux (r : K) : List K → List K
  | [] => []
  | c :: cs => polyEval (c :: cs) r :: quotAux r cs

/-- Synthetic division of `a` by `t - r`. -/
def synthDiv (r : K) (a : List K) : List K := quotAux r a.tail

/-- Finite sums `f 0 + ... + f (n-1)`. -/
def sumN : Nat → (Nat → K) → K
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

/-- Finite products `f 0 * ... * f (n-1)`. -/
def prodN : Nat → (Nat → K) → K
  | 0, _ => 1
  | n + 1, f => prodN n f * f n

/-- The first `n` nodes are pairwise distinct. -/
def Distinct (n : Nat) (x : Nat → K) : Prop := ∀ i j, i < j → j < n → x i ≠ x j

/-- `f` is a polynomial function with at most `n` coefficients (degree `< n`). -/
def IsPoly (n : Nat) (f : K → K) : Prop := ∃ a : List K, a.length ≤ n ∧ ∀ t, f t = polyEval a t

theorem chebT_zero (x : K) : chebT 0 x = 1 := rfl
theorem chebT_one (x : K) : chebT 1 x = x := rfl
theorem chebT_succ_succ (n : Nat) (x : K) :
    chebT (n + 2) x = 2 * x * chebT (n + 1) x - chebT n x := rfl

theorem chebT_two (x : K) : chebT 2 x = 2 * (x * x) - 1 :=
  show 2 * x * x - 1 = _ from ring_eq [x]
theorem chebT_three (x : K) : chebT 3 x = 4 * (x * (x * x)) - 3 * x :=
  show 2 * x * (2 * x * x - 1) - x = _ from ring_eq [x]

theorem chebT_at_one : ∀ n : Nat, chebT n (1 : K) = 1 ∧ chebT (n + 1) (1 : K) = 1
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := chebT_at_one n
    refine ⟨h2, ?_⟩
    rw [chebT_succ_succ, h1, h2]; exact ring_eq []

/-! ### Finite sums and products -/

theorem sumN_congr {f g : Nat → K} : ∀ {n : Nat}, (∀ i, i < n → f i = g i) → sumN n f = sumN n g
  | 0, _ => rfl
  | n + 1, h => by
    show sumN n f + f n = sumN n g + g n
    rw [sumN_congr (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumN_zero {f : Nat → K} {n : Nat} (h : ∀ i, i < n → f i = 0) : sumN n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumN n f + f n = 0
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]; exact ring_eq []

theorem sumN_add (f g : Nat → K) : ∀ n, sumN n (fun i => f i + g i) = sumN n f + sumN n g
  | 0 => (add_zero' _).symm
  | n + 1 => by
    show sumN n (fun i => f i + g i) + (f n + g n) = (sumN n f + f n) + (sumN n g + g n)
    rw [sumN_add f g n]; exact ring_eq [sumN n f, f n, sumN n g, g n]

theorem sumN_mul (c : K) (f : Nat → K) : ∀ n, sumN n (fun i => c * f i) = c * sumN n f
  | 0 => (mul_zero' c).symm
  | n + 1 => by
    show sumN n (fun i => c * f i) + c * f n = c * (sumN n f + f n)
    rw [sumN_mul c f n, mul_add]

theorem sumN_const_one : ∀ n, sumN n (fun _ => (1 : K)) = nat n
  | 0 => rfl
  | n + 1 => by
    show sumN n (fun _ => (1 : K)) + 1 = nat (n + 1)
    rw [sumN_const_one n, nat_succ]; rfl

/-- Pull the first term off a sum. -/
theorem sumN_shift (f : Nat → K) : ∀ n, sumN (n + 1) f = f 0 + sumN n (fun i => f (i + 1))
  | 0 => add_comm _ _
  | n + 1 => by
    show sumN (n + 1) f + f (n + 1) = f 0 + (sumN n (fun i => f (i + 1)) + f (n + 1))
    rw [sumN_shift f n, add_assoc]

/-- A sum with a single nonzero term. -/
theorem sumN_single {f : Nat → K} {n i : Nat} (hi : i < n) (h : ∀ j, j < n → j ≠ i → f j = 0) :
    sumN n f = f i := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    show sumN n f + f n = f i
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hl =>
      rw [ih hl (fun j hj hji => h j (Nat.lt_succ_of_lt hj) hji),
        h n (Nat.lt_succ_self n) (fun e => Nat.lt_irrefl i (e ▸ hl))]
      exact add_zero' _
    | inr he =>
      rw [sumN_zero (fun j hj => h j (Nat.lt_succ_of_lt hj)
        (fun e => Nat.lt_irrefl j (by rw [e, he]; rw [e, he] at hj; exact hj))), he]
      exact zero_add _

theorem prodN_one {f : Nat → K} {n : Nat} (h : ∀ i, i < n → f i = 1) : prodN n f = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show prodN n f * f n = 1
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]; exact ring_eq []

theorem prodN_zero {f : Nat → K} {n i : Nat} (hi : i < n) (h : f i = 0) : prodN n f = 0 := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    show prodN n f * f n = 0
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hl => rw [ih hl]; exact zero_mul _
    | inr he => rw [← he, h]; exact mul_zero' _

/-! ### Synthetic division -/

theorem polyEval_nil (t : K) : polyEval [] t = 0 := rfl
theorem polyEval_cons (c : K) (cs : List K) (t : K) :
    polyEval (c :: cs) t = c + t * polyEval cs t := rfl

theorem quotAux_length (r : K) : ∀ a : List K, (quotAux r a).length = a.length
  | [] => rfl
  | _ :: cs => congrArg Nat.succ (quotAux_length r cs)

theorem quotAux_spec (r t : K) : ∀ a : List K,
    t * polyEval a t - r * polyEval a r = (t - r) * polyEval (quotAux r a) t
  | [] => show t * 0 - r * 0 = (t - r) * 0 from ring_eq [t, r]
  | c :: cs => by
    have h := quotAux_spec r t cs
    show t * (c + t * polyEval cs t) - r * (c + r * polyEval cs r)
      = (t - r) * ((c + r * polyEval cs r) + t * polyEval (quotAux r cs) t)
    exact lc1 [t, r, c, polyEval cs t, polyEval cs r, polyEval (quotAux r cs) t] t h

/-- Synthetic division: `a(t) - a(r) = (t - r) q(t)`. -/
theorem synthDiv_spec (r t : K) (a : List K) :
    polyEval a t - polyEval a r = (t - r) * polyEval (synthDiv r a) t := by
  cases a with
  | nil => exact (show (0 : K) - 0 = (t - r) * 0 from ring_eq [t, r])
  | cons c cs =>
    have h := quotAux_spec r t cs
    show (c + t * polyEval cs t) - (c + r * polyEval cs r) = (t - r) * polyEval (quotAux r cs) t
    exact lc1 [t, r, c, polyEval cs t, polyEval cs r, polyEval (quotAux r cs) t] 1 h

theorem synthDiv_length (r : K) {a : List K} {n : Nat} (h : a.length ≤ n + 1) :
    (synthDiv r a).length ≤ n := by
  cases a with
  | nil => exact Nat.zero_le _
  | cons c cs =>
    show (quotAux r cs).length ≤ n
    rw [quotAux_length]; exact Nat.le_of_succ_le_succ h

/-! ### Polynomial functions -/

/-- Coefficientwise addition. -/
def polyAdd : List K → List K → List K
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

theorem polyAdd_eval (t : K) : ∀ a b : List K, polyEval (polyAdd a b) t = polyEval a t + polyEval b t
  | [], _ => (zero_add _).symm
  | _ :: _, [] => (add_zero' _).symm
  | a :: as, b :: bs => by
    show (a + b) + t * polyEval (polyAdd as bs) t = (a + t * polyEval as t) + (b + t * polyEval bs t)
    rw [polyAdd_eval t as bs]; exact ring_eq [a, b, t, polyEval as t, polyEval bs t]

theorem polyAdd_length : ∀ {n : Nat} {a b : List K}, a.length ≤ n → b.length ≤ n →
    (polyAdd a b).length ≤ n
  | _, [], _, _, h => h
  | _, _ :: _, [], h, _ => h
  | 0, _ :: _, _ :: _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | n + 1, _ :: as, _ :: bs, h, h' =>
    Nat.succ_le_succ (polyAdd_length (n := n) (a := as) (b := bs)
      (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ h'))

/-- Scalar multiple of a coefficient list. -/
def polySmul (c : K) : List K → List K
  | [] => []
  | a :: as => (c * a) :: polySmul c as

theorem polySmul_eval (c t : K) : ∀ a : List K, polyEval (polySmul c a) t = c * polyEval a t
  | [] => (mul_zero' c).symm
  | a :: as => by
    show c * a + t * polyEval (polySmul c as) t = c * (a + t * polyEval as t)
    rw [polySmul_eval c t as]; exact ring_eq [a, c, t, polyEval as t]

theorem polySmul_length (c : K) : ∀ a : List K, (polySmul c a).length = a.length
  | [] => rfl
  | _ :: as => congrArg Nat.succ (polySmul_length c as)

theorem IsPoly.mono {n m : Nat} {f : K → K} (h : IsPoly n f) (hm : n ≤ m) : IsPoly m f := by
  obtain ⟨a, h1, h2⟩ := h; exact ⟨a, Nat.le_trans h1 hm, h2⟩

theorem IsPoly.congr {n : Nat} {f g : K → K} (h : IsPoly n f) (e : ∀ t, g t = f t) :
    IsPoly n g := by
  obtain ⟨a, h1, h2⟩ := h; exact ⟨a, h1, fun t => (e t).trans (h2 t)⟩

theorem IsPoly.add {n : Nat} {f g : K → K} (h : IsPoly n f) (h' : IsPoly n g) :
    IsPoly n (fun t => f t + g t) := by
  obtain ⟨a, h1, h2⟩ := h
  obtain ⟨b, h3, h4⟩ := h'
  exact ⟨polyAdd a b, polyAdd_length h1 h3, fun t => by
    show f t + g t = _
    rw [polyAdd_eval, h2, h4]⟩

theorem IsPoly.smul {n : Nat} {f : K → K} (c : K) (h : IsPoly n f) :
    IsPoly n (fun t => c * f t) := by
  obtain ⟨a, h1, h2⟩ := h
  exact ⟨polySmul c a, by rw [polySmul_length]; exact h1, fun t => by
    show c * f t = _
    rw [polySmul_eval, h2]⟩

theorem IsPoly.shift {n : Nat} {f : K → K} (h : IsPoly n f) :
    IsPoly (n + 1) (fun t => t * f t) := by
  obtain ⟨a, h1, h2⟩ := h
  refine ⟨0 :: a, Nat.succ_le_succ h1, fun t => ?_⟩
  show t * f t = 0 + t * polyEval a t
  rw [h2]; exact (zero_add _).symm

theorem IsPoly.zero (n : Nat) : IsPoly n (fun _ : K => (0 : K)) :=
  ⟨[], Nat.zero_le _, fun _ => rfl⟩

theorem IsPoly.const (n : Nat) (c : K) : IsPoly (n + 1) (fun _ : K => c) :=
  ⟨[c], Nat.succ_le_succ (Nat.zero_le _), fun t => (show c = c + t * 0 from ring_eq [c, t])⟩

theorem IsPoly.sumN {n : Nat} {f : Nat → K → K} : ∀ m : Nat, (∀ i, i < m → IsPoly n (f i)) →
    IsPoly n (fun t => sumN m (fun i => f i t))
  | 0, _ => IsPoly.zero n
  | m + 1, h => (IsPoly.sumN m (fun i hi => h i (Nat.lt_succ_of_lt hi))).add
      (h m (Nat.lt_succ_self m))

theorem chebT_isPoly : ∀ n : Nat, IsPoly (n + 1) (chebT n : K → K) ∧
    IsPoly (n + 2) (chebT (n + 1) : K → K)
  | 0 => ⟨IsPoly.const 0 1, ((IsPoly.const 0 1).shift).congr
      (fun t => (show t = t * 1 from ring_eq [t]))⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := chebT_isPoly n
    refine ⟨h2, ?_⟩
    refine ((h2.shift.smul 2).add ((h1.mono (Nat.le_add_right _ 2)).smul (-1))).congr (fun t => ?_)
    rw [chebT_succ_succ]; exact ring_eq [t, chebT (n + 1) t, chebT n t]

theorem meanZeroFrom_isPoly : ∀ (c : List K) (j : Nat), IsPoly (j + c.length) (meanZeroFrom j c)
  | [], j => IsPoly.zero _
  | c :: cs, j => by
    have h1 : IsPoly (j + (cs.length + 1)) (chebT j : K → K) :=
      (chebT_isPoly j).1.mono (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) j)
    have h2 := meanZeroFrom_isPoly cs (j + 1)
    rw [Nat.add_right_comm, Nat.add_assoc] at h2
    exact (h1.smul c).add h2

theorem meanZeroEval_isPoly {c : List K} {d : Nat} (h : c.length ≤ d) :
    IsPoly (d + 1) (meanZeroEval c) :=
  (meanZeroFrom_isPoly c 1).mono (by rw [Nat.add_comm 1]; exact Nat.succ_le_succ h)

theorem cosPolyEval_isPoly {c : List K} {d : Nat} (h : c.length ≤ d) :
    IsPoly (d + 1) (cosPolyEval c) :=
  (IsPoly.const d 1).add (meanZeroEval_isPoly h)

/-- Scaling the coefficients scales the mean-zero part. -/
theorem meanZeroFrom_smul (l t : K) : ∀ (c : List K) (j : Nat),
    meanZeroFrom j (polySmul l c) t = l * meanZeroFrom j c t
  | [], _ => (mul_zero' l).symm
  | c :: cs, j => by
    show l * c * chebT j t + meanZeroFrom (j + 1) (polySmul l cs) t
      = l * (c * chebT j t + meanZeroFrom (j + 1) cs t)
    rw [meanZeroFrom_smul l t cs]; exact ring_eq [l, c, chebT j t, meanZeroFrom (j + 1) cs t]

theorem cosPolyEval_smul (l t : K) (c : List K) :
    cosPolyEval (polySmul l c) t = 1 + l * meanZeroEval c t :=
  congrArg (1 + ·) (meanZeroFrom_smul l t c 1)
end Defs

section Roots
variable {K : Type u} [ORing K]

/-- Vanishing-roots lemma for coefficient lists: `n` coefficients and `n` distinct roots. -/
theorem poly_vanish : ∀ (n : Nat) (a : List K) (x : Nat → K), a.length ≤ n → Distinct n x →
    (∀ i, i < n → polyEval a (x i) = 0) → ∀ t, polyEval a t = 0
  | 0, [], _, _, _, _, _ => rfl
  | 0, _ :: _, _, h, _, _, _ => absurd h (Nat.not_succ_le_zero _)
  | n + 1, a, x, h, hd, h0, t => by
    have hr := h0 n (Nat.lt_succ_self n)
    have ih := poly_vanish n (synthDiv (x n) a) x (synthDiv_length _ h)
      (fun i j hij hj => hd i j hij (Nat.lt_succ_of_lt hj))
      (fun i hi => by
        have h1 := synthDiv_spec (x n) (x i) a
        have h2 := h0 i (Nat.lt_succ_of_lt hi)
        rw [hr, h2] at h1
        have h3 : (x i - x n) * polyEval (synthDiv (x n) a) (x i) = 0 := by
          rw [← h1]; exact ring_eq []
        refine eq_zero_of_mul (fun e => hd i n hi (Nat.lt_succ_self n) ?_) h3
        exact lc1 [x i, x n] 1 e) t
    have h1 := synthDiv_spec (x n) t a
    rw [hr, ih] at h1
    exact lc1 [polyEval a t, t, x n] 1 h1

/-- A polynomial function of degree `≤ d` with `d + 1` distinct roots vanishes identically. -/
theorem isPoly_vanish {d : Nat} {f : K → K} (hf : IsPoly (d + 1) f) {x : Nat → K}
    (hd : Distinct (d + 1) x) (h0 : ∀ i, i < d + 1 → f (x i) = 0) (t : K) : f t = 0 := by
  obtain ⟨a, h1, h2⟩ := hf
  rw [h2]
  exact poly_vanish (d + 1) a x h1 hd (fun i hi => by rw [← h2]; exact h0 i hi) t

/-- `|a| ≤ A` and `|b| ≤ B` give `|a b| ≤ A B`. -/
theorem abs_mul_le {a b A B : K} (h1 : -A ≤ a) (h2 : a ≤ A) (h3 : -B ≤ b) (h4 : b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have a1 := sub_nonneg h1
  have a2 := sub_nonneg h2
  have b1 := sub_nonneg h3
  have b2 := sub_nonneg h4
  constructor
  · refine le_of_mul_le two_pos ?_
    exact le_shift [a, b, A, B] (add_nonneg (mul_nonneg a1 b1) (mul_nonneg a2 b2))
  · refine le_of_mul_le two_pos ?_
    exact le_shift [a, b, A, B] (add_nonneg (mul_nonneg a2 b1) (mul_nonneg a1 b2))

theorem prodN_abs_le {f b : Nat → K} : ∀ {n : Nat}, (∀ i, i < n → -(b i) ≤ f i ∧ f i ≤ b i) →
    -(prodN n b) ≤ prodN n f ∧ prodN n f ≤ prodN n b
  | 0, _ => ⟨show -(1 : K) ≤ 1 from le_shift [] (le_of_lt (two_pos (K := K))), le_refl _⟩
  | n + 1, h => by
    have ih := prodN_abs_le (n := n) (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    exact abs_mul_le ih.1 ih.2 hn.1 hn.2

theorem sumN_le {f g : Nat → K} : ∀ {n : Nat}, (∀ i, i < n → f i ≤ g i) → sumN n f ≤ sumN n g
  | 0, _ => le_refl _
  | n + 1, h => add_le_add (sumN_le (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem sumN_nonneg {f : Nat → K} {n : Nat} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumN n f := by
  have := sumN_le (f := fun _ => (0 : K)) (g := f) (n := n) h
  rw [sumN_zero (fun _ _ => rfl)] at this; exact this

/-- Each term of a nonnegative sum is at most the sum. -/
theorem le_sumN {f : Nat → K} {n i : Nat} (hi : i < n) (h : ∀ i, i < n → 0 ≤ f i) :
    f i ≤ sumN n f := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    have hs := sumN_nonneg (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    show f i ≤ sumN n f + f n
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hl =>
      exact le_trans (ih hl (fun i hi => h i (Nat.lt_succ_of_lt hi))) (le_shift [sumN n f, f n] hn)
    | inr he => rw [he]; exact le_shift [sumN n f, f n] hs
end Roots

section Lagrange
variable {K : Type u} [OField K]

/-- One factor of a Lagrange basis polynomial. -/
def lagrangeFactor (x : Nat → K) (i : Nat) (t : K) (k : Nat) : K :=
  if k = i then 1 else (t - x k) * (x i - x k)⁻¹

/-- Lagrange basis polynomial `L_i(t) = prod_{k ≠ i} (t - x_k) / (x_i - x_k)` on `n` nodes. -/
def lagrangeL (n : Nat) (x : Nat → K) (i : Nat) (t : K) : K := prodN n (lagrangeFactor x i t)

/-- Explicit lower-bound constant `M * sum_i prod_{k ≠ i} 2 W_{ik}`. -/
def lagrangeBoundW (n : Nat) (W : Nat → Nat → K) (M : K) : K :=
  M * sumN n (fun i => prodN n (fun k => if k = i then 1 else 2 * W i k))

/-- The bound with the absolute-value-free majorant `W_{ik} = 1 + (x_i - x_k)^{-2}`. -/
def lagrangeBound (n : Nat) (x : Nat → K) (M : K) : K :=
  lagrangeBoundW n (fun i k => 1 + (x i - x k)⁻¹ * (x i - x k)⁻¹) M

theorem lagrangeFactor_self (x : Nat → K) (i : Nat) (t : K) : lagrangeFactor x i t i = 1 :=
  ite_eq_left rfl
theorem lagrangeFactor_ne (x : Nat → K) {i k : Nat} (t : K) (h : k ≠ i) :
    lagrangeFactor x i t k = (t - x k) * (x i - x k)⁻¹ := ite_eq_right h

theorem Distinct.ne {K : Type u} [CRing K] {n : Nat} {x : Nat → K} (h : Distinct n x) {i j : Nat} (hi : i < n) (hj : j < n)
    (hij : i ≠ j) : x i ≠ x j := by
  cases Nat.lt_or_gt_of_ne hij with
  | inl hl => exact h i j hl hj
  | inr hg => exact fun e => h j i hg hi e.symm

theorem lagrangeL_self {n : Nat} {x : Nat → K} (h : Distinct n x) {i : Nat} (hi : i < n) :
    lagrangeL n x i (x i) = 1 := by
  refine prodN_one (fun k hk => ?_)
  by_cases e : k = i
  · rw [e]; exact lagrangeFactor_self x i _
  · rw [lagrangeFactor_ne x _ e]
    refine OField.mul_inv _ (fun e0 => h.ne hi hk (Ne.symm e) ?_)
    exact lc1 [x i, x k] 1 (show x i - x k = 0 from e0)

theorem lagrangeL_ne {n : Nat} {x : Nat → K} {i j : Nat} (hj : j < n) (hij : j ≠ i) :
    lagrangeL n x i (x j) = 0 := by
  refine prodN_zero hj ?_
  rw [lagrangeFactor_ne x _ hij]
  exact ring_eq [x j, (x i - x j)⁻¹]

theorem lagrangeProd_isPoly (x : Nat → K) (i : Nat) : ∀ m : Nat,
    IsPoly (m + 1) (fun t => prodN m (lagrangeFactor x i t)) ∧
    (i < m → IsPoly m (fun t => prodN m (lagrangeFactor x i t)))
  | 0 => ⟨IsPoly.const 0 1, fun h => absurd h (Nat.not_lt_zero i)⟩
  | m + 1 => by
    obtain ⟨h1, h2⟩ := lagrangeProd_isPoly x i m
    have key : ∀ n, m ≠ i → IsPoly n (fun t => prodN m (lagrangeFactor x i t)) →
        IsPoly (n + 1) (fun t => prodN (m + 1) (lagrangeFactor x i t)) := by
      intro n hm h
      refine ((h.shift.smul (x i - x m)⁻¹).add
        ((h.mono (Nat.le_succ n)).smul (-(x m * (x i - x m)⁻¹)))).congr (fun t => ?_)
      show prodN m (lagrangeFactor x i t) * lagrangeFactor x i t m = _
      rw [lagrangeFactor_ne x t hm]
      exact ring_eq [t, x m, (x i - x m)⁻¹, prodN m (lagrangeFactor x i t)]
    by_cases e : m = i
    · have h3 : IsPoly (m + 1) (fun t => prodN (m + 1) (lagrangeFactor x i t)) :=
        h1.congr (fun t => by
          show prodN m (lagrangeFactor x i t) * lagrangeFactor x i t m = _
          rw [e, lagrangeFactor_self]; exact mul_one' _)
      exact ⟨h3.mono (Nat.le_succ _), fun _ => h3⟩
    · refine ⟨key _ e h1, fun hi => key _ e (h2 ?_)⟩
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) (Ne.symm e)

/-- Lagrange interpolation identity for degree `≤ d` polynomials on `d + 1` distinct nodes. -/
theorem lagrange_identity {d : Nat} {f : K → K} (hf : IsPoly (d + 1) f) {x : Nat → K}
    (hd : Distinct (d + 1) x) (t : K) :
    f t = sumN (d + 1) (fun i => f (x i) * lagrangeL (d + 1) x i t) := by
  have hg : IsPoly (d + 1) (fun t => f t + (-1) * sumN (d + 1)
      (fun i => f (x i) * lagrangeL (d + 1) x i t)) :=
    hf.add ((IsPoly.sumN (d + 1) (fun i hi =>
      ((lagrangeProd_isPoly x i (d + 1)).2 hi).smul (f (x i)))).smul (-1))
  have h0 := isPoly_vanish hg hd (fun j hj => by
    show f (x j) + (-1) * sumN (d + 1) (fun i => f (x i) * lagrangeL (d + 1) x i (x j)) = 0
    rw [sumN_single hj (fun i _ hij => by
      show f (x i) * lagrangeL (d + 1) x i (x j) = 0
      rw [lagrangeL_ne hj (Ne.symm hij)]; exact mul_zero' _), lagrangeL_self hd hj]
    exact ring_eq [f (x j)]) t
  exact lc1 [f t, sumN (d + 1) (fun i => f (x i) * lagrangeL (d + 1) x i t)] 1 h0

/-- Bound on a Lagrange basis polynomial on `[-1, 1]` from majorants of the inverse gaps. -/
theorem lagrangeL_abs_le {n : Nat} {x : Nat → K} {W : Nat → Nat → K} {i : Nat} {t : K}
    (hx : ∀ k, k < n → -1 ≤ x k ∧ x k ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1)
    (hW : ∀ k, k < n → k ≠ i → -(W i k) ≤ (x i - x k)⁻¹ ∧ (x i - x k)⁻¹ ≤ W i k) :
    -(prodN n (fun k => if k = i then 1 else 2 * W i k)) ≤ lagrangeL n x i t ∧
      lagrangeL n x i t ≤ prodN n (fun k => if k = i then 1 else 2 * W i k) := by
  refine prodN_abs_le (fun k hk => ?_)
  show -(if k = i then 1 else 2 * W i k) ≤ lagrangeFactor x i t k ∧ lagrangeFactor x i t k ≤
    (if k = i then 1 else 2 * W i k)
  by_cases e : k = i
  · rw [ite_eq_left e, e, lagrangeFactor_self]
    exact ⟨le_shift [] (le_of_lt (two_pos (K := K))), le_refl _⟩
  · rw [ite_eq_right e, lagrangeFactor_ne x t e]
    have h1 := hx k hk
    have h2 := hW k hk e
    refine abs_mul_le ?_ ?_ h2.1 h2.2
    · exact le_shift [t, x k] (add_nonneg (sub_nonneg ht.1) (sub_nonneg h1.2))
    · exact le_shift [t, x k] (add_nonneg (sub_nonneg ht.2) (sub_nonneg h1.1))

/-- Constructive lower bound: nodal values in `[0, M]` bound the polynomial on all of `[-1, 1]`. -/
theorem lagrange_lower_boundW {d : Nat} {f : K → K} (hf : IsPoly (d + 1) f) {x : Nat → K}
    (hd : Distinct (d + 1) x) (hx : ∀ k, k < d + 1 → -1 ≤ x k ∧ x k ≤ 1) {W : Nat → Nat → K}
    (hW : ∀ i k, i < d + 1 → k < d + 1 → k ≠ i →
      -(W i k) ≤ (x i - x k)⁻¹ ∧ (x i - x k)⁻¹ ≤ W i k)
    {M : K} (hM : ∀ k, k < d + 1 → 0 ≤ f (x k) ∧ f (x k) ≤ M) {t : K} (ht : -1 ≤ t ∧ t ≤ 1) :
    -(lagrangeBoundW (d + 1) W M) ≤ f t := by
  rw [lagrange_identity hf hd t]
  have h : sumN (d + 1) (fun i => (-M) * prodN (d + 1) (fun k => if k = i then 1 else 2 * W i k))
      ≤ sumN (d + 1) (fun i => f (x i) * lagrangeL (d + 1) x i t) := by
    refine sumN_le (fun i hi => ?_)
    have hb := lagrangeL_abs_le hx ht (hW i · hi)
    have hv := hM i hi
    show (-M) * prodN (d + 1) (fun k => if k = i then 1 else 2 * W i k)
      ≤ f (x i) * lagrangeL (d + 1) x i t
    generalize prodN (d + 1) (fun k => if k = i then 1 else 2 * W i k) = N at *
    generalize lagrangeL (d + 1) x i t = L at *
    have hN : 0 ≤ N := nonneg_of_mul two_pos (le_shift [N] (le_trans hb.1 hb.2))
    exact le_shift [f (x i), M, N, L] (add_nonneg (mul_nonneg hv.1 (sub_nonneg hb.1))
      (mul_nonneg (sub_nonneg hv.2) hN))
  rw [sumN_mul] at h
  refine le_trans (le_of_eq ?_) h
  show -(M * _) = -M * _
  exact (neg_mul' _ _).symm

/-- `|w| ≤ 1 + w^2`. -/
theorem abs_le_one_add_sq (w : K) : -(1 + w * w) ≤ w ∧ w ≤ 1 + w * w := by
  have h3 : (0 : K) ≤ 3 := nat_nonneg 3
  have h4 : (0 : K) < 4 := nat_pos 3
  constructor
  · refine le_of_mul_le h4 ?_
    exact le_shift [w] (add_nonneg (sq_nonneg (2 * w + 1)) h3)
  · refine le_of_mul_le h4 ?_
    exact le_shift [w] (add_nonneg (sq_nonneg (2 * w - 1)) h3)

/-- The lower bound with the explicit constant `lagrangeBound`, depending only on the nodes. -/
theorem lagrange_lower_bound {d : Nat} {f : K → K} (hf : IsPoly (d + 1) f) {x : Nat → K}
    (hd : Distinct (d + 1) x) (hx : ∀ k, k < d + 1 → -1 ≤ x k ∧ x k ≤ 1)
    {M : K} (hM : ∀ k, k < d + 1 → 0 ≤ f (x k) ∧ f (x k) ≤ M) {t : K} (ht : -1 ≤ t ∧ t ≤ 1) :
    -(lagrangeBound (d + 1) x M) ≤ f t :=
  lagrange_lower_boundW hf hd hx (fun _ _ _ _ _ => abs_le_one_add_sq _) hM ht
end Lagrange

end BlochSupercell
