import ChoiLamPhase.Arith
/-
Lagrange's four-square theorem over `Nat`, with no axioms: Euler's identity, the pigeonhole
solution of `x^2 + y^2 + 1 = 0 mod p`, and Euler's descent.
-/
set_option genInjectivity false
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 0

namespace ChoiLam

/-! ### Bounded search and primes -/

theorem search (P : Nat → Prop) (dec : ∀ n, P n ∨ ¬ P n) :
    ∀ n, (∃ d, d < n ∧ P d) ∨ (∀ d, d < n → ¬ P d)
  | 0 => .inr (fun _ h => absurd h (Nat.not_lt_zero _))
  | n + 1 => match search P dec n with
    | .inl ⟨d, h, hp⟩ => .inl ⟨d, Nat.lt_succ_of_lt h, hp⟩
    | .inr hn => match dec n with
      | .inl hp => .inl ⟨n, Nat.lt_succ_self n, hp⟩
      | .inr hp => .inr (fun d hd => match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with
        | .inl h => hn d h
        | .inr h => by rw [h]; exact hp)

theorem dec_and {p q : Prop} : (p ∨ ¬ p) → (q ∨ ¬ q) → ((p ∧ q) ∨ ¬ (p ∧ q))
  | .inl hp, .inl hq => .inl ⟨hp, hq⟩
  | .inr hp, _ => .inr (fun h => hp h.1)
  | .inl _, .inr hq => .inr (fun h => hq h.2)

theorem dec_eq (a b : Nat) : a = b ∨ ¬ a = b := match Nat.decEq a b with
  | .isTrue h => .inl h
  | .isFalse h => .inr h

theorem dec_lt (a b : Nat) : a < b ∨ ¬ a < b := match Nat.decLt a b with
  | .isTrue h => .inl h
  | .isFalse h => .inr h

/-- Remainder is unique: a proper remainder of a multiple vanishes. -/
theorem mod_mul (g c : Nat) (hg : 0 < g) : g * c % g = 0 := by
  have h := div_mod (g * c) g hg
  have hr := Nat.mod_lt (g * c) hg
  generalize g * c / g = q at h
  generalize g * c % g = r at h hr
  cases Nat.lt_or_ge q c with
  | inl hl =>
    have h1 : g * (q + 1) ≤ g * c := Nat.mul_le_mul_left g hl
    rw [← h, Nat.mul_succ] at h1
    exact absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr (g * q)) h1) (Nat.lt_irrefl _)
  | inr hl =>
    have h1 : g * c ≤ g * q := Nat.mul_le_mul_left g hl
    cases r with
    | zero => rfl
    | succ r =>
      have h2 : g * q < g * c := by
        rw [← h]; exact Nat.lt_add_of_pos_right (Nat.succ_pos r)
      exact absurd (Nat.lt_of_lt_of_le h2 h1) (Nat.lt_irrefl _)

/-- Divisibility is decidable. -/
theorem dec_dvd (d n : Nat) (hd : 0 < d) : (∃ c, n = d * c) ∨ ¬ ∃ c, n = d * c := by
  cases dec_eq (n % d) 0 with
  | inl h =>
    refine .inl ⟨n / d, ?_⟩
    have h1 := div_mod n d hd
    rw [h] at h1; exact h1.symm
  | inr h =>
    refine .inr (fun ⟨c, hc⟩ => h ?_)
    rw [hc]; exact mod_mul d c hd

/-- Primality. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d c, p = d * c → d = 1 ∨ d = p

theorem exists_prime : ∀ (b n : Nat), n < b → 1 < n → ∃ p m, Prime p ∧ n = p * m
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | b + 1, n, h, h1 => by
    have hs := search (fun d => 1 < d ∧ ∃ c, n = d * c) (fun d => by
      cases dec_lt 1 d with
      | inl hd => exact dec_and (.inl hd) (dec_dvd d n (Nat.lt_trans Nat.one_pos hd))
      | inr hd => exact .inr (fun h => hd h.1)) n
    cases hs with
    | inl hs =>
      obtain ⟨d, hdn, hd1, c, hc⟩ := hs
      obtain ⟨p, m, hp, hm⟩ := exists_prime b d
        (Nat.lt_of_lt_of_le hdn (Nat.le_of_lt_succ h)) hd1
      exact ⟨p, m * c, hp, by rw [hc, hm]; exact semi_eq [p, m, c]⟩
    | inr hs =>
      refine ⟨n, 1, ⟨h1, fun d c hdc => ?_⟩, (Nat.mul_one n).symm⟩
      have hc : 0 < c := by
        cases c with
        | zero => rw [hdc] at h1; exact absurd h1 (Nat.not_lt_zero _)
        | succ c => exact Nat.succ_pos c
      have hle : d ≤ n := by rw [hdc]; exact Nat.le_mul_of_pos_right d hc
      cases Nat.lt_or_eq_of_le hle with
      | inr h => exact .inr h
      | inl h =>
        cases Nat.lt_trichotomy d 1 with
        | inl h0 =>
          have h0 : d = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)
          rw [h0, Nat.mul_comm] at hdc
          rw [hdc] at h1; exact absurd h1 (Nat.not_lt_zero _)
        | inr h0 => cases h0 with
          | inl h0 => exact .inl h0
          | inr h0 => exact absurd ⟨h0, c, hdc⟩ (hs d h)

/-- An integer multiple equation between naturals has a natural cofactor. -/
theorem nat_cofactor {p k : Nat} (hp : 0 < p) : ∀ {W : Int}, (p : Int) = (k : Int) * W → ∃ w, p = k * w
  | .ofNat w, h => ⟨w, Int.ofNat.inj h⟩
  | .negSucc w, h => by
    have h : Int.ofNat p = Int.negOfNat (k * (w + 1)) := h
    cases hz : k * (w + 1) with
    | zero =>
      rw [hz] at h
      have h : p = 0 := Int.ofNat.inj h
      rw [h] at hp; exact absurd hp (Nat.lt_irrefl 0)
    | succ z => rw [hz] at h; exact nomatch h

/-- Euclid's lemma. -/
theorem Prime.euclid {p a b c : Nat} (hp : Prime p) (h : a * b = p * c) :
    (∃ x, a = p * x) ∨ ∃ x, b = p * x := by
  obtain ⟨u, hu⟩ := gcd_dvd_left p a
  obtain ⟨v, hv⟩ := gcd_dvd_right p a
  obtain ⟨x, y, hxy⟩ := gcd_bezout p a
  cases hp.2 _ _ hu with
  | inl h1 =>
    rw [h1] at hxy
    have h3 : (a : Int) * (b : Int) = (p : Int) * (c : Int) := congrArg Int.ofNat h
    have h4 := int_euclid hxy.symm (c : Int) h3
    cases Nat.eq_zero_or_pos b with
    | inl hb => exact .inr ⟨0, hb⟩
    | inr hb => exact .inr (nat_cofactor hb h4)
  | inr h1 => rw [h1] at hv; exact .inl ⟨v, hv⟩

/-! ### Pigeonhole -/

theorem pigeon : ∀ (n : Nat) (f : Nat → Nat), (∀ i, i < n + 1 → f i < n) →
    ∃ i j, i < j ∧ j < n + 1 ∧ f i = f j
  | 0, f, h => absurd (h 0 Nat.one_pos) (Nat.not_lt_zero _)
  | n + 1, f, h => by
    cases search (fun i => f i = f (n + 1)) (fun i => dec_eq _ _) (n + 1) with
    | inl hs =>
      obtain ⟨i, hi, he⟩ := hs
      exact ⟨i, n + 1, hi, Nat.lt_succ_self _, he⟩
    | inr hs =>
      have hv := h (n + 1) (Nat.lt_succ_self _)
      have hg : ∀ i, i < n + 1 → (if f i = n then f (n + 1) else f i) < n := by
        intro i hi
        have hfi := h i (Nat.lt_succ_of_lt hi)
        cases Nat.decEq (f i) n with
        | isTrue e =>
          rw [ite_eq_left e]
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hv) (fun e2 => hs i hi (e.trans e2.symm))
        | isFalse e =>
          rw [ite_eq_right e]
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hfi) e
      obtain ⟨i, j, hij, hj, he⟩ := pigeon n (fun i => if f i = n then f (n + 1) else f i) hg
      refine ⟨i, j, hij, Nat.lt_succ_of_lt hj, ?_⟩
      have he : (if f i = n then f (n + 1) else f i) = (if f j = n then f (n + 1) else f j) := he
      cases Nat.decEq (f i) n with
      | isTrue e =>
        cases Nat.decEq (f j) n with
        | isTrue e2 => exact e.trans e2.symm
        | isFalse e2 =>
          rw [ite_eq_left e, ite_eq_right e2] at he
          exact absurd he.symm (hs j hj)
      | isFalse e =>
        cases Nat.decEq (f j) n with
        | isTrue e2 =>
          rw [ite_eq_right e, ite_eq_left e2] at he
          exact absurd he (hs i (Nat.lt_trans hij hj))
        | isFalse e2 =>
          rw [ite_eq_right e, ite_eq_right e2] at he
          exact he

/-- Two injective maps of `[0, m]` into `[0, 2m]` have a common value. -/
theorem two_maps (m : Nat) (A B : Nat → Nat) (hA : ∀ i, i ≤ m → A i < 2 * m + 1)
    (hB : ∀ i, i ≤ m → B i < 2 * m + 1)
    (iA : ∀ i j, i < j → j ≤ m → A i ≠ A j) (iB : ∀ i j, i < j → j ≤ m → B i ≠ B j) :
    ∃ i j, i ≤ m ∧ j ≤ m ∧ A i = B j := by
  have hsub : ∀ i, m + 1 ≤ i → i < 2 * m + 1 + 1 → ∃ k, i = m + 1 + k ∧ k ≤ m ∧ i - (m + 1) = k := by
    intro i h1 h2
    obtain ⟨k, hk⟩ := Nat.le.dest h1
    refine ⟨k, hk.symm, ?_, ?_⟩
    · rw [← hk] at h2
      have h3 : (m + 1) + k < (m + 1) + (m + 1) :=
        Nat.lt_of_lt_of_eq h2 (semi_eq [m])
      exact Nat.le_of_lt_succ (Nat.lt_of_add_lt_add_left h3)
    · rw [← hk]
      have aux : ∀ a b : Nat, a + b - a = b := by
        intro a b
        induction a with
        | zero => exact Nat.zero_add b
        | succ a ih => rw [Nat.succ_add, Nat.succ_sub_succ]; exact ih
      exact aux _ _
  obtain ⟨i, j, hij, hj, he⟩ := pigeon (2 * m + 1)
    (fun i => if i < m + 1 then A i else B (i - (m + 1))) (by
      intro i hi
      cases Nat.decLt i (m + 1) with
      | isTrue h =>
        exact hA i (Nat.le_of_lt_succ h)
      | isFalse h =>
        show B (i - (m + 1)) < _
        obtain ⟨k, _, hk, hk2⟩ := hsub i (Nat.ge_of_not_lt h) hi
        rw [hk2]; exact hB k hk)
  have he : (if i < m + 1 then A i else B (i - (m + 1))) = (if j < m + 1 then A j else B (j - (m + 1))) := he
  cases Nat.decLt i (m + 1) with
  | isTrue h =>
    cases Nat.decLt j (m + 1) with
    | isTrue h' =>
      rw [ite_eq_left h, ite_eq_left h'] at he
      exact absurd he (iA i j hij (Nat.le_of_lt_succ h'))
    | isFalse h' =>
      rw [ite_eq_left h, ite_eq_right h'] at he
      obtain ⟨k, _, hk, hk2⟩ := hsub j (Nat.ge_of_not_lt h') hj
      rw [hk2] at he
      exact ⟨i, k, Nat.le_of_lt_succ h, hk, he⟩
  | isFalse h =>
    have h' : ¬ j < m + 1 := fun h2 => h (Nat.lt_trans hij h2)
    rw [ite_eq_right h, ite_eq_right h'] at he
    obtain ⟨k, hk0, _, hk2⟩ := hsub i (Nat.ge_of_not_lt h) (Nat.lt_trans hij hj)
    obtain ⟨l, hl0, hl, hl2⟩ := hsub j (Nat.ge_of_not_lt h') hj
    rw [hk2, hl2] at he
    rw [hk0, hl0] at hij
    exact absurd he (iB k l (Nat.lt_of_add_lt_add_left hij) hl)

/-! ### Squares modulo an odd prime -/

theorem sq_mod_inj {p m : Nat} (hp : Prime p) (hpm : p = 2 * m + 1) (i j : Nat) (hij : i < j)
    (hj : j ≤ m) : i * i % p ≠ j * j % p := by
  intro he
  have hp0 : 0 < p := Nat.lt_trans Nat.one_pos hp.1
  have h1 := div_mod (i * i) p hp0
  have h2 := div_mod (j * j) p hp0
  rw [he] at h1
  obtain ⟨k, hk⟩ := Nat.le.dest (Nat.le_of_lt hij)
  have hk0 : 0 < k := by
    cases k with
    | zero => rw [← hk] at hij; exact absurd hij (Nat.lt_irrefl _)
    | succ k => exact Nat.succ_pos k
  have hbig : 0 < i + j := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le i) hij) (Nat.le_add_left j i)
  have hlt : i + j < p := by
    rw [hpm]
    have h3 : i + j ≤ m + m := Nat.add_le_add (Nat.le_trans (Nat.le_of_lt hij) hj) hj
    exact Nat.lt_succ_of_le (Nat.le_trans h3 (Nat.le_of_eq (semi_eq [m])))
  have hkp : k < p := Nat.lt_of_le_of_lt (by rw [← hk]; exact Nat.le_trans (Nat.le_add_left k i) (Nat.le_add_left _ i)) hlt
  -- k * (i + j) = p * (qj - qi)
  have h5 : (k : Int) * ((i + j : Nat) : Int) = (p : Int) * (((j * j / p : Nat) : Int) - ((i * i / p : Nat) : Int)) := by
    have e1 : (p : Int) * ((i * i / p : Nat) : Int) + ((j * j % p : Nat) : Int) = (i : Int) * (i : Int) := congrArg Int.ofNat h1
    have e2 : (p : Int) * ((j * j / p : Nat) : Int) + ((j * j % p : Nat) : Int) = (j : Int) * (j : Int) := congrArg Int.ofNat h2
    have e3 : (i : Int) + (k : Int) = (j : Int) := congrArg Int.ofNat hk
    have e4 : ((i + j : Nat) : Int) = (i : Int) + (j : Int) := rfl
    rw [e4]
    generalize (p : Int) = P at *
    generalize ((i * i / p : Nat) : Int) = X at *
    generalize ((j * j / p : Nat) : Int) = Y at *
    generalize ((j * j % p : Nat) : Int) = Z at *
    generalize (i : Int) = I at *
    generalize (j : Int) = J at *
    generalize (k : Int) = L at *
    exact lc3 [P, X, Y, Z, I, J, L] 1 e1 (-1) e2 (I + J) e3
  have hprod : 0 < k * (i + j) := Nat.mul_pos hk0 hbig
  obtain ⟨w, hw⟩ := nat_cofactor (p := k * (i + j)) hprod h5
  have small : ∀ x, 0 < x → x < p → ¬ ∃ y, x = p * y := by
    intro x hx0 hxp ⟨y, hy⟩
    cases y with
    | zero => rw [hy] at hx0; exact absurd hx0 (Nat.lt_irrefl 0)
    | succ y =>
      rw [hy] at hxp
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right p (Nat.succ_pos y)) hxp) (Nat.lt_irrefl _)
  cases hp.euclid hw with
  | inl h => exact small k hk0 hkp h
  | inr h => exact small (i + j) hbig hlt h

/-- For an odd prime, `x^2 + y^2 + 1` is a proper multiple `k p` with `0 < k < p`. -/
theorem neg_one_two_squares {p m : Nat} (hp : Prime p) (hpm : p = 2 * m + 1) :
    ∃ x y k, x * x + y * y + 1 = k * p ∧ 0 < k ∧ k < p := by
  have hp0 : 0 < p := Nat.lt_trans Nat.one_pos hp.1
  have hr : ∀ i, i * i % p ≤ 2 * m := fun i => by
    have h := Nat.mod_lt (i * i) hp0
    exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq h hpm)
  have hsub : ∀ a b : Nat, a ≤ b → b - a + a = b := by
    intro a b h
    obtain ⟨k, hk⟩ := Nat.le.dest h
    rw [← hk]
    have aux : a + k - a = k := by
      clear hk h
      induction a with
      | zero => exact Nat.zero_add k
      | succ a ih => rw [Nat.succ_add, Nat.succ_sub_succ]; exact ih
    rw [aux]; exact Nat.add_comm _ _
  obtain ⟨x, y, hx, hy, hxy⟩ := two_maps m (fun i => i * i % p) (fun i => 2 * m - i * i % p)
    (fun i _ => Nat.lt_succ_of_le (hr i))
    (fun i _ => Nat.lt_succ_of_le (Nat.sub_le _ _))
    (fun i j => sq_mod_inj hp hpm i j)
    (fun i j hij hj he => by
      have h1 := hsub _ _ (hr i)
      have h2 := hsub _ _ (hr j)
      have he : 2 * m - i * i % p = 2 * m - j * j % p := he
      rw [he] at h1
      refine sq_mod_inj hp hpm i j hij hj (nat_add_right_cancel (c := 2 * m - j * j % p) ?_)
      rw [Nat.add_comm, h1, Nat.add_comm, h2])
  have hxy : x * x % p = 2 * m - y * y % p := hxy
  have h1 := hsub _ _ (hr y)
  rw [← hxy] at h1
  have dx := div_mod (x * x) p hp0
  have dy := div_mod (y * y) p hp0
  have key : x * x + y * y + 1 = (x * x / p + y * y / p + 1) * p := by
    generalize x * x / p = a at *
    generalize y * y / p = b at *
    generalize x * x % p = c at *
    generalize y * y % p = d at *
    rw [← dx, ← dy]
    have e : p * a + c + (p * b + d) + 1 = p * a + p * b + ((c + d) + 1) := semi_eq [p, a, b, c, d]
    rw [e, h1, ← hpm]; exact semi_eq [p, a, b]
  refine ⟨x, y, _, key, Nat.succ_pos _, ?_⟩
  generalize x * x / p + y * y / p + 1 = k at key
  cases Nat.lt_or_ge k p with
  | inl h => exact h
  | inr h =>
    have h2 : p * p ≤ k * p := Nat.mul_le_mul_right p h
    rw [← key] at h2
    have h3 : x * x + y * y + 1 ≤ m * m + m * m + 1 :=
      Nat.succ_le_succ (Nat.add_le_add (Nat.mul_self_le_mul_self hx) (Nat.mul_self_le_mul_self hy))
    have h4 := Nat.le_trans h2 h3
    have hm : 0 < m := by
      cases m with
      | zero => rw [hpm] at hp; exact absurd hp.1 (Nat.lt_irrefl _)
      | succ m => exact Nat.succ_pos m
    have h5 : p * p = (m * m + m * m + 1) + (2 * (m * m) + 4 * m) := by
      rw [hpm]; exact semi_eq [m]
    rw [h5] at h4
    have h6 : 0 < 2 * (m * m) + 4 * m := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 3) hm) (Nat.le_add_left _ _)
    exact absurd (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h6) h4) (Nat.lt_irrefl _)

/-! ### Symmetric residues -/

/-- Every integer is `m y + r` with `2 |r| ≤ m`; zero is sent to zero. -/
theorem sres (a : Int) (m : Nat) (hm : 0 < m) :
    ∃ y r : Int, a = (m : Int) * y + r ∧ 2 * r.natAbs ≤ m ∧ (a = 0 → r = 0) := by
  have nn : ∀ k : Nat, ∃ y r : Int, (k : Int) = (m : Int) * y + r ∧ 2 * r.natAbs ≤ m ∧ (k = 0 → r = 0) := by
    intro k
    have h := div_mod k m hm
    have hr := Nat.mod_lt k hm
    have h0 : k = 0 → k % m = 0 := fun e => by rw [e]; exact mod_mul m 0 hm
    have hI : (m : Int) * ((k / m : Nat) : Int) + ((k % m : Nat) : Int) = (k : Int) := congrArg Int.ofNat h
    generalize k / m = q at *
    generalize k % m = r at *
    cases Nat.lt_or_ge m (2 * r) with
    | inr hle => exact ⟨q, r, hI.symm, hle, fun e => by rw [h0 e]; rfl⟩
    | inl hlt =>
      obtain ⟨s, hs⟩ := Nat.le.dest (Nat.le_of_lt hr)
      refine ⟨(q : Int) + 1, -(s : Int), ?_, ?_, ?_⟩
      · have hsI : (r : Int) + (s : Int) = (m : Int) := congrArg Int.ofNat hs
        generalize (m : Int) = M at *
        generalize (r : Int) = R at *
        generalize (s : Int) = S at *
        generalize (q : Int) = Q at *
        generalize (k : Int) = Z at *
        exact lc2 [M, R, S, Q, Z] (-1) hI 1 hsI
      · rw [Int.natAbs_neg, Int.natAbs_natCast]
        have h1 : r + s < r + r := by
          rw [hs]; exact Nat.lt_of_lt_of_eq hlt (semi_eq [r])
        have h2 : s < r := Nat.lt_of_add_lt_add_left h1
        rw [← hs]
        exact Nat.le_trans (Nat.le_of_eq (semi_eq [s] : 2 * s = s + s))
          (Nat.add_le_add_right (Nat.le_of_lt h2) s)
      · intro e
        rw [h0 e] at hlt; exact absurd hlt (Nat.not_lt_zero _)
  cases Int.natAbs_eq a with
  | inl e =>
    obtain ⟨y, r, h1, h2, h3⟩ := nn a.natAbs
    exact ⟨y, r, e.trans h1, h2, fun h => h3 (by rw [h]; rfl)⟩
  | inr e =>
    obtain ⟨y, r, h1, h2, h3⟩ := nn a.natAbs
    refine ⟨-y, -r, ?_, by rw [Int.natAbs_neg]; exact h2, fun h => by rw [h3 (by rw [h]; rfl)]; rfl⟩
    rw [e, h1]; generalize (m : Int) = M; exact ring_eq [M, y, r]

theorem sq_natAbs (r : Int) : r * r = ((r.natAbs * r.natAbs : Nat) : Int) := Int.natAbs_mul_self.symm

theorem four_sq_le {x m : Nat} (h : 2 * x ≤ m) : 4 * (x * x) ≤ m * m :=
  Nat.le_trans (Nat.le_of_eq (semi_eq [x] : 4 * (x * x) = (2 * x) * (2 * x))) (Nat.mul_self_le_mul_self h)

theorem nat_sq_inj {a b : Nat} (h : a * a = b * b) : a = b := by
  cases Nat.lt_trichotomy a b with
  | inl h1 => exact absurd h (Nat.ne_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h1))
  | inr h1 => cases h1 with
    | inl h1 => exact h1
    | inr h1 => exact absurd h.symm (Nat.ne_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h1))

/-- Four numbers bounded by `n` with sum `4n` all equal `n`. -/
theorem all_max {a b c d n : Nat} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) (hd : d ≤ n)
    (h : a + b + c + d = 4 * n) : a = n := by
  cases Nat.lt_or_eq_of_le ha with
  | inr h1 => exact h1
  | inl h1 =>
    have h2 : a + b + c + d < n + n + n + n :=
      Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le h1 hb) hc) hd
    rw [h] at h2
    exact absurd (Nat.lt_of_lt_of_eq h2 (semi_eq [n] : n + n + n + n = 4 * n)) (Nat.lt_irrefl _)

/-- A residue of maximal size is a half-modulus up to sign. -/
theorem half_sign {r : Int} {k : Nat} (h : 4 * (r.natAbs * r.natAbs) = k * k) :
    ∃ e : Int, 2 * r = (k : Int) * e := by
  have h1 : 2 * r.natAbs = k := nat_sq_inj ((semi_eq [r.natAbs] :
    (2 * r.natAbs) * (2 * r.natAbs) = 4 * (r.natAbs * r.natAbs)).trans h)
  have h2 : 2 * (r.natAbs : Int) = (k : Int) := congrArg Int.ofNat h1
  cases Int.natAbs_eq r with
  | inl e =>
    refine ⟨1, ?_⟩
    generalize (r.natAbs : Int) = n at *
    generalize (k : Int) = K at *
    rw [e]; exact lc1 [n, K] 1 h2
  | inr e =>
    refine ⟨-1, ?_⟩
    generalize (r.natAbs : Int) = n at *
    generalize (k : Int) = K at *
    rw [e]; exact lc1 [n, K] (-1) h2

/-! ### Euler's identity and descent -/

/-- `n` is a sum of four integer squares. -/
def Four (n : Int) : Prop := ∃ a b c d : Int, a * a + b * b + c * c + d * d = n

/-- Euler's four-square identity. -/
theorem euler_identity (a b c d x y z w : Int) :
    (a * a + b * b + c * c + d * d) * (x * x + y * y + z * z + w * w) =
    (a * x + b * y + c * z + d * w) * (a * x + b * y + c * z + d * w) +
    (a * y - b * x + c * w - d * z) * (a * y - b * x + c * w - d * z) +
    (a * z - c * x + d * y - b * w) * (a * z - c * x + d * y - b * w) +
    (a * w - d * x + b * z - c * y) * (a * w - d * x + b * z - c * y) :=
  ring_eq [a, b, c, d, x, y, z, w]

theorem Four.mul {m n : Int} : Four m → Four n → Four (m * n)
  | ⟨a, b, c, d, h⟩, ⟨x, y, z, w, h'⟩ => ⟨_, _, _, _,
      (euler_identity a b c d x y z w).symm.trans (by rw [h, h'])⟩

/-- One descent step: a multiple `k p` with `1 < k < p` yields a smaller multiple. -/
theorem descent_step {p k : Nat} (hp : Prime p) (hk1 : 1 < k) (hkp : k < p)
    (h : Four ((k : Int) * (p : Int))) : ∃ k', 0 < k' ∧ k' < k ∧ Four ((k' : Int) * (p : Int)) := by
  have hk0 : 0 < k := Nat.lt_trans Nat.one_pos hk1
  have hp0 : 0 < p := Nat.lt_trans hk0 hkp
  have nodiv : ∀ W : Int, (k : Int) * (p : Int) = (k : Int) * ((k : Int) * W) → False := by
    intro W hW
    have h1 : (p : Int) = (k : Int) * W := by
      apply int_cancel (ofNat_ne hk0)
      generalize (k : Int) = K at *
      generalize (p : Int) = P at *
      exact lc1 [K, P, W] 1 hW
    obtain ⟨w, hw⟩ := nat_cofactor hp0 h1
    cases hp.2 _ _ hw with
    | inl h => rw [h] at hk1; exact absurd hk1 (Nat.lt_irrefl _)
    | inr h => rw [h] at hkp; exact absurd hkp (Nat.lt_irrefl _)
  obtain ⟨a, b, c, d, h⟩ := h
  obtain ⟨y1, r1, e1, b1, _⟩ := sres a k hk0
  obtain ⟨y2, r2, e2, b2, _⟩ := sres b k hk0
  obtain ⟨y3, r3, e3, b3, _⟩ := sres c k hk0
  obtain ⟨y4, r4, e4, b4, _⟩ := sres d k hk0
  have f1 := four_sq_le b1
  have f2 := four_sq_le b2
  have f3 := four_sq_le b3
  have f4 := four_sq_le b4
  rw [e1, e2, e3, e4] at h
  -- the residual sum is a natural multiple of k
  have hR : r1 * r1 + r2 * r2 + r3 * r3 + r4 * r4 =
      ((r1.natAbs * r1.natAbs + r2.natAbs * r2.natAbs + r3.natAbs * r3.natAbs + r4.natAbs * r4.natAbs : Nat) : Int) := by
    rw [sq_natAbs r1, sq_natAbs r2, sq_natAbs r3, sq_natAbs r4]; rfl
  have hbound : 4 * (r1.natAbs * r1.natAbs + r2.natAbs * r2.natAbs + r3.natAbs * r3.natAbs + r4.natAbs * r4.natAbs) ≤ 4 * (k * k) := by
    have h1 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add f1 f2) f3) f4
    generalize r1.natAbs * r1.natAbs = n1 at *
    generalize r2.natAbs * r2.natAbs = n2 at *
    generalize r3.natAbs * r3.natAbs = n3 at *
    generalize r4.natAbs * r4.natAbs = n4 at *
    exact Nat.le_trans (Nat.le_of_eq (semi_eq [n1, n2, n3, n4]))
      (Nat.le_trans h1 (Nat.le_of_eq (semi_eq [k])))
  have hbound := Nat.le_of_mul_le_mul_left hbound (Nat.succ_pos 3)
  have hmul : r1 * r1 + r2 * r2 + r3 * r3 + r4 * r4 = (k : Int) *
      ((p : Int) - (k : Int) * (y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4) -
        2 * (y1 * r1 + y2 * r2 + y3 * r3 + y4 * r4)) := by
    generalize (k : Int) = K at *
    generalize (p : Int) = P at *
    exact lc1 [K, P, y1, y2, y3, y4, r1, r2, r3, r4] 1 h
  cases Nat.eq_zero_or_pos (r1.natAbs * r1.natAbs + r2.natAbs * r2.natAbs + r3.natAbs * r3.natAbs + r4.natAbs * r4.natAbs) with
  | inl hz =>
    -- all residues vanish
    refine (nodiv (y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4) ?_).elim
    have z4 := Nat.eq_zero_of_add_eq_zero hz
    have z3 := Nat.eq_zero_of_add_eq_zero z4.1
    have z2 := Nat.eq_zero_of_add_eq_zero z3.1
    have zz : ∀ r : Int, r.natAbs * r.natAbs = 0 → r = 0 := fun r hr => by
      have h1 := sq_natAbs r
      rw [hr] at h1
      exact (int_mul_eq_zero h1).elim id id
    rw [zz r1 z2.1, zz r2 z2.2, zz r3 z3.2, zz r4 z4.2] at h
    generalize (k : Int) = K at *
    generalize (p : Int) = P at *
    exact lc1 [K, P, y1, y2, y3, y4] (-1) h
  | inr hpos =>
    rw [hR] at hmul
    obtain ⟨k', hk'⟩ := nat_cofactor hpos hmul
    have hk'le : k' ≤ k := by
      rw [hk'] at hbound; exact Nat.le_of_mul_le_mul_left hbound hk0
    have hk'0 : 0 < k' := by
      cases k' with
      | zero => rw [hk'] at hpos; exact absurd hpos (Nat.lt_irrefl _)
      | succ k' => exact Nat.succ_pos k'
    have hRk : r1 * r1 + r2 * r2 + r3 * r3 + r4 * r4 = (k : Int) * (k' : Int) :=
      hR.trans (congrArg Int.ofNat hk')
    cases Nat.lt_or_eq_of_le hk'le with
    | inr heq =>
      -- extremal case: every residue is a half-modulus
      rw [heq] at hk'
      have hs : 4 * (r1.natAbs * r1.natAbs) + 4 * (r2.natAbs * r2.natAbs) + 4 * (r3.natAbs * r3.natAbs) + 4 * (r4.natAbs * r4.natAbs) = 4 * (k * k) := by
        rw [← hk']
        generalize r1.natAbs * r1.natAbs = n1
        generalize r2.natAbs * r2.natAbs = n2
        generalize r3.natAbs * r3.natAbs = n3
        generalize r4.natAbs * r4.natAbs = n4
        exact semi_eq [n1, n2, n3, n4]
      obtain ⟨s1, t1⟩ := half_sign (all_max f1 f2 f3 f4 hs)
      obtain ⟨s2, t2⟩ := half_sign (all_max f2 f1 f3 f4 (by
        rw [Nat.add_comm (4 * (r2.natAbs * r2.natAbs))]; exact hs))
      obtain ⟨s3, t3⟩ := half_sign (all_max f3 f1 f2 f4 (by
        rw [Nat.add_comm (4 * (r3.natAbs * r3.natAbs)), Nat.add_right_comm (4 * (r1.natAbs * r1.natAbs))]
        exact hs))
      obtain ⟨s4, t4⟩ := half_sign (all_max f4 f1 f2 f3 (by
        rw [Nat.add_comm (4 * (r4.natAbs * r4.natAbs)), Nat.add_right_comm (4 * (r1.natAbs * r1.natAbs)),
          Nat.add_right_comm (4 * (r1.natAbs * r1.natAbs) + 4 * (r2.natAbs * r2.natAbs))]
        exact hs))
      rw [heq] at hRk
      refine (nodiv (y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 + (y1 * s1 + y2 * s2 + y3 * s3 + y4 * s4) + 1) ?_).elim
      have h2 : (k : Int) * (p : Int) = (k : Int) * (k : Int) * (y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4) + (k : Int) * (y1 * (2 * r1) + y2 * (2 * r2) + y3 * (2 * r3) + y4 * (2 * r4)) + (k : Int) * (k : Int) := by
        generalize (k : Int) = K at *
        generalize (p : Int) = P at *
        exact lc2 [K, P, y1, y2, y3, y4, r1, r2, r3, r4] (-1) h 1 hRk
      rw [t1, t2, t3, t4] at h2
      generalize (k : Int) = K at *
      generalize (p : Int) = P at *
      exact h2.trans (ring_eq [K, y1, y2, y3, y4, s1, s2, s3, s4])
    | inl hlt =>
      refine ⟨k', hk'0, hlt, y1 * r1 + y2 * r2 + y3 * r3 + y4 * r4 + (k' : Int),
        y1 * r2 - y2 * r1 + y3 * r4 - y4 * r3, y1 * r3 - y3 * r1 + y4 * r2 - y2 * r4,
        y1 * r4 - y4 * r1 + y2 * r3 - y3 * r2, ?_⟩
      have hc : (p : Int) = (k : Int) * (y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4) + 2 * (y1 * r1 + y2 * r2 + y3 * r3 + y4 * r4) + (k' : Int) := by
        apply int_cancel (ofNat_ne hk0)
        generalize (k : Int) = K at *
        generalize (p : Int) = P at *
        generalize (k' : Int) = L at *
        exact lc2 [K, P, L, y1, y2, y3, y4, r1, r2, r3, r4] (-1) h 1 hRk
      generalize (k : Int) = K at *
      generalize (p : Int) = P at *
      generalize (k' : Int) = L at *
      exact lc2 [K, P, L, y1, y2, y3, y4, r1, r2, r3, r4] (y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4) hRk (-L) hc

theorem four_descend {p : Nat} (hp : Prime p) : ∀ (b k : Nat), k < b → 0 < k → k < p →
    Four ((k : Int) * (p : Int)) → Four (p : Int)
  | 0, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | b + 1, k, hb, hk0, hkp, h => by
    cases Nat.lt_or_eq_of_le (hk0 : 1 ≤ k) with
    | inr h1 =>
      rw [← h1] at h
      have e : ((1 : Nat) : Int) * (p : Int) = (p : Int) := CSemi.one_mul _
      rw [e] at h; exact h
    | inl h1 =>
      obtain ⟨k', h0, hlt, h'⟩ := descent_step hp h1 hkp h
      exact four_descend hp b k' (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hb)) h0
        (Nat.lt_trans hlt hkp) h'

theorem parity : ∀ n : Nat, ∃ m, n = 2 * m ∨ n = 2 * m + 1
  | 0 => ⟨0, .inl rfl⟩
  | n + 1 => match parity n with
    | ⟨m, .inl h⟩ => ⟨m, .inr (congrArg Nat.succ h)⟩
    | ⟨m, .inr h⟩ => ⟨m + 1, .inl (congrArg Nat.succ h)⟩

theorem four_prime {p : Nat} (hp : Prime p) : Four (p : Int) := by
  obtain ⟨m, hm⟩ := parity p
  cases hm with
  | inl h =>
    cases hp.2 _ _ h with
    | inl h1 => exact absurd h1 (Nat.ne_of_gt (Nat.lt_succ_self 1))
    | inr h1 => rw [← h1]; exact ⟨1, 1, 0, 0, rfl⟩
  | inr h =>
    obtain ⟨x, y, k, hxy, hk0, hkp⟩ := neg_one_two_squares hp h
    refine four_descend hp (k + 1) k (Nat.lt_succ_self k) hk0 hkp ⟨x, y, 1, 0, ?_⟩
    have h1 : (x : Int) * (x : Int) + (y : Int) * (y : Int) + 1 = (k : Int) * (p : Int) := congrArg Int.ofNat hxy
    rw [← h1]
    generalize (x : Int) = X
    generalize (y : Int) = Y
    exact ring_eq [X, Y]

theorem four_all : ∀ (b n : Nat), n < b → Four (n : Int)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | b + 1, n, h => by
    cases Nat.lt_or_ge 1 n with
    | inr h1 =>
      cases Nat.le_or_eq_of_le_succ h1 with
      | inl h2 => rw [Nat.eq_zero_of_le_zero h2]; exact ⟨0, 0, 0, 0, rfl⟩
      | inr h2 => rw [h2]; exact ⟨1, 0, 0, 0, rfl⟩
    | inl h1 =>
      obtain ⟨p, m, hp, hm⟩ := exists_prime (n + 1) n (Nat.lt_succ_self n) h1
      have hm0 : 0 < m := by
        cases m with
        | zero => rw [hm] at h1; exact absurd h1 (Nat.not_lt_zero _)
        | succ m => exact Nat.succ_pos m
      have hmn : m < n := by
        rw [hm]
        exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hp.1 hm0 : 1 * m < p * m) rfl
          |> fun h => Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.one_mul m).symm) h
      have h3 := (four_prime hp).mul (four_all b m (Nat.lt_of_lt_of_le hmn (Nat.le_of_lt_succ h)))
      have e : (n : Int) = (p : Int) * (m : Int) := congrArg Int.ofNat hm
      rw [e]; exact h3

/-- Lagrange's four-square theorem over the natural numbers. -/
theorem lagrange (n : Nat) : ∃ a b c d : Nat, a * a + b * b + c * c + d * d = n := by
  obtain ⟨a, b, c, d, h⟩ := four_all (n + 1) n (Nat.lt_succ_self n)
  refine ⟨a.natAbs, b.natAbs, c.natAbs, d.natAbs, ?_⟩
  rw [sq_natAbs a, sq_natAbs b, sq_natAbs c, sq_natAbs d] at h
  exact Int.ofNat.inj h

end ChoiLam
