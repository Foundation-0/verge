import ChoiLamPhase.FourSquare
import ChoiLamPhase.RatQ
/-
Sums of at most four rational squares.

* Every nonnegative rational is a sum of four rational squares (from Lagrange).
* Davenport-Cassels descent: a natural number that is a sum of `k ≤ 3` rational squares is a sum of
  `k` integer squares; hence `SumSq k c` is decidable for `k ≤ 3`.
* Mod-8 infinite descent: explicit non-representability of 2, 3, 7 and 13.
-/
universe u v
set_option genInjectivity false
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 0

namespace ChoiLam

/-- Shape of a vector supported on its first `k` coordinates, for `k ≤ 3`. -/
def Pat {α : Type u} (z : α) (k : Nat) (a b c : α) : Prop :=
  (k < 1 → a = z) ∧ (k < 2 → b = z) ∧ (k < 3 → c = z)

/-- Davenport-Cassels descent, preserving the support. -/
theorem davenport_cassels (N : Nat) : ∀ (f q : Nat), q < f → 0 < q → ∀ a b c : Int,
    a * a + b * b + c * c = (N : Int) * ((q : Int) * (q : Int)) →
    ∃ a' b' c' : Int, a' * a' + b' * b' + c' * c' = (N : Int) ∧
      (a = 0 → a' = 0) ∧ (b = 0 → b' = 0) ∧ (c = 0 → c' = 0)
  | 0, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | f + 1, q, hf, hq, a, b, c, h => by
    obtain ⟨y1, r1, e1, b1, z1⟩ := sres a q hq
    obtain ⟨y2, r2, e2, b2, z2⟩ := sres b q hq
    obtain ⟨y3, r3, e3, b3, z3⟩ := sres c q hq
    have yz : ∀ {a y r : Int}, a = (q : Int) * y + r → (a = 0 → r = 0) → a = 0 → y = 0 := by
      intro a y r he hz ha
      rw [hz ha, ha] at he
      apply int_cancel (ofNat_ne hq)
      generalize (q : Int) = Q at *
      exact lc1 [Q, y] (-1) he
    have w1 := yz e1 z1
    have w2 := yz e2 z2
    have w3 := yz e3 z3
    have f1 := four_sq_le b1
    have f2 := four_sq_le b2
    have f3 := four_sq_le b3
    have hR : r1 * r1 + r2 * r2 + r3 * r3 =
        ((r1.natAbs * r1.natAbs + r2.natAbs * r2.natAbs + r3.natAbs * r3.natAbs : Nat) : Int) := by
      rw [sq_natAbs r1, sq_natAbs r2, sq_natAbs r3]; rfl
    have hbound : 4 * (r1.natAbs * r1.natAbs + r2.natAbs * r2.natAbs + r3.natAbs * r3.natAbs) ≤ q * (3 * q) := by
      have h1 := Nat.add_le_add (Nat.add_le_add f1 f2) f3
      generalize r1.natAbs * r1.natAbs = n1 at *
      generalize r2.natAbs * r2.natAbs = n2 at *
      generalize r3.natAbs * r3.natAbs = n3 at *
      exact Nat.le_trans (Nat.le_of_eq (semi_eq [n1, n2, n3]))
        (Nat.le_trans h1 (Nat.le_of_eq (semi_eq [q])))
    have hmul : r1 * r1 + r2 * r2 + r3 * r3 = (q : Int) *
        ((N : Int) * (q : Int) - (q : Int) * (y1 * y1 + y2 * y2 + y3 * y3) -
          2 * (y1 * r1 + y2 * r2 + y3 * r3)) := by
      rw [e1, e2, e3] at h
      generalize (q : Int) = Q at *
      generalize (N : Int) = M at *
      exact lc1 [Q, M, y1, y2, y3, r1, r2, r3] 1 h
    cases Nat.eq_zero_or_pos (r1.natAbs * r1.natAbs + r2.natAbs * r2.natAbs + r3.natAbs * r3.natAbs) with
    | inl hz =>
      refine ⟨y1, y2, y3, ?_, w1, w2, w3⟩
      have s3 := Nat.eq_zero_of_add_eq_zero hz
      have s2 := Nat.eq_zero_of_add_eq_zero s3.1
      have zz : ∀ r : Int, r.natAbs * r.natAbs = 0 → r = 0 := fun r hr => by
        have h1 := sq_natAbs r
        rw [hr] at h1
        exact (int_mul_eq_zero h1).elim id id
      rw [e1, e2, e3, zz r1 s2.1, zz r2 s2.2, zz r3 s3.2] at h
      apply int_cancel (ofNat_ne hq)
      apply int_cancel (ofNat_ne hq)
      generalize (q : Int) = Q at *
      generalize (N : Int) = M at *
      exact lc1 [Q, M, y1, y2, y3] 1 h
    | inr hpos =>
      rw [hR] at hmul
      obtain ⟨q', hq'⟩ := nat_cofactor hpos hmul
      have hq'0 : 0 < q' := by
        cases q' with
        | zero => rw [hq'] at hpos; exact absurd hpos (Nat.lt_irrefl _)
        | succ q' => exact Nat.succ_pos q'
      have hlt : q' < q := by
        rw [hq'] at hbound
        have h1 : q * (4 * q') ≤ q * (3 * q) :=
          Nat.le_trans (Nat.le_of_eq (semi_eq [q, q'])) hbound
        have h2 := Nat.le_of_mul_le_mul_left h1 hq
        cases Nat.lt_or_ge q' q with
        | inl h => exact h
        | inr h =>
          have h3 : 4 * q ≤ 3 * q := Nat.le_trans (Nat.mul_le_mul_left 4 h) h2
          have h4 := Nat.le_of_mul_le_mul_right h3 hq
          exact absurd h4 (Nat.not_le_of_lt (Nat.lt_succ_self 3))
      have hRk : r1 * r1 + r2 * r2 + r3 * r3 = (q : Int) * (q' : Int) :=
        hR.trans (congrArg Int.ofNat hq')
      have hH : (q : Int) * (y1 * y1 + y2 * y2 + y3 * y3) + 2 * (y1 * r1 + y2 * r2 + y3 * r3) + (q' : Int) = (N : Int) * (q : Int) := by
        rw [e1, e2, e3] at h
        apply int_cancel (ofNat_ne hq)
        generalize (q : Int) = Q at *
        generalize (N : Int) = M at *
        generalize (q' : Int) = L at *
        exact lc2 [Q, M, L, y1, y2, y3, r1, r2, r3] 1 h (-1) hRk
      obtain ⟨a', b', c', h', p1, p2, p3⟩ := davenport_cassels N f q'
        (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hf)) hq'0
        ((q' : Int) * y1 + (y1 * y1 + y2 * y2 + y3 * y3 - (N : Int)) * r1)
        ((q' : Int) * y2 + (y1 * y1 + y2 * y2 + y3 * y3 - (N : Int)) * r2)
        ((q' : Int) * y3 + (y1 * y1 + y2 * y2 + y3 * y3 - (N : Int)) * r3) (by
          generalize (q : Int) = Q at *
          generalize (N : Int) = M at *
          generalize (q' : Int) = L at *
          exact lc2 [Q, M, L, y1, y2, y3, r1, r2, r3]
            ((y1 * y1 + y2 * y2 + y3 * y3 - M) * (y1 * y1 + y2 * y2 + y3 * y3 - M)) hRk
            ((y1 * y1 + y2 * y2 + y3 * y3 - M) * L) hH)
      have zero : ∀ u v : Int, u * 0 + v * 0 = 0 := fun u v => ring_eq [u, v]
      exact ⟨a', b', c', h', fun h0 => p1 (by rw [w1 h0, z1 h0]; exact zero _ _),
        fun h0 => p2 (by rw [w2 h0, z2 h0]; exact zero _ _),
        fun h0 => p3 (by rw [w3 h0, z3 h0]; exact zero _ _)⟩

/-! ### Passing between rational and integer representations -/

/-- Integer as a rational. -/
def ratI (z : Int) : RatQ := RatQ.mk' z 1 Nat.one_pos

theorem ratI_rep (z : Int) : RatQ.Rep (ratI z) z 1 := RatQ.Rep.mk _ _ _

theorem ratI_mul (a b : Int) : ratI (a * b) = ratI a * ratI b :=
  (ratI_rep (a * b)).uniq ((ratI_rep a).mul (ratI_rep b))

theorem ratI_add (a b : Int) : ratI (a + b) = ratI a + ratI b :=
  (ratI_rep (a + b)).uniq (((ratI_rep a).add (ratI_rep b)).congr Nat.one_pos
    (by show (a * 1 + b * 1) * 1 = (a + b) * (1 * 1); exact ring_eq [a, b]))

theorem ratI_inj {a b : Int} (h : ratI a = ratI b) : a = b := by
  have h1 := (ratI_rep a).1
  have h2 := (ratI_rep b).1
  rw [h] at h1
  have h3 := h1.symm.trans h2
  exact int_cancel (ofNat_ne (ratI b).den_pos) h3

theorem ratI_nat (n : Nat) : ratI (n : Int) = CSemi.nat n := rfl

theorem ratI_ne {n : Nat} (h : 0 < n) : ratI (n : Int) ≠ 0 := by
  cases n with
  | zero => exact absurd h (Nat.lt_irrefl _)
  | succ n => exact ne_of_pos (nat_pos n)

/-- Clearing one denominator. -/
theorem den_mul (a : RatQ) : a * ratI (a.den : Int) = ratI a.num :=
  ((RatQ.Rep.self a).mul (ratI_rep _)).uniq ((ratI_rep _).congr (Nat.mul_pos a.den_pos Nat.one_pos)
    (by show a.num * ((a.den : Int) * 1) = a.num * (a.den : Int) * 1; exact ring_eq [a.num, (a.den : Int)]))

/-- Unpacking a sum of at most three squares. -/
theorem sumSq_three {K : Type u} [OField K] : ∀ {k : Nat}, k ≤ 3 → ∀ {c : K},
    SumSq k c → ∃ x y z : K, x * x + y * y + z * z = c ∧ Pat 0 k x y z
  | 0, _, c, ⟨_, h⟩ => ⟨0, 0, 0, by rw [← h]; exact (ring_eq [] : 0 * 0 + 0 * 0 + 0 * 0 = (0 : K)),
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | 1, _, c, ⟨g, h⟩ => ⟨g 0, 0, 0, by
      rw [← h]; exact (ring_eq [g 0] : g 0 * g 0 + 0 * 0 + 0 * 0 = g 0 * g 0 + 0),
      fun h => absurd h (Nat.lt_irrefl _), fun _ => rfl, fun _ => rfl⟩
  | 2, _, c, ⟨g, h⟩ => ⟨g 0, g 1, 0, by
      rw [← h]; exact (ring_eq [g 0, g 1] : g 0 * g 0 + g 1 * g 1 + 0 * 0 = g 0 * g 0 + (g 1 * g 1 + 0)),
      fun h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _), fun h => absurd h (Nat.lt_irrefl _), fun _ => rfl⟩
  | 3, _, c, ⟨g, h⟩ => ⟨g 0, g 1, g 2, by
      rw [← h]
      exact (ring_eq [g 0, g 1, g 2] : g 0 * g 0 + g 1 * g 1 + g 2 * g 2 = g 0 * g 0 + (g 1 * g 1 + (g 2 * g 2 + 0))),
      fun h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _),
      fun h => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero _),
      fun h => absurd h (Nat.lt_irrefl _)⟩
  | _ + 4, h, _, _ => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))) (Nat.not_succ_le_zero _)

/-- Sequence with four prescribed entries. -/
def seq4 {α : Type u} (a b c d : α) : Nat → α
  | 0 => a
  | 1 => b
  | 2 => c
  | _ + 3 => d

theorem three_sumSq {K : Type u} [OField K] : ∀ {k : Nat}, k ≤ 3 → ∀ {c : K},
    (∃ x y z : K, x * x + y * y + z * z = c ∧ Pat 0 k x y z) → SumSq k c
  | 0, _, c, ⟨x, y, z, h, p1, p2, p3⟩ => ⟨fun _ => 0, by
      rw [← h, p1 (Nat.lt_succ_self _), p2 (Nat.succ_pos _), p3 (Nat.succ_pos _)]
      exact (ring_eq [] : (0 : K) = 0 * 0 + 0 * 0 + 0 * 0)⟩
  | 1, _, c, ⟨x, y, z, h, _, p2, p3⟩ => ⟨seq4 x y z 0, by
      rw [← h, p2 (Nat.lt_succ_self _), p3 (Nat.succ_lt_succ (Nat.succ_pos _))]
      exact (ring_eq [x] : x * x + 0 = x * x + 0 * 0 + 0 * 0)⟩
  | 2, _, c, ⟨x, y, z, h, _, _, p3⟩ => ⟨seq4 x y z 0, by
      rw [← h, p3 (Nat.lt_succ_self _)]
      exact (ring_eq [x, y] : x * x + (y * y + 0) = x * x + y * y + 0 * 0)⟩
  | 3, _, c, ⟨x, y, z, h, _, _, _⟩ => ⟨seq4 x y z 0, by
      rw [← h]
      exact (ring_eq [x, y, z] : x * x + (y * y + (z * z + 0)) = x * x + y * y + z * z)⟩
  | _ + 4, h, _, _ => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))) (Nat.not_succ_le_zero _)

theorem Pat.map {α : Type u} {β : Type v} {z : α} {z' : β} {k : Nat} {a b c : α} {a' b' c' : β}
    (h : Pat z k a b c) (h1 : a = z → a' = z') (h2 : b = z → b' = z') (h3 : c = z → c' = z') :
    Pat z' k a' b' c' := ⟨fun h0 => h1 (h.1 h0), fun h0 => h2 (h.2.1 h0), fun h0 => h3 (h.2.2 h0)⟩

/-- Scaling a representation by a nonzero square. -/
theorem SumSq.scale {K : Type u} [OField K] {k : Nat} {c : K} (s : K) : SumSq k c → SumSq k (s * s * c)
  | ⟨g, h⟩ => ⟨fun i => s * g i, by
      rw [← h, ← sumN_mul]
      exact sumN_congr k (fun i _ => ring_eq [s, g i])⟩

/-- Rational representations of a natural number come from a common-denominator integer equation. -/
theorem clear_dens {N k : Nat} {x y z : RatQ} (h : x * x + y * y + z * z = ratI (N : Int))
    (hp : Pat 0 k x y z) : ∃ (q : Nat) (a b c : Int), 0 < q ∧
      a * a + b * b + c * c = (N : Int) * ((q : Int) * (q : Int)) ∧ Pat 0 k a b c := by
  refine ⟨x.den * y.den * z.den, x.num * (y.den : Int) * (z.den : Int), y.num * (x.den : Int) * (z.den : Int),
    z.num * (x.den : Int) * (y.den : Int), Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) z.den_pos, ?_, ?_⟩
  · apply ratI_inj
    have e : (((x.den * y.den * z.den : Nat)) : Int) = (x.den : Int) * (y.den : Int) * (z.den : Int) := rfl
    rw [e]
    have hx := den_mul x
    have hy := den_mul y
    have hz := den_mul z
    generalize (x.den : Int) = X at *
    generalize (y.den : Int) = Y at *
    generalize (z.den : Int) = Z at *
    rw [ratI_add, ratI_add, ratI_mul, ratI_mul, ratI_mul, ratI_mul, ratI_mul, ratI_mul, ratI_mul,
      ratI_mul, ratI_mul, ratI_mul, ratI_mul, ratI_mul, ratI_mul, ← hx, ← hy, ← hz, ← h]
    generalize ratI X = X'
    generalize ratI Y = Y'
    generalize ratI Z = Z'
    exact ring_eq [x, y, z, X', Y', Z']
  · have zn : ∀ {w : RatQ}, w = 0 → ∀ u v : Int, w.num * u * v = 0 := by
      intro w hw u v
      rw [hw]; exact (ring_eq [u, v] : 0 * u * v = 0)
    exact hp.map (fun h => zn h _ _) (fun h => zn h _ _) (fun h => zn h _ _)

/-- A rational `n / d` rescaled by `d^2` is the natural number `n d`. -/
theorem scale_den {c : RatQ} (hc : 0 < c) :
    ∃ N : Nat, ratI (c.den : Int) * ratI (c.den : Int) * c = ratI (N : Int) := by
  obtain ⟨k, hk⟩ := (RatQ.pos_iff_zero c).1 hc
  refine ⟨(k + 1) * c.den, ?_⟩
  have h := den_mul c
  rw [hk] at h
  have e : (((k + 1) * c.den : Nat) : Int) = Int.ofNat (k + 1) * (c.den : Int) := rfl
  rw [e, ratI_mul, ← h]
  generalize ratI (c.den : Int) = D
  exact ring_eq [c, D]

theorem dec_bounded (N : Nat) (P : Nat → Prop) (h : ∀ n, P n ∨ ¬ P n) (hb : ∀ n, P n → n < N) :
    (∃ n, P n) ∨ ¬ ∃ n, P n :=
  match search P h N with
  | .inl ⟨n, _, hp⟩ => .inl ⟨n, hp⟩
  | .inr hn => .inr (fun ⟨n, hp⟩ => hn n (hb n hp) hp)

theorem dec_imp {p q : Prop} : (p ∨ ¬ p) → (q ∨ ¬ q) → ((p → q) ∨ ¬ (p → q))
  | .inr hp, _ => .inl (fun h => absurd h hp)
  | .inl _, .inl hq => .inl (fun _ => hq)
  | .inl hp, .inr hq => .inr (fun h => hq (h hp))

/-- Natural-number version of the representation problem. -/
def NatRep (N k : Nat) : Prop := ∃ a b c : Nat, a * a + b * b + c * c = N ∧ Pat 0 k a b c

theorem natRep_dec (N k : Nat) : NatRep N k ∨ ¬ NatRep N k := by
  have sq_le : ∀ a : Nat, a ≤ a * a := fun a => by
    cases a with
    | zero => exact Nat.le_refl _
    | succ a => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos a)
  refine dec_bounded (N + 1) _ (fun a => dec_bounded (N + 1) _ (fun b => dec_bounded (N + 1) _
    (fun c => dec_and (dec_eq _ _) (dec_and (dec_imp (dec_lt _ _) (dec_eq _ _))
      (dec_and (dec_imp (dec_lt _ _) (dec_eq _ _)) (dec_imp (dec_lt _ _) (dec_eq _ _))))) ?_) ?_) ?_
  · intro c hc
    exact Nat.lt_succ_of_le (Nat.le_trans (sq_le c) (by rw [← hc.1]; exact Nat.le_add_left _ _))
  · intro b ⟨c, hc⟩
    refine Nat.lt_succ_of_le (Nat.le_trans (sq_le b) ?_)
    rw [← hc.1]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  · intro a ⟨b, c, hc⟩
    refine Nat.lt_succ_of_le (Nat.le_trans (sq_le a) ?_)
    rw [← hc.1]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- Rational and natural representability agree for at most three squares. -/
theorem sumSq_iff_natRep {k N : Nat} (hk : k ≤ 3) : SumSq k (ratI (N : Int)) ↔ NatRep N k := by
  constructor
  · intro h
    obtain ⟨x, y, z, h, hp⟩ := sumSq_three hk h
    obtain ⟨q, a, b, c, hq, h, hp⟩ := clear_dens h hp
    obtain ⟨a', b', c', h', p1, p2, p3⟩ := davenport_cassels N (q + 1) q (Nat.lt_succ_self q) hq a b c h
    have hp' := hp.map p1 p2 p3
    refine ⟨a'.natAbs, b'.natAbs, c'.natAbs, ?_, hp'.map (fun h => by rw [h]; rfl)
      (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl)⟩
    rw [sq_natAbs a', sq_natAbs b', sq_natAbs c'] at h'
    exact Int.ofNat.inj h'
  · intro ⟨a, b, c, h, hp⟩
    refine three_sumSq hk ⟨ratI a, ratI b, ratI c, ?_, hp.map (fun h => by rw [h]; rfl)
      (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl)⟩
    rw [← ratI_mul, ← ratI_mul, ← ratI_mul, ← ratI_add, ← ratI_add]
    exact congrArg (fun n : Nat => ratI (n : Int)) h

/-- Representability of a positive rational by at most three rational squares is decidable. -/
theorem sumSq_dec {k : Nat} (hk : k ≤ 3) {c : RatQ} (hc : 0 < c) : SumSq k c ∨ ¬ SumSq k c := by
  obtain ⟨N, hN⟩ := scale_den hc
  have hd := ratI_ne c.den_pos
  generalize ratI (c.den : Int) = D at *
  have back : SumSq k (ratI (N : Int)) → SumSq k c := fun h => by
    have h1 := h.scale (OField.inv D)
    have e : OField.inv D * OField.inv D * ratI (N : Int) = c := by
      rw [← hN]
      exact lc1 [D, OField.inv D, c] (c * D * OField.inv D + c) (mul_inv' hd)
    rw [e] at h1; exact h1
  cases natRep_dec N k with
  | inl h => exact .inl (back ((sumSq_iff_natRep hk).2 h))
  | inr h =>
    refine .inr (fun h1 => h ((sumSq_iff_natRep hk).1 ?_))
    have h2 := h1.scale D
    rw [hN] at h2; exact h2

/-- Being a rational square is decidable. -/
theorem isSquare_dec (c : RatQ) (hc : 0 < c) : (∃ x : RatQ, x * x = c) ∨ ¬ ∃ x : RatQ, x * x = c := by
  cases sumSq_dec (k := 1) (Nat.succ_le_succ (Nat.zero_le _)) hc with
  | inl h =>
    obtain ⟨g, h⟩ := h
    exact .inl ⟨g 0, (ring_eq [g 0] : g 0 * g 0 = g 0 * g 0 + 0).trans h⟩
  | inr h =>
    refine .inr (fun ⟨x, hx⟩ => h ⟨fun _ => x, ?_⟩)
    exact (ring_eq [x] : x * x + 0 = x * x).trans hx

/-- Every positive rational is a sum of four rational squares. -/
theorem sumSq_four (c : RatQ) (hc : 0 < c) : SumSq 4 c := by
  obtain ⟨N, hN⟩ := scale_den hc
  have hd := ratI_ne c.den_pos
  generalize ratI (c.den : Int) = D at *
  obtain ⟨a, b, x, y, h⟩ := lagrange N
  have h1 : ratI a * ratI a + ratI b * ratI b + ratI x * ratI x + ratI y * ratI y = ratI (N : Int) := by
    rw [← ratI_mul, ← ratI_mul, ← ratI_mul, ← ratI_mul, ← ratI_add, ← ratI_add, ← ratI_add]
    exact congrArg (fun n : Nat => ratI (n : Int)) h
  have h2 : SumSq 4 (ratI (N : Int)) := ⟨seq4 (ratI a) (ratI b) (ratI x) (ratI y), by
    rw [← h1]
    generalize ratI a = A
    generalize ratI b = B
    generalize ratI x = X
    generalize ratI y = Y
    exact (ring_eq [A, B, X, Y] : A * A + (B * B + (X * X + (Y * Y + 0))) = A * A + B * B + X * X + Y * Y)⟩
  have h3 := h2.scale (OField.inv D)
  have e : OField.inv D * OField.inv D * ratI (N : Int) = c := by
    rw [← hN]
    exact lc1 [D, OField.inv D, c] (c * D * OField.inv D + c) (mul_inv' hd)
  rw [e] at h3; exact h3

/-! ### Mod-8 infinite descent -/

/-- `N` admits no odd solution modulo 8 on the support `k`: whenever
`a^2 + b^2 + c^2 = N q^2 (mod 8)`, all four variables are even. -/
def EvenForced (N k : Nat) : Prop := ∀ a, a < 8 → ∀ b, b < 8 → ∀ c, c < 8 → ∀ q, q < 8 →
  (k < 2 → b = 0) → (k < 3 → c = 0) → (a * a + b * b + c * c) % 8 = N * (q * q) % 8 →
  a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ q % 2 = 0

theorem mod_eq_of {x y m u v : Nat} (hm : 0 < m) (h : x + m * u = y + m * v) : x % m = y % m := by
  have key : ∀ (x r q : Nat), r < m → x = m * q + r → x % m = r := by
    intro x r q hr hx
    have h1 := div_mod x m hm
    have h2 := Nat.mod_lt x hm
    generalize x / m = q' at h1
    generalize x % m = r' at h1 h2
    have h3 : m * q' + r' = m * q + r := h1.trans hx
    cases Nat.lt_trichotomy q' q with
    | inl hl =>
      have h4 : m * (q' + 1) ≤ m * q := Nat.mul_le_mul_left m hl
      rw [Nat.mul_succ] at h4
      have h5 : m * q' + r' < m * q := Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 _) h4
      rw [h3] at h5
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h5) (Nat.lt_irrefl _)
    | inr hl => cases hl with
      | inl hl =>
        rw [hl, Nat.add_comm, Nat.add_comm (m * q)] at h3
        exact nat_add_right_cancel h3
      | inr hl =>
        have h4 : m * (q + 1) ≤ m * q' := Nat.mul_le_mul_left m hl
        rw [Nat.mul_succ] at h4
        have h5 : m * q + r < m * q' := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _) h4
        rw [← h3] at h5
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h5) (Nat.lt_irrefl _)
  have hx := div_mod x m hm
  have hy := div_mod y m hm
  have rx := Nat.mod_lt x hm
  have ry := Nat.mod_lt y hm
  generalize x / m = a at *
  generalize y / m = b at *
  generalize x % m = r at *
  generalize y % m = s at *
  rw [← hx, ← hy] at h
  have h1 : m * (a + u) + r = m * (b + v) + s :=
    (semi_eq [m, a, u, r]).trans (h.trans (semi_eq [m, b, v, s]))
  have h2 := key _ r (a + u) rx rfl
  rw [h1] at h2
  exact h2.symm.trans (key _ s (b + v) ry rfl)

theorem mod8_sq (a : Nat) : ∃ u, a * a = (a % 8) * (a % 8) + 8 * u := by
  have h := div_mod a 8 (Nat.succ_pos 7)
  generalize a / 8 = q at h
  generalize a % 8 = r at h
  exact ⟨8 * (q * q) + 2 * (q * r), by rw [← h]; exact semi_eq [q, r]⟩

theorem even_of_mod8 {a : Nat} (h : a % 8 % 2 = 0) : ∃ b, a = 2 * b := by
  have h1 := div_mod a 8 (Nat.succ_pos 7)
  have h2 := div_mod (a % 8) 2 (Nat.succ_pos 1)
  rw [h] at h2
  generalize a % 8 / 2 = s at h2
  generalize a / 8 = q at h1
  exact ⟨4 * q + s, by rw [← h1, ← h2]; exact semi_eq [q, s]⟩

/-- Infinite descent: if evenness is forced mod 8 then `a^2 + b^2 + c^2 = N q^2` has no solution
with `q > 0`. -/
theorem even_descent {N k : Nat} (hE : EvenForced N k) : ∀ (f q : Nat), q < f → 0 < q → ∀ a b c : Nat,
    (k < 2 → b = 0) → (k < 3 → c = 0) → a * a + b * b + c * c = N * (q * q) → False
  | 0, _, h, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | f + 1, q, hf, hq, a, b, c, hb, hc, h => by
    have p8 : 0 < 8 := Nat.succ_pos 7
    have hm : ((a % 8) * (a % 8) + (b % 8) * (b % 8) + (c % 8) * (c % 8)) % 8 = N * ((q % 8) * (q % 8)) % 8 := by
      obtain ⟨u, hu⟩ := mod8_sq a
      obtain ⟨v, hv⟩ := mod8_sq b
      obtain ⟨w, hw⟩ := mod8_sq c
      obtain ⟨t, ht⟩ := mod8_sq q
      rw [hu, hv, hw, ht] at h
      refine mod_eq_of (u := u + v + w) (v := N * t) p8 ?_
      generalize a % 8 = a' at *
      generalize b % 8 = b' at *
      generalize c % 8 = c' at *
      generalize q % 8 = q' at *
      exact (semi_eq [a', b', c', u, v, w]).trans (h.trans (semi_eq [N, q', t]))
    obtain ⟨e1, e2, e3, e4⟩ := hE _ (Nat.mod_lt a p8) _ (Nat.mod_lt b p8) _ (Nat.mod_lt c p8) _ (Nat.mod_lt q p8)
      (fun hk => by rw [hb hk]) (fun hk => by rw [hc hk]) hm
    obtain ⟨a', ha'⟩ := even_of_mod8 e1
    obtain ⟨b', hb'⟩ := even_of_mod8 e2
    obtain ⟨c', hc'⟩ := even_of_mod8 e3
    obtain ⟨q', hq'⟩ := even_of_mod8 e4
    have half : ∀ {x y : Nat}, x = 2 * y → x = 0 → y = 0 := by
      intro x y h1 h2
      rw [h2] at h1
      cases y with
      | zero => rfl
      | succ y => exact nomatch h1
    have hq0 : 0 < q' := by
      cases q' with
      | zero => rw [hq'] at hq; exact absurd hq (Nat.lt_irrefl _)
      | succ q' => exact Nat.succ_pos q'
    have hlt : q' < q := by
      rw [hq']; exact Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right hq0) (semi_eq [q'])
    refine even_descent hE f q' (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hf)) hq0 a' b' c'
      (fun hk => half hb' (hb hk)) (fun hk => half hc' (hc hk)) ?_
    rw [ha', hb', hc', hq'] at h
    refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 3) ((semi_eq [a', b', c']).trans (h.trans (semi_eq [N, q'])))

/-- Mod-8 obstruction to rational representability. -/
theorem no_sumSq {N k : Nat} (hk : k ≤ 3) (hE : EvenForced N k) : ¬ SumSq k (ratI (N : Int)) := by
  intro h
  obtain ⟨x, y, z, h, hp⟩ := sumSq_three hk h
  obtain ⟨q, a, b, c, hq, h, hp⟩ := clear_dens h hp
  have na : ∀ {a : Int}, a = 0 → a.natAbs = 0 := fun h => by rw [h]; rfl
  refine even_descent hE (q + 1) q (Nat.lt_succ_self q) hq a.natAbs b.natAbs c.natAbs
    (fun hk => na (hp.2.1 hk)) (fun hk => na (hp.2.2 hk)) ?_
  rw [sq_natAbs a, sq_natAbs b, sq_natAbs c] at h
  exact Int.ofNat.inj h

instance decEvenForced (N k : Nat) : Decidable (EvenForced N k) := by
  unfold EvenForced; exact inferInstance

/-- `a^2 = 2 q^2` forces evenness. -/
theorem evenForced_2_1 : EvenForced 2 1 := by decide +kernel
/-- `a^2 + b^2 = 3 q^2` forces evenness. -/
theorem evenForced_3_2 : EvenForced 3 2 := by decide +kernel
/-- `a^2 + b^2 + c^2 = 7 q^2` forces evenness. -/
theorem evenForced_7_3 : EvenForced 7 3 := by decide +kernel
/-- `a^2 = 13 q^2` forces evenness. -/
theorem evenForced_13_1 : EvenForced 13 1 := by decide +kernel

end ChoiLam
