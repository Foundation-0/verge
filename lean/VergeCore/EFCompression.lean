/-
  VergeCore.EFCompression — M3 Extended-Frege Proof-DAG Compression Bounds

  Proves exact net-compression characterization (Delta_K >= 1 iff kDef + kFact < kBase),
  quadratic family crossover for all N >= 4, cubic superlinear >= 10x dominance for all
  N >= 5, matched-null non-factoring penalty, and multi-theorem amortization monotonicity.
-/

namespace VergeCore

private theorem ef_nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem ef_nat_mul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change a * b * c + a * b = a * (b * c + b)
    rw [Nat.mul_add, ef_nat_mul_assoc a b c]

private theorem ef_nat_exists_eq_add_of_le {a b : Nat} (h : a ≤ b) : ∃ d, b = a + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, congrArg Nat.succ hd⟩

private theorem ef_nat_succ_sub_succ : ∀ a b : Nat, Nat.succ a - Nat.succ b = a - b
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.pred (ef_nat_succ_sub_succ a b)

private theorem ef_nat_sub_self : ∀ a : Nat, a - a = 0
  | 0 => rfl
  | a + 1 => (ef_nat_succ_sub_succ a a).trans (ef_nat_sub_self a)

private theorem ef_nat_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction h with
  | refl => exact ef_nat_sub_self a
  | step _ ih =>
    change Nat.pred (a - _) = 0
    rw [ih]
    rfl

private theorem ef_nat_add_sub_cancel_left : ∀ a b : Nat, (a + b) - a = b
  | 0, b => Nat.zero_add b
  | a + 1, b => by
    have h1 : (a + 1) + b = Nat.succ (a + b) := by
      rw [Nat.add_comm (a + 1) b, Nat.add_comm a b]
      rfl
    rw [h1, ef_nat_succ_sub_succ]
    exact ef_nat_add_sub_cancel_left a b

/-- Cost profile of a base Frege proof vs an Extended-Frege definition-factored proof. -/
structure EFCompressionSpec where
  kBase : Nat
  kDef : Nat
  kFact : Nat
  deriving DecidableEq, Repr

/-- Net definition compression `Delta_K = kBase - (kDef + kFact)` (truncated `Nat`). -/
def efDeltaK (s : EFCompressionSpec) : Nat :=
  s.kBase - (s.kDef + s.kFact)

/-- Positive compression (`1 <= Delta_K`) holds iff `kDef + kFact < kBase`. -/
theorem ef_delta_k_pos_iff (s : EFCompressionSpec) :
    1 ≤ efDeltaK s ↔ s.kDef + s.kFact < s.kBase := by
  unfold efDeltaK
  constructor
  · intro h
    cases Nat.lt_or_ge (s.kDef + s.kFact) s.kBase with
    | inl hlt => exact hlt
    | inr hge =>
      have hz : s.kBase - (s.kDef + s.kFact) = 0 := ef_nat_sub_eq_zero_of_le hge
      rw [hz] at h
      exact False.elim (Nat.not_succ_le_zero 0 h)
  · intro hlt
    obtain ⟨d, hd⟩ := ef_nat_exists_eq_add_of_le hlt
    have hsub : s.kBase - (s.kDef + s.kFact) = 1 + d := by
      rw [hd, Nat.succ_eq_add_one, Nat.add_assoc (s.kDef + s.kFact) 1 d]
      exact ef_nat_add_sub_cancel_left (s.kDef + s.kFact) (1 + d)
    rw [hsub]
    exact Nat.le_add_right 1 d

/-- Quadratic family crossover: `Delta_K >= 1` for all `N >= 4`. -/
theorem ef_quadratic_family_crossover (N : Nat) (hN : 4 ≤ N) :
    1 ≤ efDeltaK ⟨6 * N * N, 3 * N + 8, 24⟩ := by
  apply (ef_delta_k_pos_iff ⟨6 * N * N, 3 * N + 8, 24⟩).mpr
  obtain ⟨k, rfl⟩ := ef_nat_exists_eq_add_of_le hN
  have hl : (3 * (4 + k) + 8) + 24 = 44 + 3 * k := by
    rw [Nat.mul_add, Nat.add_assoc (3 * 4) (3 * k) 8, Nat.add_comm (3 * k) 8,
        ← Nat.add_assoc (3 * 4) 8 (3 * k), Nat.add_assoc (3 * 4 + 8) (3 * k) 24,
        Nat.add_comm (3 * k) 24, ← Nat.add_assoc (3 * 4 + 8) 24 (3 * k)]
  have hr : 6 * (4 + k) * (4 + k) = 96 + (48 * k + 6 * (k * k)) := by
    rw [Nat.mul_add 6 4 k, ef_nat_add_mul (6 * 4) (6 * k) (4 + k),
        Nat.mul_add (6 * 4) 4 k, Nat.mul_add (6 * k) 4 k]
    have h6k4 : 6 * k * 4 = 24 * k := by
      rw [Nat.mul_comm (6 * k) 4, ← ef_nat_mul_assoc 4 6 k]
    have h6kk : 6 * k * k = 6 * (k * k) := ef_nat_mul_assoc 6 k k
    have h24k : 6 * 4 * k = 24 * k := rfl
    rw [h6k4, h6kk, h24k]
    rw [Nat.add_assoc (6 * 4 * 4) (24 * k) (24 * k + 6 * (k * k)),
        ← Nat.add_assoc (24 * k) (24 * k) (6 * (k * k)),
        ← ef_nat_add_mul 24 24 k]
  rw [hl, hr]
  have h1 : 44 + 3 * k < 96 + 3 * k := Nat.add_lt_add_right (by decide : 44 < 96) (3 * k)
  have h2 : 3 * k ≤ 48 * k := Nat.mul_le_mul_right k (by decide : 3 ≤ 48)
  have h3 : 96 + 3 * k ≤ 96 + (48 * k + 6 * (k * k)) :=
    Nat.add_le_add_left (Nat.le_trans h2 (Nat.le_add_right (48 * k) (6 * (k * k)))) 96
  exact Nat.lt_of_lt_of_le h1 h3

/-- Cubic superlinear dominance: strictly exceeds `10x` compression for all `N >= 5`. -/
theorem ef_cubic_superlinear_dominance (N : Nat) (hN : 5 ≤ N) :
    10 * (3 * N + 24) < 5 * (N * (N * N)) := by
  have h1 : 10 * (3 * N + 24) = 30 * N + 240 := by
    rw [Nat.mul_add, ← ef_nat_mul_assoc 10 3 N]
  rw [h1]
  have hN2 : 25 ≤ N * N := Nat.mul_le_mul hN hN
  have h5N3 : 125 * N ≤ 5 * (N * (N * N)) := by
    have h125 : 125 * N = 5 * (N * 25) := by
      rw [Nat.mul_comm N 25, ← ef_nat_mul_assoc 5 25 N]
    rw [h125]
    exact Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left N hN2)
  have h240 : 240 < 95 * N := by
    have h475 : 475 ≤ 95 * N := Nat.mul_le_mul_left 95 hN
    exact Nat.lt_of_lt_of_le (by decide : 240 < 475) h475
  have hsplit : 30 * N + 95 * N = 125 * N := (ef_nat_add_mul 30 95 N).symm
  have hlt : 30 * N + 240 < 30 * N + 95 * N := Nat.add_lt_add_left h240 (30 * N)
  rw [hsplit] at hlt
  exact Nat.lt_of_lt_of_le hlt h5N3

/-- Matched null: a non-factoring definition bank strictly increases total cost and forces `Delta_K = 0`. -/
theorem ef_null_definition_penalty (kBase kDef : Nat) (hDef : 1 ≤ kDef) :
    kBase < kDef + kBase ∧ efDeltaK ⟨kBase, kDef, kBase⟩ = 0 := by
  constructor
  · have hlt : 0 + kBase < kDef + kBase := Nat.add_lt_add_right hDef kBase
    rw [Nat.zero_add] at hlt
    exact hlt
  · unfold efDeltaK
    exact ef_nat_sub_eq_zero_of_le (Nat.le_add_left kBase kDef)

/-- Multi-theorem amortization monotonicity past break-even. -/
theorem ef_amortization_monotone (s : EFCompressionSpec) (kBaseNew kFactNew : Nat)
    (hBreak : s.kDef + s.kFact ≤ s.kBase)
    (hSave : kFactNew < kBaseNew) :
    efDeltaK s < efDeltaK ⟨s.kBase + kBaseNew, s.kDef, s.kFact + kFactNew⟩ := by
  unfold efDeltaK
  obtain ⟨d1, hd1⟩ := ef_nat_exists_eq_add_of_le hBreak
  obtain ⟨d2, hd2⟩ := ef_nat_exists_eq_add_of_le hSave
  have hl : s.kBase - (s.kDef + s.kFact) = d1 := by
    rw [hd1]
    exact ef_nat_add_sub_cancel_left (s.kDef + s.kFact) d1
  have hr : (s.kBase + kBaseNew) - (s.kDef + (s.kFact + kFactNew)) = d1 + (1 + d2) := by
    rw [hd1, hd2, Nat.succ_eq_add_one]
    have hre :
        (s.kDef + s.kFact + d1) + (kFactNew + 1 + d2)
        = (s.kDef + (s.kFact + kFactNew)) + (d1 + (1 + d2)) := by
      rw [Nat.add_assoc (s.kDef + s.kFact) d1 (kFactNew + 1 + d2)]
      rw [Nat.add_assoc kFactNew 1 d2]
      rw [← Nat.add_assoc d1 kFactNew (1 + d2), Nat.add_comm d1 kFactNew,
          Nat.add_assoc kFactNew d1 (1 + d2)]
      rw [← Nat.add_assoc (s.kDef + s.kFact) kFactNew (d1 + (1 + d2))]
      rw [Nat.add_assoc s.kDef s.kFact kFactNew]
    rw [hre]
    exact ef_nat_add_sub_cancel_left (s.kDef + (s.kFact + kFactNew)) (d1 + (1 + d2))
  rw [hl, hr]
  have hpos : 0 < 1 + d2 := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 d2)
  have hlt := Nat.add_lt_add_left hpos d1
  rw [Nat.add_zero] at hlt
  exact hlt

end VergeCore
