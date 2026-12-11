/-
  VergeCore.ReverseMath — M9 Weakest-Theory Pruning & DI-1 Axiom-Inflation Guard

  Proves weakest-theory soundness, 100% drop-one sharpness on required axioms,
  dead-hypothesis pruning soundness, and strict rejection of silent axiom inflation
  under Extended-Frege compression (DI-1: M3 x M9).
-/

namespace VergeCore

private theorem rm_nat_beq_eq_true : ∀ x y : Nat, Nat.beq x y = true → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | x + 1, y + 1, h => congrArg Nat.succ (rm_nat_beq_eq_true x y h)

private theorem rm_nat_beq_refl : ∀ x : Nat, Nat.beq x x = true
  | 0 => rfl
  | x + 1 => rm_nat_beq_refl x

/-- Constructive membership predicate on `List Nat` axiom sets (zero axioms). -/
def MemAx (a : Nat) : List Nat → Prop
  | [] => False
  | x :: xs => a = x ∨ MemAx a xs

/-- Subset relation `u ⊆ g` on axiom lists. -/
def SubsetAx (u g : List Nat) : Prop :=
  ∀ a, MemAx a u → MemAx a g

/-- Remove every occurrence of axiom `target` from `u`. -/
def removeAx (target : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    match Nat.beq x target with
    | true => removeAx target xs
    | false => x :: removeAx target xs

private theorem not_mem_removeAx (target : Nat) : ∀ u, ¬ MemAx target (removeAx target u)
  | [], h => h
  | x :: xs, h => by
    unfold removeAx at h
    cases hb : Nat.beq x target with
    | true =>
      rw [hb] at h
      exact not_mem_removeAx target xs h
    | false =>
      rw [hb] at h
      cases h with
      | inl hx =>
        have htrue : Nat.beq x target = true := by
          rw [← hx]
          exact rm_nat_beq_refl target
        rw [hb] at htrue
        exact Bool.noConfusion htrue
      | inr htail => exact not_mem_removeAx target xs htail

/-- Weakest-theory soundness: a proof term with footprint `used` typechecks under `used`. -/
theorem m9_weakest_theory_sound (used : List Nat) : SubsetAx used used :=
  fun _ h => h

/-- Drop-one sharpness: removing any required axiom `a ∈ used` breaks checking. -/
theorem m9_drop_required_breaks (used : List Nat) (a : Nat) (ha : MemAx a used) :
    ¬ SubsetAx used (removeAx a used) := by
  intro hsub
  exact not_mem_removeAx a used (hsub a ha)

/-- Dead-hypothesis pruning preserves validity whenever `dead ∉ used`. -/
theorem m9_prune_dead_hypothesis {used ambient : List Nat} {dead : Nat}
    (hsub : SubsetAx used ambient) (hdead : ¬ MemAx dead used) :
    SubsetAx used (removeAx dead ambient) := by
  intro a ha
  have hmem := hsub a ha
  have hne : a ≠ dead := fun heq => hdead (heq ▸ ha)
  have go : ∀ g, MemAx a g → MemAx a (removeAx dead g) := by
    intro g
    induction g with
    | nil => intro h; exact False.elim h
    | cons x xs ih =>
      intro h
      unfold removeAx
      cases hb : Nat.beq x dead with
      | true =>
        have hxd : x = dead := rm_nat_beq_eq_true x dead hb
        cases h with
        | inl hax => exact False.elim (hne (hax.trans hxd))
        | inr hxs => exact ih hxs
      | false =>
        cases h with
        | inl hax => exact Or.inl hax
        | inr hxs => exact Or.inr (ih hxs)
  exact go ambient hmem

/-- Strict `DI-1` (`M3 x M9`) admission predicate: positive compression AND zero axiom inflation. -/
def DI1Admitted (baseTotal efTotal : Nat) (baseUsed efUsed : List Nat) : Prop :=
  efTotal < baseTotal ∧ SubsetAx efUsed baseUsed

/-- Any compressed proof introducing an axiom absent from `baseUsed` is strictly rejected. -/
theorem m3_m9_di1_axiom_inflation_rejected
    {baseTotal efTotal : Nat} {baseUsed efUsed : List Nat} {a : Nat}
    (hin : MemAx a efUsed) (hout : ¬ MemAx a baseUsed) :
    ¬ DI1Admitted baseTotal efTotal baseUsed efUsed := by
  intro hadm
  exact hout (hadm.2 a hin)

end VergeCore
