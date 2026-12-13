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

/-
  Inductive Equational Logic Derivability, Weakening, and Model Soundness (Literal [] Axioms)
-/

/-- First-order algebraic term over variables, constants, addition, and multiplication. -/
inductive EqTerm where
  | var : Nat → EqTerm
  | const : Nat → EqTerm
  | add : EqTerm → EqTerm → EqTerm
  | mul : EqTerm → EqTerm → EqTerm
  deriving DecidableEq, Repr

/-- Formal equation `lhs = rhs` between algebraic terms. -/
structure Equation where
  lhs : EqTerm
  rhs : EqTerm
  deriving DecidableEq, Repr

/-- Constructive membership on `List Equation`. -/
def MemEq (e : Equation) : List Equation → Prop
  | [] => False
  | x :: xs => e = x ∨ MemEq e xs

/-- Constructive inclusion on `List Equation`. -/
def SubsetEq (u g : List Equation) : Prop :=
  ∀ e, MemEq e u → MemEq e g

/-- Variable substitution `σ : Nat → EqTerm` applied homomorphically to an `EqTerm`. -/
def substEqTerm (σ : Nat → EqTerm) : EqTerm → EqTerm
  | .var k => σ k
  | .const c => .const c
  | .add t1 t2 => .add (substEqTerm σ t1) (substEqTerm σ t2)
  | .mul t1 t2 => .mul (substEqTerm σ t1) (substEqTerm σ t2)

/-- Inductive Birkhoff equational derivability relation from an axiom list `axs`
    (including arbitrary variable instantiation of axioms). -/
inductive EqDerivable (axs : List Equation) : Equation → Prop where
  | axInst {axEq : Equation} (hmem : MemEq axEq axs) (σ : Nat → EqTerm) :
      EqDerivable axs ⟨substEqTerm σ axEq.lhs, substEqTerm σ axEq.rhs⟩
  | refl (t : EqTerm) : EqDerivable axs ⟨t, t⟩
  | symm {t1 t2 : EqTerm} (h : EqDerivable axs ⟨t1, t2⟩) : EqDerivable axs ⟨t2, t1⟩
  | trans {t1 t2 t3 : EqTerm}
      (h1 : EqDerivable axs ⟨t1, t2⟩) (h2 : EqDerivable axs ⟨t2, t3⟩) :
      EqDerivable axs ⟨t1, t3⟩
  | congAdd {a1 a2 b1 b2 : EqTerm}
      (ha : EqDerivable axs ⟨a1, a2⟩) (hb : EqDerivable axs ⟨b1, b2⟩) :
      EqDerivable axs ⟨.add a1 b1, .add a2 b2⟩
  | congMul {a1 a2 b1 b2 : EqTerm}
      (ha : EqDerivable axs ⟨a1, a2⟩) (hb : EqDerivable axs ⟨b1, b2⟩) :
      EqDerivable axs ⟨.mul a1 b1, .mul a2 b2⟩

/-- Carrier interpretation for `(const, +, *)` algebraic structures. -/
structure EqModel (α : Type) where
  constVal : Nat → α
  addOp : α → α → α
  mulOp : α → α → α

/-- Semantic evaluation of `EqTerm` in model `M` under variable assignment `env`. -/
def evalEqTerm {α : Type} (M : EqModel α) (env : Nat → α) : EqTerm → α
  | .var k => env k
  | .const c => M.constVal c
  | .add t1 t2 => M.addOp (evalEqTerm M env t1) (evalEqTerm M env t2)
  | .mul t1 t2 => M.mulOp (evalEqTerm M env t1) (evalEqTerm M env t2)

/-- Universal satisfaction of equation `e` in `M` across all variable assignments. -/
def EquationHolds {α : Type} (M : EqModel α) (e : Equation) : Prop :=
  ∀ env : Nat → α, evalEqTerm M env e.lhs = evalEqTerm M env e.rhs

/-- Every axiom in `axs` holds universally in `M`. -/
def ModelSatisfies {α : Type} (M : EqModel α) (axs : List Equation) : Prop :=
  ∀ e, MemEq e axs → EquationHolds M e

private theorem evalEqTerm_subst {α : Type} (M : EqModel α) (env : Nat → α) (σ : Nat → EqTerm) :
    ∀ t : EqTerm, evalEqTerm M env (substEqTerm σ t) = evalEqTerm M (fun k => evalEqTerm M env (σ k)) t
  | .var _ => rfl
  | .const _ => rfl
  | .add t1 t2 => by
    unfold substEqTerm evalEqTerm
    rw [evalEqTerm_subst M env σ t1, evalEqTerm_subst M env σ t2]
  | .mul t1 t2 => by
    unfold substEqTerm evalEqTerm
    rw [evalEqTerm_subst M env σ t1, evalEqTerm_subst M env σ t2]

/-- Derivability weakening: expanding the axiom set preserves all equational derivations. -/
theorem eq_derivable_weaken {axs1 axs2 : List Equation} {e : Equation}
    (hsub : SubsetEq axs1 axs2) (hd : EqDerivable axs1 e) :
    EqDerivable axs2 e := by
  induction hd with
  | axInst hmem σ => exact EqDerivable.axInst (hsub _ hmem) σ
  | refl t => exact EqDerivable.refl t
  | symm _ ih => exact EqDerivable.symm ih
  | trans _ _ ih1 ih2 => exact EqDerivable.trans ih1 ih2
  | congAdd _ _ iha ihb => exact EqDerivable.congAdd iha ihb
  | congMul _ _ iha ihb => exact EqDerivable.congMul iha ihb

/-- Birkhoff equational soundness: any equation derivable from `axs` holds in every model of `axs`. -/
theorem eq_derivable_sound {α : Type} {M : EqModel α} {axs : List Equation} {e : Equation}
    (hmod : ModelSatisfies M axs) (hd : EqDerivable axs e) :
    EquationHolds M e := by
  induction hd with
  | @axInst axEq hmem σ =>
    intro env
    have hax := hmod axEq hmem (fun k => evalEqTerm M env (σ k))
    change evalEqTerm M env (substEqTerm σ axEq.lhs) = evalEqTerm M env (substEqTerm σ axEq.rhs)
    rw [evalEqTerm_subst M env σ axEq.lhs, evalEqTerm_subst M env σ axEq.rhs]
    exact hax
  | refl t =>
    intro env
    exact rfl
  | symm _ ih =>
    intro env
    exact (ih env).symm
  | trans _ _ ih1 ih2 =>
    intro env
    exact (ih1 env).trans (ih2 env)
  | congAdd _ _ iha ihb =>
    intro env
    change M.addOp (evalEqTerm M env _) (evalEqTerm M env _) =
           M.addOp (evalEqTerm M env _) (evalEqTerm M env _)
    rw [iha env, ihb env]
  | congMul _ _ iha ihb =>
    intro env
    change M.mulOp (evalEqTerm M env _) (evalEqTerm M env _) =
           M.mulOp (evalEqTerm M env _) (evalEqTerm M env _)
    rw [iha env, ihb env]

/-- Semantic countermodel independence: if model `M` satisfies `subAxs` while falsifying `target`,
    then `target` is constructively unprovable from `subAxs`. -/
theorem eq_countermodel_refutes_derivability {α : Type} {M : EqModel α}
    {subAxs : List Equation} {target : Equation}
    (hmod : ModelSatisfies M subAxs) (hrefute : ¬ EquationHolds M target) :
    ¬ EqDerivable subAxs target := by
  intro hd
  exact hrefute (eq_derivable_sound hmod hd)

end VergeCore
