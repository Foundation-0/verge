import Int64GramPsd.Gershgorin

namespace Gram

variable {n : Nat}

theorem offNN (E : Mat n n) (i j : Fin n) : 0 ≤ off E i j := by
  unfold off
  by_cases h : j = i
  · rw [ite_eq_left h]; exact reflLe _
  · rw [ite_eq_right h]; exact absNN _

theorem obstruction {E : Mat n n} {i j : Fin n} (h : E i i = 0)
    (ne : j ≠ i) (p : E i j ≠ 0) : margin E i < 0 := by
  have t : 0 < off E i j := by
    unfold off; rw [ite_eq_right ne]; exact absPos p
  have r : 0 < offDiagAbsSum E i := sumPos (offNN E i) j t
  unfold margin
  rw [h]
  apply ltSub
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, zeroAdd, zeroAdd, Int.neg_neg]
  exact r

theorem sumLe {f g : Vec n} (h : ∀ i, f i ≤ g i) : sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact reflLe 0
  | succ n ih => exact plusLe (h first) (ih (fun i => h i.succ))

theorem sumBound {f : Vec n} {b : Int} (h : ∀ i, f i ≤ b) :
    sumFin n f ≤ Int.ofNat n * b := by
  induction n with
  | zero => rw [show Int.ofNat 0 = 0 from rfl, zeroMul]; exact reflLe 0
  | succ n ih => rw [stepMul, addComm]; exact plusLe (h first) (ih (fun i => h i.succ))

theorem negLe {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  apply leSub
  rw [Int.sub_eq_add_neg, Int.neg_neg, addComm]
  exact subNN h

theorem cancelLe {a b c : Int} (h : a + c ≤ b + c) : a ≤ b := by
  have t := plusLe h (reflLe (-c))
  rw [addAssoc, addAssoc b, addNeg, Int.add_zero, Int.add_zero] at t
  exact t

theorem offBound (E : Mat n n) (i : Fin n) {τ : Int}
    (h : ∀ j, j ≠ i → intAbs (E i j) ≤ τ) :
    offDiagAbsSum E i ≤ Int.ofNat (n - 1) * τ := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero _ i.isLt)
  | succ m =>
    have e (j : Fin (m + 1)) : off E i j + (if j = i then τ else 0) ≤ τ := by
      unfold off
      by_cases k : j = i
      · rw [ite_eq_left k, ite_eq_left k, zeroAdd]; exact reflLe _
      · rw [ite_eq_right k, ite_eq_right k, Int.add_zero]; exact h j k
    have t := sumBound e
    rw [sumAdd, spike, stepMul] at t
    exact cancelLe t

-- The diagonal hypothesis includes the error from rounding the factor.
theorem shiftMargin (E : Mat n n) (i : Fin n) {δ τ : Int}
    (diag : δ ≤ E i i) (err : ∀ j, j ≠ i → intAbs (E i j) ≤ τ)
    (gap : Int.ofNat (n - 1) * τ < δ) :
    δ - Int.ofNat (n - 1) * τ ≤ margin E i ∧ 0 < margin E i := by
  have h : δ - Int.ofNat (n - 1) * τ ≤ margin E i :=
    plusLe diag (negLe (offBound E i err))
  have t := addPN (subPos gap) (subNN h)
  rw [addComm, subCancel] at t
  exact ⟨h, t⟩

theorem homogeneous (M : Mat n n) (v : Vec n) (c : Int) :
    quadForm M (fun i => c * v i) = c * c * quadForm M v := by
  unfold quadForm
  rw [← sumMul]
  apply sumEq; intro i; rw [← sumMul]
  apply sumEq; intro j; reorder

def residual {k : Nat} (M : Mat n n) (G : Mat n k) : Mat n n :=
  fun i j => M i j - gramMatrix G i j

def shifted (M : Mat n n) (δ : Int) : Mat n n :=
  fun i j => if j = i then M i i - δ else M i j

theorem restoredMargin {k : Nat} (M : Mat n n) (G : Mat n k) (i : Fin n) {δ τ : Int}
    (diag : 0 ≤ residual (shifted M δ) G i i)
    (err : ∀ j, j ≠ i → intAbs (residual (shifted M δ) G i j) ≤ τ)
    (gap : Int.ofNat (n - 1) * τ < δ) :
    δ - Int.ofNat (n - 1) * τ ≤ margin (residual M G) i ∧
      offDiagAbsSum (residual M G) i < residual M G i i := by
  unfold residual shifted at diag err
  rw [ite_eq_left rfl] at diag
  have d : δ ≤ residual M G i i := by
    apply leSub
    unfold residual
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, addAssoc, addComm (-(gramMatrix G i i)), ← addAssoc]
    exact diag
  have e (j : Fin n) (h : j ≠ i) : intAbs (residual M G i j) ≤ τ := by
    have t := err j h
    rw [ite_eq_right h] at t
    exact t
  have p := shiftMargin _ i d e gap
  exact ⟨p.1, ltSub p.2⟩

-- A rational vector is given by numerators v and one positive denominator d.
-- The value is represented by the pair (Q(v), d*d).
theorem clearDenominator (M : Mat n n) (v : Vec n) {d : Int} (hd : 0 < d) :
    0 < d * d ∧ (IsPSD M → 0 ≤ quadForm M v) ∧
      (IsStrictPD M → Nonzero v → 0 < quadForm M v) ∧
      ∀ c : Int, 0 < c →
        quadForm M (fun i => c * v i) * (d * d) = quadForm M v * ((c * d) * (c * d)) := by
  refine ⟨mulPP hd hd, fun h => h v, fun h => h v, ?_⟩
  intro c _
  rw [homogeneous]; reorder

end Gram
