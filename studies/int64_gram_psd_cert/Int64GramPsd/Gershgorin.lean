import Int64GramPsd.Quadratic

namespace Gram

def intAbs (x : Int) := Int.ofNat x.natAbs

theorem absNN (x : Int) : 0 ≤ intAbs x := Int.natCast_nonneg _

theorem absNeg (x : Int) : intAbs (-x) = intAbs x :=
  congrArg Int.ofNat (Int.natAbs_neg x)

theorem absPos {x : Int} (h : x ≠ 0) : 0 < intAbs x := by
  cases x with
  | negSucc n => exact posNat n
  | ofNat n =>
    cases n with
    | zero => exact False.elim (h rfl)
    | succ n => exact posNat n

theorem pairSquare (a u v : Int) :
    0 ≤ intAbs a * (u * u + v * v) + 2 * a * u * v := by
  cases a with
  | ofNat n =>
    have t : intAbs (Int.ofNat n) * (u * u + v * v) + 2 * Int.ofNat n * u * v =
        Int.ofNat n * ((u + v) * (u + v)) := by
      change Int.ofNat n * (u * u + v * v) + _ = _
      rw [twice, addMul, addMul, addMul u v, mulAdd u u v, mulAdd v u v, mulAdd, mulAdd, mulAdd, mulAdd]
      reorder
    rw [t]; exact mulNN (Int.natCast_nonneg _) (sqNN _)
  | negSucc n =>
    let b := Int.ofNat (n + 1)
    change 0 ≤ b * (u * u + v * v) + 2 * (-b) * u * v
    have t : b * (u * u + v * v) + 2 * (-b) * u * v = b * ((u + -v) * (u + -v)) := by
      rw [twice, addMul, addMul, addMul u (-v), mulAdd u u, mulAdd (-v) u, mulAdd, mulAdd, mulAdd, mulAdd,
        negMul v (-v), mulNeg v v, Int.neg_neg, mulNeg u, negMul v, mulNeg b, mulNeg b, negMul b, negMul]
      reorder
    rw [t]; exact mulNN (Int.natCast_nonneg _) (sqNN _)

theorem pairUpper (a u v : Int) : 2 * a * u * v ≤ intAbs a * (u * u + v * v) := by
  have h := pairSquare (-a) u v
  rw [absNeg, mulNeg, negMul, negMul] at h
  exact leSub h

variable {n k : Nat}

def off (E : Mat n n) (i j : Fin n) := if j = i then 0 else intAbs (E i j)
def offDiagAbsSum (E : Mat n n) (i : Fin n) := sumFin n (off E i)
def margin (E : Mat n n) (i : Fin n) := E i i - offDiagAbsSum E i

theorem spike (i : Fin n) (a : Int) :
    sumFin n (fun j => if j = i then a else 0) = a := by
  induction n with
  | zero => exact False.elim (Nat.not_succ_le_zero _ i.isLt)
  | succ n ih =>
    refine splitFin (P := fun l => sumFin (n + 1) (fun j => if j = l then a else 0) = a) ?_ ?_ i
    · rw [sumStep, ite_eq_left rfl]
      have e (j : Fin n) : (if j.succ = first then a else 0) = 0 :=
        ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h))
      rw [sumEq e, sumZero, Int.add_zero]
    · intro l
      rw [sumStep, ite_eq_right (show first ≠ l.succ from fun h => Nat.noConfusion (congrArg Fin.val h)), zeroAdd]
      refine Eq.trans ?_ (ih l)
      apply sumEq; intro j
      by_cases h : j = l
      · rw [ite_eq_left h, ite_eq_left (congrArg Fin.succ h)]
      · rw [ite_eq_right h, ite_eq_right (fun e => h (Fin.ext (Nat.succ.inj (congrArg Fin.val e))))]

-- Put the unused diagonal margin on the diagonal of the sum.
def charge (E : Mat n n) (v : Vec n) (i j : Fin n) :=
  if j = i then margin E i * (v i * v i) else intAbs (E i j) * (v i * v i) + v i * E i j * v j

theorem chargeRow (E : Mat n n) (v : Vec n) (i : Fin n) :
    sumFin n (charge E v i) = sumFin n (fun j => v i * E i j * v j) := by
  let s := v i * v i
  let t := offDiagAbsSum E i * s
  have e (j : Fin n) : charge E v i j =
      off E i j * s + v i * E i j * v j + (if j = i then -t else 0) := by
    unfold charge off
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, zeroMul, zeroAdd]
      unfold margin t s
      rw [Int.sub_eq_add_neg, addMul, negMul]
      exact congrArg (· + _) (show E i i * (v i * v i) = v i * E i i * v i by reorder)
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, Int.add_zero]
  rw [sumEq e, sumAdd, sumAdd, sumRight, spike, addComm (sumFin n (off E i) * s), addAssoc]
  unfold t offDiagAbsSum
  rw [addNeg, Int.add_zero]

theorem pairNN {E : Mat n n} (sym : Symmetric E) (dom : ∀ i, offDiagAbsSum E i ≤ E i i)
    (v : Vec n) (i j : Fin n) : 0 ≤ charge E v i j + charge E v j i := by
  unfold charge
  by_cases h : j = i
  · subst j; rw [ite_eq_left rfl]
    have p := mulNN (subNN (dom i)) (sqNN (v i))
    exact addNN p p
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), sym j i]
    have e := pairSquare (E i j) (v i) (v j)
    rw [mulAdd, twice, addMul, addMul] at e
    refine Eq.mpr (congrArg (fun z : Int => 0 ≤ z) ?_) e
    reorder

theorem pairedSum (E : Mat n n) (v : Vec n) :
    sumFin n (fun i => sumFin n (fun j => charge E v i j + charge E v j i)) =
      quadForm E v + quadForm E v := by
  rw [sumEq (fun i => sumAdd (charge E v i) (fun j => charge E v j i)), sumAdd,
    ← sumSwap (charge E v), sumEq (chargeRow E v)]
  rfl

theorem gershgorinPSD {E : Mat n n} (sym : Symmetric E)
    (dom : ∀ i, offDiagAbsSum E i ≤ E i i) : IsPSD E := by
  intro v
  apply doubleNN; rw [← pairedSum]
  exact sumNN (fun i => sumNN (pairNN sym dom v i))

theorem gershgorinPD {E : Mat n n} (sym : Symmetric E)
    (dom : ∀ i, offDiagAbsSum E i < E i i) : IsStrictPD E := by
  intro v hv
  obtain ⟨i, hi⟩ := hv
  have p := pairNN sym (fun j => leSub (nonnegOfPos (subPos (dom j)))) v
  apply posFactor (a := 2) _ (Int.natCast_nonneg 2)
  rw [twice, ← pairedSum]
  apply sumPos (fun j => sumNN (p j)) i
  apply sumPos (p i) i
  unfold charge
  rw [ite_eq_left rfl]
  exact addPN (mulPP (subPos (dom i)) (sqPos hi)) (mulNN (nonnegOfPos (subPos (dom i))) (sqNN _))

theorem liftPSD {M E : Mat n n} {G : Mat n k}
    (h : ∀ i j, M i j = gramMatrix G i j + E i j)
    (s : Symmetric E) (d : ∀ i, offDiagAbsSum E i ≤ E i i) : IsPSD M := by
  intro v
  rw [quadEq (B := matAdd (gramMatrix G) E) h, quadAdd]
  exact addNN (gramPSD G v) (gershgorinPSD s d v)

theorem liftPD {M E : Mat n n} {G : Mat n k}
    (h : ∀ i j, M i j = gramMatrix G i j + E i j)
    (s : Symmetric E) (d : ∀ i, offDiagAbsSum E i < E i i) : IsStrictPD M := by
  intro v hv
  rw [quadEq (B := matAdd (gramMatrix G) E) h, quadAdd]
  exact addNP (gramPSD G v) (gershgorinPD s d v hv)

end Gram
