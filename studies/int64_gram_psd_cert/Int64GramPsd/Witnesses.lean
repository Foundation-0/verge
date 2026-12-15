import Int64GramPsd.Sylvester

namespace Gram

variable {n k : Nat}

def allFin : (n : Nat) → (Fin n → Bool) → Bool :=
  Nat.rec (motive := fun n => (Fin n → Bool) → Bool) (fun _ => true)
    (fun _ recAll p => p first && recAll (fun i => p i.succ))

theorem bothTrue {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h
  exact ⟨rfl, rfl⟩

theorem allFinSound {p : Fin n → Bool} (h : allFin n p = true) (i : Fin n) :
    p i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_succ_le_zero _ i.isLt)
  | succ n ih =>
    change (p first && allFin n (fun j => p j.succ)) = true at h
    obtain ⟨z, s⟩ := bothTrue h
    exact splitFin (P := fun j => p j = true) z (ih s) i

-- The mathematical check permits rectangular factors. Range safety is
-- independent of the sign proof and follows from overflowSafety.
def checkGramPsdCert (M : Mat n n) (G : Mat n k) : Bool :=
  let E := residual M G
  allFin n (fun i => decide (offDiagAbsSum E i < E i i) &&
    allFin n (fun j => decide (E i j = E j i)))

theorem checkSound {M : Mat n n} {G : Mat n k}
    (h : checkGramPsdCert M G = true) : IsStrictPD M := by
  apply liftPD (E := residual M G) (G := G)
  · intro i j; unfold residual; rw [addComm, subCancel]
  · intro i j
    exact of_decide_eq_true (allFinSound (bothTrue (allFinSound h i)).2 j)
  · intro i
    exact of_decide_eq_true (bothTrue (allFinSound h i)).1

def factor2 : Mat 2 2 := sym2 1000 0 1000
def near (r : Int) := sym2 1000010 r 1000010

theorem nearPositive : IsStrictPD (near 9) :=
  checkSound (G := factor2) (by decide)

theorem boundary : checkGramPsdCert (near 10) factor2 = false := by decide

def tri2 := sym2 3000000 (-1000000) 3000000
def triFactor2 : Mat 2 2 := two (two 1581 0) (two (-632) 1449)

theorem shifted2 : IsStrictPD tri2 := checkSound (G := triFactor2) (by decide)

def tri3 := sym3 3000000 (-1000000) 0 3000000 (-1000000) 3000000
def factor3 : Mat 3 3 :=
  three (three 1581 0 0) (three (-632) 1449 0) (three 0 (-690) 1423)

theorem shifted3 : IsStrictPD tri3 := checkSound (G := factor3) (by decide)

def four {α : Type} (a b c d : α) (i : Fin 4) : α :=
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

def tri4 : Mat 4 4 :=
  four (four 3000000 (-1000000) 0 0)
       (four (-1000000) 3000000 (-1000000) 0)
       (four 0 (-1000000) 3000000 (-1000000))
       (four 0 0 (-1000000) 3000000)

def factor4 : Mat 4 4 :=
  four (four 1581 0 0 0)
       (four (-632) 1449 0 0)
       (four 0 (-690) 1423 0)
       (four 0 0 (-703) 1416)

theorem shifted4 : IsStrictPD tri4 := checkSound (G := factor4) (by decide)

def column : Mat 4 1 := fun i _ => four 1000 2000 3000 4000 i
def nullVec : Vec 4 := four 2 (-1) 0 0
def singular := gramMatrix column
def indefinite : Mat 4 4 := fun i j => singular i j - (if i = j then 1 else 0)

theorem nullNonzero : Nonzero nullVec := ⟨first, by decide⟩

theorem singularPSD : IsPSD singular ∧ quadForm singular nullVec = 0 ∧
    checkGramPsdCert singular column = false :=
  ⟨gramPSD column, by decide, by decide⟩

theorem negativeRayleigh : quadForm indefinite nullVec < 0 ∧
    checkGramPsdCert indefinite column = false := by decide

theorem unshiftedFailure :
    margin (residual (sym2 1000000 1 1000000) factor2) i0 < 0 ∧
    checkGramPsdCert (sym2 1000000 1 1000000) factor2 = false :=
  ⟨obstruction (j := i1) (by decide) (by decide) (by decide), by decide⟩

def asymmetric : Mat 4 4 := fun i j =>
  if i.val = 0 ∧ j.val = 1 then -999993 else tri4 i j

theorem asymmetricRejected : checkGramPsdCert asymmetric factor4 = false := by decide

end Gram
