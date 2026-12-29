import Int64GramPsd.Arithmetic

namespace Gram

abbrev Vec (n : Nat) := Fin n → Int
abbrev Mat (n k : Nat) := Fin n → Vec k

def first {n : Nat} : Fin (n + 1) := ⟨0, Nat.zero_lt_succ _⟩

def sumFin : (n : Nat) → Vec n → Int :=
  Nat.rec (motive := fun n => Vec n → Int) (fun _ => 0)
    (fun _ recSum f => f first + recSum (fun i => f i.succ))

variable {n k : Nat}

theorem sumStep (f : Vec (n + 1)) :
    sumFin (n + 1) f = f first + sumFin n (fun i => f i.succ) := rfl

theorem sumEq {f g : Vec n} (h : ∀ i, f i = g i) : sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumStep, sumStep, h first, ih (fun i => h i.succ)]

theorem sumZero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumStep, ih]; rfl

theorem sumAdd (f g : Vec n) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumStep, sumStep f, sumStep g, ih (fun i => f i.succ) (fun i => g i.succ), addSwap]

theorem sumMul (x : Int) (f : Vec n) :
    sumFin n (fun i => x * f i) = x * sumFin n f := by
  induction n with
  | zero => exact (Int.mul_zero x).symm
  | succ n ih => rw [sumStep, sumStep f, ih (fun i => f i.succ), mulAdd]

theorem sumRight (f : Vec n) (x : Int) :
    sumFin n (fun i => f i * x) = sumFin n f * x := by
  rw [sumEq (fun i => mulComm (f i) x), sumMul, mulComm]

theorem sumNN {f : Vec n} (h : ∀ i, 0 ≤ f i) : 0 ≤ sumFin n f := by
  induction n with
  | zero => exact reflLe 0
  | succ n ih => exact addNN (h first) (ih (fun i => h i.succ))

theorem splitFin {P : Fin (n + 1) → Prop} (z : P first) (s : ∀ i : Fin n, P i.succ)
    (i : Fin (n + 1)) : P i := by
  obtain ⟨i, h⟩ := i
  cases i with
  | zero => exact z
  | succ i => exact s ⟨i, Nat.le_of_succ_le_succ h⟩

theorem sumPos {f : Vec n} (h : ∀ i, 0 ≤ f i) (i : Fin n) (p : 0 < f i) :
    0 < sumFin n f := by
  induction n with
  | zero => exact False.elim (Nat.not_succ_le_zero _ i.isLt)
  | succ n ih =>
    revert p
    refine splitFin (P := fun j => 0 < f j → 0 < sumFin (n + 1) f) ?_ ?_ i
    · exact fun t => addPN t (sumNN (fun j : Fin n => h j.succ))
    · exact fun j t => addNP (h first) (ih (fun r => h r.succ) j t)

theorem sumSwap (f : Mat n k) :
    sumFin n (fun i => sumFin k (f i)) =
    sumFin k (fun j => sumFin n (fun i => f i j)) := by
  induction n with
  | zero => exact (sumZero k).symm
  | succ n ih =>
    rw [sumStep, ih (fun i => f i.succ)]
    exact (sumAdd (f first) (fun j => sumFin n (fun i => f i.succ j))).symm

def dot (x y : Vec n) := sumFin n (fun i => x i * y i)
def gramMatrix (G : Mat n k) : Mat n n := fun i j => dot (G i) (G j)
def matAdd (A B : Mat n n) : Mat n n := fun i j => A i j + B i j
def quadForm (A : Mat n n) (v : Vec n) :=
  sumFin n (fun i => sumFin n (fun j => v i * A i j * v j))
def Symmetric (A : Mat n n) := ∀ i j, A i j = A j i
def Nonzero (v : Vec n) := ∃ i, v i ≠ 0
def IsPSD (A : Mat n n) := ∀ v, 0 ≤ quadForm A v
def IsStrictPD (A : Mat n n) := ∀ v, Nonzero v → 0 < quadForm A v

theorem gramSymmetric (G : Mat n k) : Symmetric (gramMatrix G) :=
  fun i j => sumEq (fun c => mulComm (G i c) (G j c))

theorem quadTranspose (A : Mat n n) (v : Vec n) :
    quadForm (fun i j => A j i) v = quadForm A v := by
  unfold quadForm
  rw [sumSwap (fun i j => v i * A j i * v j)]
  apply sumEq; intro i; apply sumEq; intro j; reorder

theorem quadEq {A B : Mat n n} (h : ∀ i j, A i j = B i j) (v : Vec n) :
    quadForm A v = quadForm B v := by
  apply sumEq; intro i; apply sumEq; intro j; rw [h]

theorem quadAdd (A B : Mat n n) (v : Vec n) :
    quadForm (matAdd A B) v = quadForm A v + quadForm B v := by
  unfold quadForm matAdd
  rw [← sumAdd]
  apply sumEq; intro i; rw [← sumAdd]
  apply sumEq; intro j; rw [mulAdd, addMul]

theorem gramSquares (G : Mat n k) (v : Vec n) :
    quadForm (gramMatrix G) v =
      sumFin k (fun c => let s := sumFin n (fun i => v i * G i c); s * s) := by
  unfold quadForm gramMatrix dot
  refine Eq.trans ?_ (sumEq (fun c => sumRight (fun i => v i * G i c) (sumFin n (fun j => v j * G j c))))
  rw [sumSwap (fun c i => v i * G i c * sumFin n (fun j => v j * G j c))]
  apply sumEq; intro i
  refine Eq.trans ?_ (sumEq (fun c => sumMul (v i * G i c) (fun j => v j * G j c)))
  rw [sumSwap (fun c j => v i * G i c * (v j * G j c))]
  apply sumEq; intro j; rw [← sumMul, ← sumRight]
  apply sumEq; intro c; reorder

theorem gramPSD (G : Mat n k) : IsPSD (gramMatrix G) := by
  intro v
  rw [gramSquares]
  exact sumNN (fun _ => sqNN _)

end Gram
