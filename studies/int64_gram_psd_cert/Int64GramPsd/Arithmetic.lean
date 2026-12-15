import Init

namespace Gram

-- Keep both sides of a natural difference until common successors cancel.
private def diff := Int.subNatNat

private theorem dropBoth (a b : Nat) : diff (a + 1) (b + 1) = diff a b := by
  unfold diff Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

private theorem rightZero (a : Nat) : diff a 0 = Int.ofNat a := by
  unfold diff Int.subNatNat
  rw [Nat.zero_sub]
  rfl

private theorem addDiff (a b c d : Nat) :
    diff a b + diff c d = diff (a + c) (b + d) := by
  induction a generalizing b with
  | succ a ih =>
    cases b with
    | succ b => rw [dropBoth, Nat.succ_add, Nat.succ_add, dropBoth, ih]
    | zero =>
      clear ih
      induction c generalizing d with
      | zero =>
        cases d with
        | zero => rw [rightZero, rightZero]; rfl
        | succ d => rw [rightZero, Nat.zero_add]; rfl
      | succ c ih =>
        cases d with
        | zero => rw [rightZero, rightZero, rightZero]; rfl
        | succ d => rw [dropBoth, Nat.add_succ (a + 1), Nat.add_succ 0, dropBoth, ih]
  | zero =>
    induction c generalizing d with
    | succ c ih =>
      cases d with
      | succ d => rw [dropBoth, Nat.add_succ, Nat.add_succ b, dropBoth, ih]
      | zero =>
        rw [Nat.zero_add, rightZero]
        cases b with
        | zero => rw [rightZero, rightZero]; exact congrArg Int.ofNat (Nat.zero_add _)
        | succ b => rfl
    | zero =>
      cases b with
      | zero =>
        cases d with
        | zero => rfl
        | succ d => rw [Nat.zero_add 0, Nat.zero_add]; rfl
      | succ b =>
        cases d with
        | zero => rfl
        | succ d => rw [Nat.succ_add]; rfl

private theorem reprDiff (x : Int) : ∃ a b, x = diff a b := by
  cases x with
  | ofNat n => exact ⟨n, 0, (rightZero n).symm⟩
  | negSucc n => exact ⟨0, n + 1, rfl⟩

theorem addComm (x y : Int) : x + y = y + x := by
  obtain ⟨a, b, rfl⟩ := reprDiff x
  obtain ⟨c, d, rfl⟩ := reprDiff y
  rw [addDiff, addDiff, Nat.add_comm a, Nat.add_comm b]

theorem addAssoc (x y z : Int) : x + y + z = x + (y + z) := by
  obtain ⟨a, b, rfl⟩ := reprDiff x
  obtain ⟨c, d, rfl⟩ := reprDiff y
  obtain ⟨e, f, rfl⟩ := reprDiff z
  rw [addDiff, addDiff, addDiff, addDiff, Nat.add_assoc, Nat.add_assoc b]

theorem zeroAdd (x : Int) : 0 + x = x := by rw [addComm, Int.add_zero]

theorem addNeg (x : Int) : x + -x = 0 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => exact Int.subNatNat_self _
  | negSucc n => exact Int.subNatNat_self _

theorem addSwap (a b c d : Int) : a + b + (c + d) = a + c + (b + d) := by
  rw [addAssoc, ← addAssoc b, addComm b c, addAssoc c, ← addAssoc]

theorem negAdd (x y : Int) : -(x + y) = -x + -y := by
  have h : x + y + (-x + -y) = 0 := by rw [addSwap, addNeg, addNeg]; rfl
  rw [← Int.add_zero (-(x + y)), ← h, ← addAssoc, addComm (-(x + y)), addNeg, zeroAdd]

theorem mulComm (x y : Int) : x * y = y * x := by
  cases x <;> cases y <;> rename_i a b
  · exact congrArg Int.ofNat (Nat.mul_comm a b)
  · exact congrArg Int.negOfNat (Nat.mul_comm a (b + 1))
  · exact congrArg Int.negOfNat (Nat.mul_comm (a + 1) b)
  · exact congrArg Int.ofNat (Nat.mul_comm (a + 1) (b + 1))

theorem zeroMul (x : Int) : 0 * x = 0 := by rw [mulComm, Int.mul_zero]

theorem mulOne (x : Int) : x * 1 = x := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (Nat.mul_one n)
  | negSucc n => exact congrArg Int.negOfNat (Nat.mul_one (n + 1))

theorem negMul (x y : Int) : -x * y = -(x * y) := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => change 0 * y = -(0 * y); rw [zeroMul]; rfl
    | succ n =>
      cases y with
      | ofNat m => rfl
      | negSucc m => exact (Int.neg_neg (Int.ofNat ((n + 1) * (m + 1)))).symm
  | negSucc n =>
    cases y with
    | ofNat m => exact (Int.neg_neg (Int.ofNat ((n + 1) * m))).symm
    | negSucc m => rfl

theorem mulNeg (x y : Int) : x * -y = -(x * y) := by rw [mulComm, negMul, mulComm]

theorem stepMul (n : Nat) (x : Int) : Int.ofNat (n + 1) * x = Int.ofNat n * x + x := by
  cases x with
  | ofNat m => exact congrArg Int.ofNat (Nat.succ_mul n m)
  | negSucc m =>
    change -(Int.ofNat ((n + 1) * (m + 1))) = -(Int.ofNat (n * (m + 1))) + -(Int.ofNat (m + 1))
    rw [← negAdd, Nat.succ_mul]; rfl

private theorem distNat (n : Nat) (x y : Int) :
    Int.ofNat n * (x + y) = Int.ofNat n * x + Int.ofNat n * y := by
  induction n with
  | zero => change 0 * (x + y) = 0 * x + 0 * y; rw [zeroMul, zeroMul, zeroMul]; rfl
  | succ n ih => rw [stepMul, stepMul, stepMul, ih, addSwap]

theorem mulAdd (x y z : Int) : x * (y + z) = x * y + x * z := by
  cases x with
  | ofNat n => exact distNat n y z
  | negSucc n =>
    change -Int.ofNat (n + 1) * (y + z) = -Int.ofNat (n + 1) * y + -Int.ofNat (n + 1) * z
    rw [negMul, negMul, negMul, distNat, negAdd]

theorem addMul (x y z : Int) : (x + y) * z = x * z + y * z := by rw [mulComm, mulAdd, mulComm z x, mulComm z y]

private theorem assocNat (n : Nat) (x y : Int) :
    Int.ofNat n * x * y = Int.ofNat n * (x * y) := by
  induction n with
  | zero => change 0 * x * y = 0 * (x * y); rw [zeroMul, zeroMul, zeroMul]
  | succ n ih => rw [stepMul, stepMul, addMul, ih]

theorem mulAssoc (x y z : Int) : x * y * z = x * (y * z) := by
  cases x with
  | ofNat n => exact assocNat n y z
  | negSucc n =>
    change -Int.ofNat (n + 1) * y * z = -Int.ofNat (n + 1) * (y * z)
    rw [negMul, negMul, negMul, assocNat]

theorem mulLeftComm (x y z : Int) : x * (y * z) = y * (x * z) := by rw [← mulAssoc, mulComm x y, mulAssoc]
theorem addLeftComm (x y z : Int) : x + (y + z) = y + (x + z) := by rw [← addAssoc, addComm x y, addAssoc]
theorem twice (x : Int) : 2 * x = x + x := by
  change Int.ofNat (1 + 1) * x = _
  rw [stepMul, mulComm]; exact congrArg (· + x) (mulOne x)

-- Normalize expressions inside equality, without rewriting propositions.
macro "reorder" : tactic => `(tactic| (
  conv => lhs; simp only [addAssoc, addComm, addLeftComm, mulAssoc, mulComm, mulLeftComm]
  conv => rhs; simp only [addAssoc, addComm, addLeftComm, mulAssoc, mulComm, mulLeftComm]))

theorem subCancel (x y : Int) : x - y + y = x := by
  rw [Int.sub_eq_add_neg, addAssoc, addComm (-y), addNeg, Int.add_zero]

theorem subSelf (x : Int) : x - x = 0 := addNeg x
theorem subZero (x : Int) : x - 0 = x := Int.add_zero x
theorem addSub (x y : Int) : x + y - y = x := by
  rw [Int.sub_eq_add_neg, addAssoc, addNeg, Int.add_zero]

variable {a b c d : Int}

theorem subNN (h : a ≤ b) : 0 ≤ b - a := by
  change Int.NonNeg ((b - a) - 0)
  rw [subZero]
  exact h

theorem leSub (h : 0 ≤ b - a) : a ≤ b := by
  change Int.NonNeg ((b - a) - 0) at h
  rw [subZero] at h
  exact h

theorem subPos (h : a < b) : 0 < b - a := by
  change Int.NonNeg (b - (a + 1)) at h
  rw [Int.sub_eq_add_neg, negAdd, ← addAssoc] at h
  exact h

theorem ltSub (h : 0 < b - a) : a < b := by
  change Int.NonNeg (b - (a + 1))
  rw [Int.sub_eq_add_neg, negAdd, ← addAssoc]
  exact h

theorem reprNN (h : 0 ≤ a) : ∃ n, a = Int.ofNat n := by
  change Int.NonNeg (a - 0) at h
  rw [subZero] at h
  cases h with | mk n => exact ⟨n, rfl⟩

theorem reprPos (h : 0 < a) : ∃ n, a = Int.ofNat (n + 1) := by
  obtain ⟨n, hn⟩ := reprNN (subNN h)
  exact ⟨n, (subCancel a (0 + 1)).symm.trans (congrArg (· + 1) hn)⟩

theorem posNat (n : Nat) : 0 < Int.ofNat (n + 1) := by
  apply ltSub
  rw [subZero]
  change Int.NonNeg (Int.subNatNat (n + 1) 1)
  have e : Int.subNatNat (n + 1) 1 = Int.ofNat n := (dropBoth n 0).trans (rightZero n)
  rw [e]
  constructor

theorem nonnegOfPos (h : 0 < a) : 0 ≤ a := by
  obtain ⟨_, rfl⟩ := reprPos h
  exact Int.natCast_nonneg _

theorem neOfPos (h : 0 < a) : a ≠ 0 := by
  obtain ⟨_, rfl⟩ := reprPos h
  intro e
  cases e

theorem addNN (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ a + b := by
  obtain ⟨i, rfl⟩ := reprNN h
  obtain ⟨j, rfl⟩ := reprNN k
  exact Int.natCast_nonneg (i + j)

theorem addNP (h : 0 ≤ a) (k : 0 < b) : 0 < a + b := by
  obtain ⟨i, rfl⟩ := reprNN h
  obtain ⟨j, rfl⟩ := reprPos k
  exact posNat (i + j)

theorem addPN (h : 0 < a) (k : 0 ≤ b) : 0 < a + b := by
  rw [addComm]; exact addNP k h

theorem mulNN (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ a * b := by
  obtain ⟨i, rfl⟩ := reprNN h
  obtain ⟨j, rfl⟩ := reprNN k
  exact Int.natCast_nonneg (i * j)

theorem mulPP (h : 0 < a) (k : 0 < b) : 0 < a * b := by
  obtain ⟨i, rfl⟩ := reprPos h
  obtain ⟨j, rfl⟩ := reprPos k
  exact posNat ((i + 1) * j + i)

theorem posFactor (h : 0 < a * b) (k : 0 ≤ a) : 0 < b := by
  cases b with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (neOfPos h (Int.mul_zero a))
    | succ n => exact posNat n
  | negSucc n =>
    obtain ⟨i, rfl⟩ := reprNN k
    obtain ⟨j, e⟩ := reprPos h
    change Int.negOfNat (i * (n + 1)) = Int.ofNat (j + 1) at e
    generalize i * (n + 1) = m at e
    cases m <;> cases e

theorem sqNN (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n => exact Int.natCast_nonneg ((n + 1) * (n + 1))

theorem sqPos (h : a ≠ 0) : 0 < a * a := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (h rfl)
    | succ n => exact mulPP (posNat n) (posNat n)
  | negSucc n => exact mulPP (a := Int.ofNat (n + 1)) (b := Int.ofNat (n + 1)) (posNat n) (posNat n)

theorem reflLe (x : Int) : x ≤ x := by
  apply leSub; rw [subSelf]; exact Int.natCast_nonneg 0

theorem lePlus (h : 0 ≤ b) (x : Int) : x ≤ x + b := by
  apply leSub; rw [addComm, addSub]; exact h

theorem leChain (h : a ≤ b) (k : b ≤ c) : a ≤ c := by
  have t := addNN (subNN k) (subNN h)
  rw [show b - a = b + -a from rfl, ← addAssoc, subCancel] at t
  exact leSub t

theorem plusLe (h : a ≤ b) (k : c ≤ d) : a + c ≤ b + d := by
  apply leSub
  rw [Int.sub_eq_add_neg, negAdd, addSwap]
  exact addNN (subNN h) (subNN k)

theorem timesLe (h : a ≤ b) (k : 0 ≤ c) : c * a ≤ c * b := by
  apply leSub
  have t := mulNN k (subNN h)
  rw [Int.sub_eq_add_neg, mulAdd, mulNeg] at t
  exact t

theorem castLe {i j : Nat} (h : i ≤ j) : Int.ofNat i ≤ Int.ofNat j := by
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  exact lePlus (Int.natCast_nonneg d) _

theorem doubleNN (h : 0 ≤ a + a) : 0 ≤ a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n =>
    obtain ⟨_, e⟩ := reprNN h
    cases e

end Gram
