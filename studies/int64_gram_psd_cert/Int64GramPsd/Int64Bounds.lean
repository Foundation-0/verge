import Int64GramPsd.ShiftedCholesky

namespace Gram

def INT64_MAX : Int := 9223372036854775807
def INT64_MIN : Int := -9223372036854775808
def inInt64 (x : Int) := INT64_MIN ≤ x ∧ x ≤ INT64_MAX
def Safe (x b : Int) := intAbs x ≤ b ∧ inInt64 x

variable {n k : Nat} {a b c : Int}

theorem leAbs (x : Int) : x ≤ intAbs x := by
  cases x with
  | ofNat n => exact reflLe _
  | negSucc n =>
    apply leSub
    exact Int.natCast_nonneg ((n + 1) + (n + 1))

theorem negLeAbs (x : Int) : -x ≤ intAbs x := by
  rw [← absNeg]; exact leAbs _

theorem absLe (h : a ≤ b) (g : -a ≤ b) : intAbs a ≤ b := by
  cases a with
  | ofNat n => exact h
  | negSucc n => exact g

theorem absAdd (x y : Int) : intAbs (x + y) ≤ intAbs x + intAbs y := by
  apply absLe (plusLe (leAbs x) (leAbs y))
  rw [negAdd]; exact plusLe (negLeAbs x) (negLeAbs y)

theorem absMul (x y : Int) : intAbs (x * y) = intAbs x * intAbs y := by
  cases x with
  | ofNat i =>
    cases y with
    | ofNat j => rfl
    | negSucc j => exact absNeg (Int.ofNat (i * (j + 1)))
  | negSucc i =>
    cases y with
    | ofNat j => exact absNeg (Int.ofNat ((i + 1) * j))
    | negSucc j => rfl

theorem absId {x : Int} (h : 0 ≤ x) : intAbs x = x := by
  obtain ⟨_, rfl⟩ := reprNN h
  rfl

theorem safeOf (h : intAbs a ≤ b) (t : b ≤ INT64_MAX) : Safe a b := by
  have p := negLe (leChain (negLeAbs a) (leChain h t))
  rw [Int.neg_neg] at p
  exact ⟨h, leChain (show INT64_MIN ≤ -INT64_MAX by decide) p, leChain (leAbs a) (leChain h t)⟩

theorem safeSub (h : intAbs a ≤ b) {x : Int} (g : intAbs x ≤ c)
    (t : b + c ≤ INT64_MAX) : Safe (a - x) (b + c) := by
  apply safeOf _ t
  rw [Int.sub_eq_add_neg]
  apply leChain (absAdd a (-x))
  rw [absNeg]; exact plusLe h g

theorem absSumBound {f : Vec n} (h : ∀ i, intAbs (f i) ≤ b) :
    intAbs (sumFin n f) ≤ Int.ofNat n * b := by
  induction n with
  | zero => rw [show Int.ofNat 0 = 0 from rfl, zeroMul]; exact reflLe 0
  | succ n ih =>
    rw [sumStep, stepMul, addComm (Int.ofNat n * b)]
    exact leChain (absAdd _ _) (plusLe (h first) (ih (fun i => h i.succ)))

-- Any subset, including each prefix and each individual product.
def SafeSum (f : Vec n) (limit : Int) :=
  Safe (sumFin n f) limit ∧
  ∀ keep : Fin n → Bool, Safe (sumFin n (fun i => if keep i then f i else 0)) limit

theorem safeSumOf {f : Vec n} (h : ∀ i, intAbs (f i) ≤ b)
    (t : Int.ofNat n * b ≤ INT64_MAX) : SafeSum f (Int.ofNat n * b) := by
  refine ⟨safeOf (absSumBound h) t, fun keep => safeOf (absSumBound ?_) t⟩
  intro i
  cases keep i with
  | true => exact h i
  | false => exact leChain (absNN _) (h i)

def budget (n k : Nat) (m g : Int) :=
  Int.ofNat (n + 2) * (m + Int.ofNat k * g * g)

theorem overflowSafety (M : Mat n n) (G : Mat n k) {m g : Int}
    (hm : 0 ≤ m) (hg : 0 ≤ g)
    (hM : ∀ i j, intAbs (M i j) ≤ m) (hG : ∀ i j, intAbs (G i j) ≤ g)
    (guard : budget n k m g ≤ INT64_MAX) :
    let q := Int.ofNat k * g * g
    let b := m + q
    let E := residual M G
    (∀ i j, SafeSum (fun c => G i c * G j c) q) ∧
    (∀ i j, Safe (E i j) b) ∧
    (∀ i, SafeSum (off E i) (Int.ofNat n * b)) ∧
    (∀ i, Safe (margin E i) (Int.ofNat (n + 1) * b)) ∧
    (∀ i, SafeSum (fun j => intAbs (E i j)) (Int.ofNat n * b)) ∧
    (∀ i, Safe (2 * E i i) (b + b)) := by
  let q := Int.ofNat k * g * g
  let b := m + q
  let E := residual M G
  have hb : 0 ≤ b := addNN hm (mulNN (mulNN (Int.natCast_nonneg _) hg) hg)
  change Int.ofNat (n + 2) * b ≤ INT64_MAX at guard
  rw [stepMul] at guard
  have t1 := leChain (lePlus hb _) guard
  have t := t1
  rw [stepMul] at t
  have tn := leChain (lePlus hb _) t
  have tb : b ≤ INT64_MAX := by
    rw [addComm] at t
    exact leChain (lePlus (mulNN (Int.natCast_nonneg _) hb) _) t
  have tq : q ≤ INT64_MAX := by
    apply leChain _ tb
    unfold b; rw [addComm]; exact lePlus hm _
  have gram (i j : Fin n) : SafeSum (fun c => G i c * G j c) q := by
    unfold q; rw [mulAssoc]
    apply safeSumOf _ (by rw [← mulAssoc]; exact tq)
    intro c; rw [absMul]
    apply leChain (timesLe (hG j c) (absNN _))
    rw [mulComm]; exact timesLe (hG i c) hg
  have res (i j : Fin n) : Safe (E i j) b :=
    safeSub (hM i j) (gram i j).1.1 tb
  have row (i : Fin n) : SafeSum (off E i) (Int.ofNat n * b) := by
    apply safeSumOf _ tn; intro j
    rw [absId (offNN E i j)]
    unfold off; by_cases h : j = i
    · rw [ite_eq_left h]; exact hb
    · rw [ite_eq_right h]; exact (res i j).1
  refine ⟨gram, res, row, ?_, ?_, ?_⟩
  · intro i
    rw [stepMul, addComm]
    rw [addComm] at t
    exact safeSub (res i i).1 (row i).1.1 t
  · intro i
    apply safeSumOf _ tn
    intro j; rw [absId (absNN _)]; exact (res i j).1
  · intro i
    rw [twice]
    apply safeOf (leChain (absAdd _ _) (plusLe (res i i).1 (res i i).1))
    rw [stepMul, addAssoc] at guard
    rw [addComm] at guard
    exact leChain (lePlus (mulNN (Int.natCast_nonneg _) hb) _) guard

theorem hilbert4 : budget 4 4 428400000 20596 ≤ INT64_MAX := by decide
theorem dense16 : budget 16 16 160000000 11000 ≤ INT64_MAX := by decide
theorem dense64 : budget 64 64 379000000 11000 ≤ INT64_MAX := by decide

theorem doubleDiagonal (E : Mat n n) (i : Fin n) (h : 0 ≤ E i i) :
    2 * E i i - sumFin n (fun j => intAbs (E i j)) = margin E i := by
  have e (j : Fin n) : intAbs (E i j) = off E i j + (if j = i then E i i else 0) := by
    unfold off
    by_cases p : j = i
    · subst j; rw [ite_eq_left rfl, ite_eq_left rfl, zeroAdd, absId h]
    · rw [ite_eq_right p, ite_eq_right p, Int.add_zero]
  rw [sumEq e, sumAdd, spike, twice, Int.sub_eq_add_neg, negAdd, addComm (-(sumFin n (off E i))),
    ← addAssoc, addAssoc (E i i) (E i i), addNeg, Int.add_zero]
  rfl

end Gram
