import Int64GramPsd.Int64Bounds

namespace Gram

-- Fraction-free elimination. The tail variables can be scaled by the
-- pivot, so necessity uses only integer test vectors.
def block (a x t r : Int) := a * x * x + x * t + x * t + r
def det2 (a b d : Int) := a * d - b * b
def det3 (a b c d e f : Int) :=
  a * d * f + b * c * e + b * c * e - (a * e * e + d * c * c + f * b * b)
def q2 (a b d x y : Int) := block a x (b * y) (d * y * y)
def q3 (a b c d e f x y z : Int) := block a x (b * y + c * z) (q2 d e f y z)

macro "expandProducts" : tactic => `(tactic| (
  conv => lhs; simp only [Int.sub_eq_add_neg, addMul, mulAdd, negAdd, negMul, mulNeg, Int.neg_neg]
  conv => rhs; simp only [Int.sub_eq_add_neg, addMul, mulAdd, negAdd, negMul, mulNeg, Int.neg_neg]
  reorder))

theorem completeSquare (a x t r : Int) :
    a * block a x t r = (a * x + t) * (a * x + t) + (a * r - t * t) := by
  have h : (a * x + t) * (a * x + t) + a * r = a * block a x t r + t * t := by
    unfold block; expandProducts
  rw [Int.sub_eq_add_neg, ← addAssoc, h, addAssoc, addNeg, Int.add_zero]

theorem eliminate (a t r : Int) :
    block a (-t) (a * t) (a * a * r) = a * (a * r - t * t) := by
  unfold block
  rw [mulNeg, negMul, mulNeg, negMul, Int.neg_neg, mulComm t (a * t), addNeg, zeroAdd, Int.sub_eq_add_neg, mulAdd, mulNeg, mulAssoc a a, mulAssoc a t, addComm]

theorem schur2 (a b d y : Int) :
    a * (d * y * y) - (b * y) * (b * y) = det2 a b d * y * y := by
  unfold det2; expandProducts

theorem schur3 (a b c d e f y z : Int) :
    a * q2 d e f y z - (b * y + c * z) * (b * y + c * z) =
      q2 (det2 a b d) (a * e - b * c) (det2 a c f) y z := by
  unfold q2 block det2; expandProducts

theorem bareiss (a b c d e f : Int) :
    det2 (det2 a b d) (a * e - b * c) (det2 a c f) = a * det3 a b c d e f := by
  have h : det2 (det2 a b d) (a * e - b * c) (det2 a c f) =
      a * det3 a b c d e f + (b * b * c * c + -(b * b * c * c)) := by
    unfold det2 det3; expandProducts
  rw [h, addNeg, Int.add_zero]

theorem prodNe {a x : Int} (p : 0 < a) (h : x ≠ 0) : a * x ≠ 0 := by
  intro e
  have t := mulPP p (sqPos h)
  rw [← mulAssoc, e, zeroMul] at t
  exact neOfPos t rfl

theorem blockPos {a x t r : Int} (ha : 0 < a) (h : 0 < a * r - t * t) :
    0 < block a x t r := by
  apply posFactor (a := a) _ (nonnegOfPos ha)
  rw [completeSquare]
  exact addNP (sqNN _) h

theorem axis (a b d x : Int) : q2 a b d x 0 = a * x * x := by
  unfold q2 block
  rw [Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.add_zero, Int.add_zero]

def PD2 (a b d : Int) := ∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < q2 a b d x y

theorem pivot2 (a b d : Int) : PD2 a b d ↔ 0 < a ∧ 0 < det2 a b d := by
  constructor
  · intro h
    have ha := h 1 0 (.inl (by decide))
    rw [axis, mulOne, mulOne] at ha
    have t := h (-b) a (.inr (neOfPos ha))
    unfold q2 at t
    rw [mulComm b a, show d * a * a = a * a * d by reorder, eliminate] at t
    exact ⟨ha, posFactor t (nonnegOfPos ha)⟩
  · rintro ⟨ha, hd⟩ x y h
    by_cases e : y = 0
    · subst y
      rw [axis, mulAssoc]
      exact mulPP ha (sqPos (h.resolve_right (fun p => p rfl)))
    · apply blockPos ha
      rw [schur2, mulAssoc]
      exact mulPP hd (sqPos e)

def PD3 (a b c d e f : Int) :=
  ∀ x y z, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 → 0 < q3 a b c d e f x y z

theorem axis3 (a b c d e f x : Int) : q3 a b c d e f x 0 0 = a * x * x := by
  unfold q3
  rw [axis, Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.add_zero]
  unfold block; rw [Int.mul_zero, Int.add_zero, Int.add_zero, Int.add_zero]

theorem pivot3 (a b c d e f : Int) :
    PD3 a b c d e f ↔ 0 < a ∧ 0 < det2 a b d ∧ 0 < det3 a b c d e f := by
  constructor
  · intro h
    have ha := h 1 0 0 (.inl (by decide))
    rw [axis3, mulOne, mulOne] at ha
    have p : PD2 (det2 a b d) (a * e - b * c) (det2 a c f) := by
      intro y z hyz
      have t := h (-(b * y + c * z)) (a * y) (a * z)
        (.inr (hyz.imp (prodNe ha) (prodNe ha)))
      have scale : q2 d e f (a * y) (a * z) = a * a * q2 d e f y z := by
        unfold q2 block; expandProducts
      unfold q3 at t
      rw [scale, show b * (a * y) + c * (a * z) = a * (b * y + c * z) by rw [mulAdd]; rw [mulLeftComm b a, mulLeftComm c a],
        eliminate, schur3] at t
      exact posFactor t (nonnegOfPos ha)
    obtain ⟨hd, hf⟩ := (pivot2 _ _ _).mp p
    rw [bareiss] at hf
    exact ⟨ha, hd, posFactor hf (nonnegOfPos ha)⟩
  · rintro ⟨ha, hd, hf⟩ x y z h
    have p := mulPP ha hf
    rw [← bareiss] at p
    have s := (pivot2 _ _ _).mpr ⟨hd, p⟩
    have tail (u : y ≠ 0 ∨ z ≠ 0) : 0 < q3 a b c d e f x y z := by
      apply blockPos ha
      rw [schur3]; exact s y z u
    by_cases hy : y = 0
    · by_cases hz : z = 0
      · subst y; subst z
        rw [axis3, mulAssoc]
        apply mulPP ha; apply sqPos
        exact h.resolve_right (fun u => u.elim (· rfl) (· rfl))
      · exact tail (.inr hz)
    · exact tail (.inl hy)

def two {α : Type} (x y : α) (i : Fin 2) : α := if i.val = 0 then x else y
def three {α : Type} (x y z : α) (i : Fin 3) : α :=
  if i.val = 0 then x else if i.val = 1 then y else z

def sym2 (a b d : Int) : Mat 2 2 := two (two a b) (two b d)
def sym3 (a b c d e f : Int) : Mat 3 3 :=
  three (three a b c) (three b d e) (three c e f)

def i0 : Fin 2 := first
def i1 : Fin 2 := first.succ
def j0 : Fin 3 := first
def j1 : Fin 3 := i0.succ
def j2 : Fin 3 := i1.succ

theorem coords2 {v : Vec 2} (h : Nonzero v) : v i0 ≠ 0 ∨ v i1 ≠ 0 := by
  obtain ⟨i, p⟩ := h
  revert p
  refine splitFin (P := fun r => v r ≠ 0 → v i0 ≠ 0 ∨ v i1 ≠ 0) Or.inl ?_ i
  intro j
  refine splitFin (P := fun r => v r.succ ≠ 0 → v i0 ≠ 0 ∨ v i1 ≠ 0) Or.inr ?_ j
  exact fun r => False.elim (Nat.not_succ_le_zero _ r.isLt)

theorem coords3 {v : Vec 3} (h : Nonzero v) : v j0 ≠ 0 ∨ v j1 ≠ 0 ∨ v j2 ≠ 0 := by
  obtain ⟨i, p⟩ := h
  revert p
  refine splitFin (P := fun r => v r ≠ 0 → v j0 ≠ 0 ∨ v j1 ≠ 0 ∨ v j2 ≠ 0) Or.inl ?_ i
  exact fun j hj => Or.inr (coords2 (v := fun r => v r.succ) ⟨j, hj⟩)

theorem eval2 (a b d : Int) (v : Vec 2) :
    quadForm (sym2 a b d) v = q2 a b d (v i0) (v i1) := by
  change v i0 * a * v i0 + (v i0 * b * v i1 + 0) + (v i1 * b * v i0 + (v i1 * d * v i1 + 0) + 0) = _
  unfold q2 block
  rw [Int.add_zero, Int.add_zero, Int.add_zero]; reorder

theorem eval3 (a b c d e f : Int) (v : Vec 3) :
    quadForm (sym3 a b c d e f) v = q3 a b c d e f (v j0) (v j1) (v j2) := by
  change v j0 * a * v j0 + (v j0 * b * v j1 + (v j0 * c * v j2 + 0))+
    (v j1 * b * v j0 + (v j1 * d * v j1 + (v j1 * e * v j2 + 0))+
    (v j2 * c * v j0 + (v j2 * e * v j1 + (v j2 * f * v j2 + 0)) + 0)) = _
  unfold q3 q2 block
  rw [Int.add_zero, Int.add_zero, Int.add_zero, Int.add_zero, mulAdd (v j0)]
  reorder

theorem sylvester2 (a b d : Int) :
    IsStrictPD (sym2 a b d) ↔ 0 < a ∧ 0 < det2 a b d := by
  refine Iff.trans ?_ (pivot2 a b d)
  constructor
  · intro p x y h
    have t := p (two x y) (h.elim (fun u => ⟨i0, u⟩) (fun u => ⟨i1, u⟩))
    rw [eval2] at t; exact t
  · intro p v h
    rw [eval2]; exact p _ _ (coords2 h)

theorem sylvester3 (a b c d e f : Int) :
    IsStrictPD (sym3 a b c d e f) ↔ 0 < a ∧ 0 < det2 a b d ∧ 0 < det3 a b c d e f := by
  refine Iff.trans ?_ (pivot3 a b c d e f)
  constructor
  · intro p x y z h
    have t := p (three x y z) (h.elim (fun u => ⟨j0, u⟩)
      (fun r => r.elim (fun u => ⟨j1, u⟩) (fun u => ⟨j2, u⟩)))
    rw [eval3] at t; exact t
  · intro p v h
    rw [eval3]; exact p _ _ _ (coords3 h)

end Gram
