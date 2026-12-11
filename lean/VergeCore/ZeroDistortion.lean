/-
  VergeCore.ZeroDistortion — M14 Zero-Distortion Limit & Absorbing Soundness Boundary

  Formalizes the sharp separation between lossy statistical compression (D > 0)
  and formal proof (D = 0): exact soundness characterization, absorbing boundary
  preservation under monotone refinement, 1-bit ex-falso separation, and
  zero-distortion Pareto dominance.
-/

namespace VergeCore

/-- Triple `(rate, distortion, verifyCost)` unifying lossy refinement (`D > 0`) and formal proof (`D = 0`). -/
structure CompressionState where
  rate : Nat
  distortion : Nat
  verifyCost : Nat
  deriving DecidableEq, Repr

/-- Exact mathematical soundness is the absorbing `D = 0` boundary. -/
def IsExactSound (s : CompressionState) : Prop :=
  s.distortion = 0

/-- Exact characterization: `D = 0 ↔ IsExactSound`. -/
theorem m14_zero_distortion_iff_sound (s : CompressionState) :
    s.distortion = 0 ↔ IsExactSound s :=
  Iff.rfl

/-- Absorbing boundary: non-increasing distortion starting from `D = 0` preserves soundness. -/
theorem m14_monotone_refinement_preserves_zero {s1 s2 : CompressionState}
    (hmono : s2.distortion ≤ s1.distortion) (hs1 : IsExactSound s1) :
    IsExactSound s2 := by
  unfold IsExactSound at *
  rw [hs1] at hmono
  exact Nat.eq_zero_of_le_zero hmono

/-- Sharp 1-bit separation: any defect `1 <= D` breaks exact mathematical soundness. -/
theorem m14_nonzero_distortion_breaks_soundness {s : CompressionState}
    (hdefect : 1 ≤ s.distortion) :
    ¬ IsExactSound s := by
  intro hzero
  unfold IsExactSound at hzero
  rw [hzero] at hdefect
  exact Nat.not_succ_le_zero 0 hdefect

/-- Zero-distortion Pareto dominance under strictly lower verification cost. -/
theorem m14_pareto_dominance_at_zero_distortion {s1 s2 : CompressionState}
    (hs1 : IsExactSound s1)
    (hD : s2.distortion ≤ s1.distortion)
    (hR : s2.rate ≤ s1.rate)
    (hC : s2.verifyCost < s1.verifyCost) :
    IsExactSound s2 ∧ s2.rate ≤ s1.rate ∧ s2.verifyCost < s1.verifyCost :=
  ⟨m14_monotone_refinement_preserves_zero hD hs1, hR, hC⟩

end VergeCore
