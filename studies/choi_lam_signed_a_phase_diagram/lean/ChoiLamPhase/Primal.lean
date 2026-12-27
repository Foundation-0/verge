import ChoiLamPhase.Poly
/-
Pillar 1: the anisotropic primal identity and sufficiency.
-/
universe u
set_option genInjectivity false
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 0

namespace ChoiLam

section
variable {K : Type u} [CRing K]

/-- The Choi-Lam quartic `w^4 + x^2 y^2 + y^2 z^2 + z^2 x^2 - 4 w x y z`. -/
def QCL : Quartic4 K where
  q4000 := 1
  q3100 := 0
  q3010 := 0
  q3001 := 0
  q2200 := 0
  q2110 := 0
  q2101 := 0
  q2020 := 0
  q2011 := 0
  q2002 := 0
  q1300 := 0
  q1210 := 0
  q1201 := 0
  q1120 := 0
  q1111 := -4
  q1102 := 0
  q1030 := 0
  q1021 := 0
  q1012 := 0
  q1003 := 0
  q0400 := 0
  q0310 := 0
  q0301 := 0
  q0220 := 1
  q0211 := 0
  q0202 := 1
  q0130 := 0
  q0121 := 0
  q0112 := 0
  q0103 := 0
  q0040 := 0
  q0031 := 0
  q0022 := 1
  q0013 := 0
  q0004 := 0

/-- `R_t = t w^2 + u1^2 x^2 + u2^2 y^2 + u3^2 z^2`. -/
def Rt (t u1 u2 u3 : K) : Quad4 K where
  c0 := t
  c1 := u1 * u1
  c2 := u2 * u2
  c3 := u3 * u3
  c4 := 0
  c5 := 0
  c6 := 0
  c7 := 0
  c8 := 0
  c9 := 0

/-- `H_h = h w^2 - u1^2 x^2 - u2^2 y^2 - u3^2 z^2`; the primal `H` is `H_(t+2)`. -/
def Hh (h u1 u2 u3 : K) : Quad4 K where
  c0 := h
  c1 := -(u1 * u1)
  c2 := -(u2 * u2)
  c3 := -(u3 * u3)
  c4 := 0
  c5 := 0
  c6 := 0
  c7 := 0
  c8 := 0
  c9 := 0

/-- `Y1 = u1 w x - y z`. -/
def Y1 (u1 : K) : Quad4 K where
  c0 := 0
  c1 := 0
  c2 := 0
  c3 := 0
  c4 := u1
  c5 := 0
  c6 := 0
  c7 := 0
  c8 := 0
  c9 := -1

/-- `Y2 = u2 w y - z x`. -/
def Y2 (u2 : K) : Quad4 K where
  c0 := 0
  c1 := 0
  c2 := 0
  c3 := 0
  c4 := 0
  c5 := u2
  c6 := 0
  c7 := 0
  c8 := -1
  c9 := 0

/-- `Y3 = u3 w z - x y`. -/
def Y3 (u3 : K) : Quad4 K where
  c0 := 0
  c1 := 0
  c2 := 0
  c3 := 0
  c4 := 0
  c5 := 0
  c6 := u3
  c7 := -1
  c8 := 0
  c9 := 0

/-- `R = A w^2 + B x^2 + C y^2 + D z^2`. -/
def Rgen (A B C D : K) : Quad4 K where
  c0 := A
  c1 := B
  c2 := C
  c3 := D
  c4 := 0
  c5 := 0
  c6 := 0
  c7 := 0
  c8 := 0
  c9 := 0

/-- The third parameter is determined by the other two. -/
theorem u3_eq {u1 u2 u3 : K} (hs : u1 + u2 + u3 = 2) : u3 = 2 - u1 - u2 := lc1 [u1, u2, u3] 1 hs

/-- Values of the Choi-Lam form. -/
theorem ev_QCL (w x y z : K) : (QCL : Quartic4 K).ev w x y z =
    w * w * w * w + x * x * (y * y) + y * y * (z * z) + z * z * (x * x) - 4 * (w * x * y * z) := by
  dsimp only [QCL, Quartic4.ev]
  exact ring_eq [w, x, y, z]

/-- Values of `R`. -/
theorem ev_Rgen (A B C D w x y z : K) : (Rgen A B C D).ev w x y z =
    A * (w * w) + B * (x * x) + C * (y * y) + D * (z * z) := by
  dsimp only [Rgen, Quad4.ev]
  exact ring_eq [A, B, C, D, w, x, y, z]

/-- The exact anisotropic primal identity, coefficientwise on all 35 quartic monomials. -/
theorem primal_identity (t u1 u2 u3 : K) (hs : u1 + u2 + u3 = 2) :
    (4 * (t + 1)) • (QCL : Quartic4 K) + Rt t u1 u2 u3 * Rt t u1 u2 u3 =
      Hh (t + 2) u1 u2 u3 * Hh (t + 2) u1 u2 u3 +
        (4 * (t + 1)) • (Y1 u1 * Y1 u1 + Y2 u2 * Y2 u2 + Y3 u3 * Y3 u3) := by
  have h3 := u3_eq hs
  subst h3
  refine Quartic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [quad_mul_def, quad_add_def, quad_smul_def, quartic_add_def, quartic_smul_def, Quad4.mul, Quad4.add, Quad4.smul, Quartic4.add, Quartic4.smul, QCL, Rt, Hh, Y1, Y2, Y3, Rgen]
     exact ring_eq [t, u1, u2])
end

section
variable {K : Type u} [OField K]
open OField

/-- The boundary form `F = Q_CL + R_t^2 / (4 (t + 1))`. -/
def Fb (t u1 u2 u3 : K) : Quartic4 K := QCL + (1 / (4 * (t + 1))) • (Rt t u1 u2 u3 * Rt t u1 u2 u3)

theorem t1_pos {t : K} (ht : -1 < t) : 0 < t + 1 := pos_of_eq (sub_pos ht) (ring_eq [t])
theorem t2_pos {t : K} (ht : -1 < t) : 0 < t + 2 :=
  pos_of_eq (add_pos (t1_pos ht) one_pos) (ring_eq [t])
theorem four_t1_pos {t : K} (ht : -1 < t) : 0 < 4 * (t + 1) := pos_mul four_pos (t1_pos ht)
theorem estar_pos {t : K} (ht : -1 < t) : 0 < 1 / (4 * (t + 1)) :=
  pos_of_eq (inv_pos (four_t1_pos ht)) (CSemi.one_mul _)

/-- At the threshold the form is an explicit weighted sum of four squares. -/
theorem boundary_four_squares {t u1 u2 u3 : K} (ht : -1 < t) (hs : u1 + u2 + u3 = 2) :
    Fb t u1 u2 u3 = (1 / (4 * (t + 1))) • (Hh (t + 2) u1 u2 u3 * Hh (t + 2) u1 u2 u3) +
      (Y1 u1 * Y1 u1 + Y2 u2 * Y2 u2 + Y3 u3 * Y3 u3) := by
  have h := primal_identity t u1 u2 u3 hs
  have hi := mul_inv' (ne_of_pos (four_t1_pos ht))
  have h2 := congrArg (fun F => (1 / (4 * (t + 1))) • F) h
  have h2 : (1 / (4 * (t + 1))) • ((4 * (t + 1)) • (QCL : Quartic4 K) + Rt t u1 u2 u3 * Rt t u1 u2 u3) = (1 / (4 * (t + 1))) • (Hh (t + 2) u1 u2 u3 * Hh (t + 2) u1 u2 u3 +
        (4 * (t + 1)) • (Y1 u1 * Y1 u1 + Y2 u2 * Y2 u2 + Y3 u3 * Y3 u3)) := h2
  have e : 1 / (4 * (t + 1)) * (4 * (t + 1)) = 1 := by
    generalize hq : 4 * (t + 1) = q at *
    exact lc1 [q, inv q] 1 hi
  rw [q_smul_add, q_smul_add, q_smul_smul, q_smul_smul, e, q_one_smul, q_one_smul] at h2
  exact h2

/-- Sequence with five prescribed entries. -/
def seq5 {α : Type u} (a b c d e : α) : Nat → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ + 4 => e

theorem wsum_four (a : Nat → K) (f : Nat → Quad4 K) : wsum 4 a f =
    a 0 • (f 0 * f 0) + (a 1 • (f 1 * f 1) + (a 2 • (f 2 * f 2) + (a 3 • (f 3 * f 3) + Quartic4.zero))) := rfl
theorem wsum_five (a : Nat → K) (f : Nat → Quad4 K) : wsum 5 a f =
    a 0 • (f 0 * f 0) + (a 1 • (f 1 * f 1) + (a 2 • (f 2 * f 2) + (a 3 • (f 3 * f 3) +
      (a 4 • (f 4 * f 4) + Quartic4.zero)))) := rfl

/-- Four weighted squares at the threshold. -/
theorem boundary_wsum {t u1 u2 u3 : K} (ht : -1 < t) (hs : u1 + u2 + u3 = 2) :
    wsum 4 (seq5 (1 / (4 * (t + 1))) 1 1 1 1)
      (seq5 (Hh (t + 2) u1 u2 u3) (Y1 u1) (Y2 u2) (Y3 u3) (Y3 u3)) = Fb t u1 u2 u3 := by
  rw [wsum_four, boundary_four_squares ht hs]
  show (1 / (4 * (t + 1))) • (Hh (t + 2) u1 u2 u3 * Hh (t + 2) u1 u2 u3) + ((1 : K) • (Y1 u1 * Y1 u1) + ((1 : K) • (Y2 u2 * Y2 u2) + ((1 : K) • (Y3 u3 * Y3 u3) + Quartic4.zero))) = _
  rw [q_one_smul, q_one_smul, q_one_smul, q_add_zero, q_add_assoc (Y1 u1 * Y1 u1)]

theorem q_reassoc (a b c d e : Quartic4 K) : a + (b + (c + (d + e))) = a + (b + (c + d)) + e := by
  rw [q_add_assoc, q_add_assoc, q_add_assoc]

/-- Five weighted squares for every `eps`; the fifth weight is `eps - 1/(4(t+1))`. -/
theorem above_wsum {t u1 u2 u3 : K} (eps : K) (ht : -1 < t) (hs : u1 + u2 + u3 = 2) :
    wsum 5 (seq5 (1 / (4 * (t + 1))) 1 1 1 (eps - 1 / (4 * (t + 1))))
      (seq5 (Hh (t + 2) u1 u2 u3) (Y1 u1) (Y2 u2) (Y3 u3) (Rt t u1 u2 u3)) =
      QCL + eps • (Rt t u1 u2 u3 * Rt t u1 u2 u3) := by
  have h := boundary_wsum ht hs
  rw [wsum_four] at h
  have h : (1 / (4 * (t + 1))) • (Hh (t + 2) u1 u2 u3 * Hh (t + 2) u1 u2 u3) + ((1 : K) • (Y1 u1 * Y1 u1) + ((1 : K) • (Y2 u2 * Y2 u2) + ((1 : K) • (Y3 u3 * Y3 u3) + Quartic4.zero))) = Fb t u1 u2 u3 := h
  rw [wsum_five]
  show (1 / (4 * (t + 1))) • (Hh (t + 2) u1 u2 u3 * Hh (t + 2) u1 u2 u3) + ((1 : K) • (Y1 u1 * Y1 u1) + ((1 : K) • (Y2 u2 * Y2 u2) + ((1 : K) • (Y3 u3 * Y3 u3) + ((eps - 1 / (4 * (t + 1))) • (Rt t u1 u2 u3 * Rt t u1 u2 u3) + Quartic4.zero)))) = _
  rw [q_add_zero] at h ⊢
  rw [q_reassoc, h]
  unfold Fb
  rw [q_add_assoc, ← q_add_smul]
  have e : 1 / (4 * (t + 1)) + (eps - 1 / (4 * (t + 1))) = eps := by
    generalize 1 / (4 * (t + 1)) = r
    exact ring_eq [r, eps]
  rw [e]

theorem seq5_nn {a b c d e : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    ∀ i, 0 ≤ seq5 a b c d e i
  | 0 => ha
  | 1 => hb
  | 2 => hc
  | 3 => hd
  | _ + 4 => he

/-- Sufficiency: for `t > -1` and `eps ≥ 1/(4(t+1))` the form is a sum of squares. -/
theorem sufficiency {t u1 u2 u3 eps : K} (ht : -1 < t) (hs : u1 + u2 + u3 = 2)
    (he : 1 / (4 * (t + 1)) ≤ eps) : IsSOS (QCL + eps • (Rt t u1 u2 u3 * Rt t u1 u2 u3)) :=
  have o : (0 : K) ≤ 1 := .inl one_pos
  ⟨5, _, _, fun i _ => seq5_nn (.inl (estar_pos ht)) o o o (sub_nonneg he) i, above_wsum eps ht hs⟩

/-! ### Unnormalised parameters -/

/-- The unnormalised threshold `eps_* = 4 / (L^2 (L^2 + 4 A))`. -/
def epsStar (A L : K) : K := 4 / (L * L * (L * L + 4 * A))

/-- With `u_i = 2 sqrt(B_i) / L` and `t = 4 A / L^2`, `R = (L^2 / 4) R_t`. -/
theorem Rgen_scale {A b c d L : K} (hL : 0 < L) :
    Rgen A (b * b) (c * c) (d * d) =
      (L * L / 4) • Rt (4 * A / (L * L)) (2 * b / L) (2 * c / L) (2 * d / L) := by
  have h1 := mul_inv' (ne_of_pos hL)
  have h2 := mul_inv' (ne_of_pos (pos_mul hL hL))
  have h4 := mul_inv' (ne_of_pos (four_pos (K := K)))
  have key : ∀ b : K, b * b = L * L / 4 * (2 * b / L * (2 * b / L)) := fun b =>
    lc2 [b, L, inv L, inv 4] (-(b * b * (L * inv L * 4 * inv 4) + b * b * (4 * inv 4))) h1 (-(b * b)) h4
  refine Quad4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show A = L * L / 4 * (4 * A / (L * L))
    generalize L * L = M at *
    exact lc2 [A, M, inv M, inv 4] (-(A * (4 * inv 4))) h2 (-A) h4
  · exact key b
  · exact key c
  · exact key d
  all_goals exact (mul_zero' _).symm

theorem params_sum {b c d L : K} (hL : 0 < L) (h : L = b + c + d) :
    2 * b / L + 2 * c / L + 2 * d / L = 2 :=
  lc2 [b, c, d, L, inv L] 2 (mul_inv' (ne_of_pos hL)) (-(2 * inv L)) h

/-- The unnormalised family is the normalised one with `eps' = eps L^4 / 16`. -/
theorem family_scale {A b c d L : K} (hL : 0 < L) (eps : K) :
    QCL + eps • (Rgen A (b * b) (c * c) (d * d) * Rgen A (b * b) (c * c) (d * d)) =
    QCL + (eps * (L * L / 4 * (L * L / 4))) •
      (Rt (4 * A / (L * L)) (2 * b / L) (2 * c / L) (2 * d / L) *
       Rt (4 * A / (L * L)) (2 * b / L) (2 * c / L) (2 * d / L)) := by
  rw [Rgen_scale hL, q_smul_sq, q_smul_smul]

theorem t_cond {A L : K} (hL : 0 < L) (hA : 0 < L * L + 4 * A) : -1 < 4 * A / (L * L) := by
  have hM := pos_mul hL hL
  apply lt_of_sub_pos
  refine pos_of_eq (pos_mul (inv_pos hM) hA) ?_
  have h := mul_inv' (ne_of_pos hM)
  generalize L * L = M at *
  exact lc1 [A, M, inv M] (-1) h

/-- The unnormalised threshold corresponds to `1 / (4 (t + 1))`. -/
theorem epsStar_scale {A L : K} (hL : 0 < L) (hA : 0 < L * L + 4 * A) :
    epsStar A L * (L * L / 4 * (L * L / 4)) = 1 / (4 * (4 * A / (L * L) + 1)) := by
  have hM := pos_mul hL hL
  have hP := pos_mul hM hA
  have hn := four_t1_pos (t_cond hL hA)
  apply cancel (ne_of_pos hn)
  unfold epsStar
  have h1 := mul_inv' (ne_of_pos hM)
  have h2 := mul_inv' (ne_of_pos hP)
  have h3 := mul_inv' (ne_of_pos hn)
  have h4 := mul_inv' (ne_of_pos (four_pos (K := K)))
  have e : 4 * (4 * A / (L * L) + 1) * (1 / (4 * (4 * A / (L * L) + 1))) = 1 := by
    generalize 4 * (4 * A / (L * L) + 1) = q at *
    exact lc1 [q, inv q] 1 h3
  rw [e, div_def' 4 (L * L * (L * L + 4 * A))]
  generalize L * L = M at *
  generalize inv (M * (M + 4 * A)) = J at *
  exact lc3 [A, M, J, inv M, inv 4] (64 * A * J * M * inv 4 ^ 2) h1 (J * M * (4 * A + M) * (4 * inv 4 + 1)) h4 1 h2
end

end ChoiLam
