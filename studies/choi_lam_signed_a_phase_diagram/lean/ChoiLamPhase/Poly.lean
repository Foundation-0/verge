import ChoiLamPhase.OrdField
/-
Exact quadratic forms (10 coefficients) and quartic forms (35 coefficients) in `w, x, y, z`.
Field `qabcd` of `Quartic4` is the coefficient of `w^a x^b y^c z^d`.
-/
universe u
set_option genInjectivity false
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 0

namespace ChoiLam

/-- Quadratic forms: coefficients of w², x², y², z², wx, wy, wz, xy, xz, yz. -/
structure Quad4 (K : Type u) where
  c0 : K
  c1 : K
  c2 : K
  c3 : K
  c4 : K
  c5 : K
  c6 : K
  c7 : K
  c8 : K
  c9 : K

/-- Quartic forms, with all 35 coefficients. -/
structure Quartic4 (K : Type u) where
  q4000 : K
  q3100 : K
  q3010 : K
  q3001 : K
  q2200 : K
  q2110 : K
  q2101 : K
  q2020 : K
  q2011 : K
  q2002 : K
  q1300 : K
  q1210 : K
  q1201 : K
  q1120 : K
  q1111 : K
  q1102 : K
  q1030 : K
  q1021 : K
  q1012 : K
  q1003 : K
  q0400 : K
  q0310 : K
  q0301 : K
  q0220 : K
  q0211 : K
  q0202 : K
  q0130 : K
  q0121 : K
  q0112 : K
  q0103 : K
  q0040 : K
  q0031 : K
  q0022 : K
  q0013 : K
  q0004 : K

variable {K : Type u}

theorem Quad4.ext : ∀ {f g : Quad4 K}, f.c0 = g.c0 → f.c1 = g.c1 → f.c2 = g.c2 → f.c3 = g.c3 → f.c4 = g.c4 → f.c5 = g.c5 → f.c6 = g.c6 → f.c7 = g.c7 → f.c8 = g.c8 → f.c9 = g.c9 → f = g
  | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl => rfl

theorem Quartic4.ext : ∀ {F G : Quartic4 K}, F.q4000 = G.q4000 → F.q3100 = G.q3100 → F.q3010 = G.q3010 → F.q3001 = G.q3001 → F.q2200 = G.q2200 → F.q2110 = G.q2110 → F.q2101 = G.q2101 → F.q2020 = G.q2020 → F.q2011 = G.q2011 → F.q2002 = G.q2002 → F.q1300 = G.q1300 → F.q1210 = G.q1210 → F.q1201 = G.q1201 → F.q1120 = G.q1120 → F.q1111 = G.q1111 → F.q1102 = G.q1102 → F.q1030 = G.q1030 → F.q1021 = G.q1021 → F.q1012 = G.q1012 → F.q1003 = G.q1003 → F.q0400 = G.q0400 → F.q0310 = G.q0310 → F.q0301 = G.q0301 → F.q0220 = G.q0220 → F.q0211 = G.q0211 → F.q0202 = G.q0202 → F.q0130 = G.q0130 → F.q0121 = G.q0121 → F.q0112 = G.q0112 → F.q0103 = G.q0103 → F.q0040 = G.q0040 → F.q0031 = G.q0031 → F.q0022 = G.q0022 → F.q0013 = G.q0013 → F.q0004 = G.q0004 → F = G
  | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl => rfl

section
variable [CRing K]

/-- Product of two quadratic forms. -/
def Quad4.mul (f g : Quad4 K) : Quartic4 K where
  q4000 := f.c0 * g.c0
  q3100 := f.c0 * g.c4 + f.c4 * g.c0
  q3010 := f.c0 * g.c5 + f.c5 * g.c0
  q3001 := f.c0 * g.c6 + f.c6 * g.c0
  q2200 := f.c0 * g.c1 + f.c1 * g.c0 + f.c4 * g.c4
  q2110 := f.c0 * g.c7 + f.c4 * g.c5 + f.c5 * g.c4 + f.c7 * g.c0
  q2101 := f.c0 * g.c8 + f.c4 * g.c6 + f.c6 * g.c4 + f.c8 * g.c0
  q2020 := f.c0 * g.c2 + f.c2 * g.c0 + f.c5 * g.c5
  q2011 := f.c0 * g.c9 + f.c5 * g.c6 + f.c6 * g.c5 + f.c9 * g.c0
  q2002 := f.c0 * g.c3 + f.c3 * g.c0 + f.c6 * g.c6
  q1300 := f.c1 * g.c4 + f.c4 * g.c1
  q1210 := f.c1 * g.c5 + f.c4 * g.c7 + f.c5 * g.c1 + f.c7 * g.c4
  q1201 := f.c1 * g.c6 + f.c4 * g.c8 + f.c6 * g.c1 + f.c8 * g.c4
  q1120 := f.c2 * g.c4 + f.c4 * g.c2 + f.c5 * g.c7 + f.c7 * g.c5
  q1111 := f.c4 * g.c9 + f.c5 * g.c8 + f.c6 * g.c7 + f.c7 * g.c6 + f.c8 * g.c5 + f.c9 * g.c4
  q1102 := f.c3 * g.c4 + f.c4 * g.c3 + f.c6 * g.c8 + f.c8 * g.c6
  q1030 := f.c2 * g.c5 + f.c5 * g.c2
  q1021 := f.c2 * g.c6 + f.c5 * g.c9 + f.c6 * g.c2 + f.c9 * g.c5
  q1012 := f.c3 * g.c5 + f.c5 * g.c3 + f.c6 * g.c9 + f.c9 * g.c6
  q1003 := f.c3 * g.c6 + f.c6 * g.c3
  q0400 := f.c1 * g.c1
  q0310 := f.c1 * g.c7 + f.c7 * g.c1
  q0301 := f.c1 * g.c8 + f.c8 * g.c1
  q0220 := f.c1 * g.c2 + f.c2 * g.c1 + f.c7 * g.c7
  q0211 := f.c1 * g.c9 + f.c7 * g.c8 + f.c8 * g.c7 + f.c9 * g.c1
  q0202 := f.c1 * g.c3 + f.c3 * g.c1 + f.c8 * g.c8
  q0130 := f.c2 * g.c7 + f.c7 * g.c2
  q0121 := f.c2 * g.c8 + f.c7 * g.c9 + f.c8 * g.c2 + f.c9 * g.c7
  q0112 := f.c3 * g.c7 + f.c7 * g.c3 + f.c8 * g.c9 + f.c9 * g.c8
  q0103 := f.c3 * g.c8 + f.c8 * g.c3
  q0040 := f.c2 * g.c2
  q0031 := f.c2 * g.c9 + f.c9 * g.c2
  q0022 := f.c2 * g.c3 + f.c3 * g.c2 + f.c9 * g.c9
  q0013 := f.c3 * g.c9 + f.c9 * g.c3
  q0004 := f.c3 * g.c3

/-- Sum of quadratic forms. -/
def Quad4.add (f g : Quad4 K) : Quad4 K where
  c0 := f.c0 + g.c0
  c1 := f.c1 + g.c1
  c2 := f.c2 + g.c2
  c3 := f.c3 + g.c3
  c4 := f.c4 + g.c4
  c5 := f.c5 + g.c5
  c6 := f.c6 + g.c6
  c7 := f.c7 + g.c7
  c8 := f.c8 + g.c8
  c9 := f.c9 + g.c9

/-- Scalar multiple of a quadratic form. -/
def Quad4.smul (c : K) (f : Quad4 K) : Quad4 K where
  c0 := c * f.c0
  c1 := c * f.c1
  c2 := c * f.c2
  c3 := c * f.c3
  c4 := c * f.c4
  c5 := c * f.c5
  c6 := c * f.c6
  c7 := c * f.c7
  c8 := c * f.c8
  c9 := c * f.c9

/-- Sum of quartic forms. -/
def Quartic4.add (F G : Quartic4 K) : Quartic4 K where
  q4000 := F.q4000 + G.q4000
  q3100 := F.q3100 + G.q3100
  q3010 := F.q3010 + G.q3010
  q3001 := F.q3001 + G.q3001
  q2200 := F.q2200 + G.q2200
  q2110 := F.q2110 + G.q2110
  q2101 := F.q2101 + G.q2101
  q2020 := F.q2020 + G.q2020
  q2011 := F.q2011 + G.q2011
  q2002 := F.q2002 + G.q2002
  q1300 := F.q1300 + G.q1300
  q1210 := F.q1210 + G.q1210
  q1201 := F.q1201 + G.q1201
  q1120 := F.q1120 + G.q1120
  q1111 := F.q1111 + G.q1111
  q1102 := F.q1102 + G.q1102
  q1030 := F.q1030 + G.q1030
  q1021 := F.q1021 + G.q1021
  q1012 := F.q1012 + G.q1012
  q1003 := F.q1003 + G.q1003
  q0400 := F.q0400 + G.q0400
  q0310 := F.q0310 + G.q0310
  q0301 := F.q0301 + G.q0301
  q0220 := F.q0220 + G.q0220
  q0211 := F.q0211 + G.q0211
  q0202 := F.q0202 + G.q0202
  q0130 := F.q0130 + G.q0130
  q0121 := F.q0121 + G.q0121
  q0112 := F.q0112 + G.q0112
  q0103 := F.q0103 + G.q0103
  q0040 := F.q0040 + G.q0040
  q0031 := F.q0031 + G.q0031
  q0022 := F.q0022 + G.q0022
  q0013 := F.q0013 + G.q0013
  q0004 := F.q0004 + G.q0004

/-- Scalar multiple of a quartic form. -/
def Quartic4.smul (c : K) (F : Quartic4 K) : Quartic4 K where
  q4000 := c * F.q4000
  q3100 := c * F.q3100
  q3010 := c * F.q3010
  q3001 := c * F.q3001
  q2200 := c * F.q2200
  q2110 := c * F.q2110
  q2101 := c * F.q2101
  q2020 := c * F.q2020
  q2011 := c * F.q2011
  q2002 := c * F.q2002
  q1300 := c * F.q1300
  q1210 := c * F.q1210
  q1201 := c * F.q1201
  q1120 := c * F.q1120
  q1111 := c * F.q1111
  q1102 := c * F.q1102
  q1030 := c * F.q1030
  q1021 := c * F.q1021
  q1012 := c * F.q1012
  q1003 := c * F.q1003
  q0400 := c * F.q0400
  q0310 := c * F.q0310
  q0301 := c * F.q0301
  q0220 := c * F.q0220
  q0211 := c * F.q0211
  q0202 := c * F.q0202
  q0130 := c * F.q0130
  q0121 := c * F.q0121
  q0112 := c * F.q0112
  q0103 := c * F.q0103
  q0040 := c * F.q0040
  q0031 := c * F.q0031
  q0022 := c * F.q0022
  q0013 := c * F.q0013
  q0004 := c * F.q0004

/-- The zero quartic form. -/
def Quartic4.zero  : Quartic4 K where
  q4000 := 0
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
  q1111 := 0
  q1102 := 0
  q1030 := 0
  q1021 := 0
  q1012 := 0
  q1003 := 0
  q0400 := 0
  q0310 := 0
  q0301 := 0
  q0220 := 0
  q0211 := 0
  q0202 := 0
  q0130 := 0
  q0121 := 0
  q0112 := 0
  q0103 := 0
  q0040 := 0
  q0031 := 0
  q0022 := 0
  q0013 := 0
  q0004 := 0

instance : Add (Quad4 K) := ⟨Quad4.add⟩
instance : HSMul K (Quad4 K) (Quad4 K) := ⟨Quad4.smul⟩
instance : HMul (Quad4 K) (Quad4 K) (Quartic4 K) := ⟨Quad4.mul⟩
instance : Add (Quartic4 K) := ⟨Quartic4.add⟩
instance : HSMul K (Quartic4 K) (Quartic4 K) := ⟨Quartic4.smul⟩

theorem quad_add_def (f g : Quad4 K) : f + g = Quad4.add f g := rfl
theorem quad_smul_def (c : K) (f : Quad4 K) : c • f = Quad4.smul c f := rfl
theorem quad_mul_def (f g : Quad4 K) : f * g = Quad4.mul f g := rfl
theorem quartic_add_def (F G : Quartic4 K) : F + G = Quartic4.add F G := rfl
theorem quartic_smul_def (c : K) (F : Quartic4 K) : c • F = Quartic4.smul c F := rfl

/-- Evaluation of a quadratic form. -/
def Quad4.ev (f : Quad4 K) (w x y z : K) : K :=
  f.c0 * (w * w) + f.c1 * (x * x) + f.c2 * (y * y) + f.c3 * (z * z) + f.c4 * (w * x) + f.c5 * (w * y) + f.c6 * (w * z) + f.c7 * (x * y) + f.c8 * (x * z) + f.c9 * (y * z)

/-- Evaluation of a quartic form. -/
def Quartic4.ev (F : Quartic4 K) (w x y z : K) : K :=
  F.q4000 * (w * w * w * w) + F.q3100 * (w * w * w * x) + F.q3010 * (w * w * w * y) + F.q3001 * (w * w * w * z) + F.q2200 * (w * w * x * x) + F.q2110 * (w * w * x * y) + F.q2101 * (w * w * x * z) + F.q2020 * (w * w * y * y) + F.q2011 * (w * w * y * z) + F.q2002 * (w * w * z * z) + F.q1300 * (w * x * x * x) + F.q1210 * (w * x * x * y) + F.q1201 * (w * x * x * z) + F.q1120 * (w * x * y * y) + F.q1111 * (w * x * y * z) + F.q1102 * (w * x * z * z) + F.q1030 * (w * y * y * y) + F.q1021 * (w * y * y * z) + F.q1012 * (w * y * z * z) + F.q1003 * (w * z * z * z) + F.q0400 * (x * x * x * x) + F.q0310 * (x * x * x * y) + F.q0301 * (x * x * x * z) + F.q0220 * (x * x * y * y) + F.q0211 * (x * x * y * z) + F.q0202 * (x * x * z * z) + F.q0130 * (x * y * y * y) + F.q0121 * (x * y * y * z) + F.q0112 * (x * y * z * z) + F.q0103 * (x * z * z * z) + F.q0040 * (y * y * y * y) + F.q0031 * (y * y * y * z) + F.q0022 * (y * y * z * z) + F.q0013 * (y * z * z * z) + F.q0004 * (z * z * z * z)

/-- Multiplication of forms is multiplication of values. -/
theorem ev_mul (f g : Quad4 K) (w x y z : K) : (f * g).ev w x y z = f.ev w x y z * g.ev w x y z := by
  dsimp only [quad_mul_def, Quad4.mul, Quad4.ev, Quartic4.ev]
  exact ring_eq [w, x, y, z, f.c0, f.c1, f.c2, f.c3, f.c4, f.c5, f.c6, f.c7, f.c8, f.c9, g.c0, g.c1, g.c2, g.c3, g.c4, g.c5, g.c6, g.c7, g.c8, g.c9]

theorem ev_add (F G : Quartic4 K) (w x y z : K) : (F + G).ev w x y z = F.ev w x y z + G.ev w x y z := by
  dsimp only [quartic_add_def, Quartic4.add, Quartic4.ev]
  exact ring_eq [w, x, y, z, F.q4000, F.q3100, F.q3010, F.q3001, F.q2200, F.q2110, F.q2101, F.q2020, F.q2011, F.q2002, F.q1300, F.q1210, F.q1201, F.q1120, F.q1111, F.q1102, F.q1030, F.q1021, F.q1012, F.q1003, F.q0400, F.q0310, F.q0301, F.q0220, F.q0211, F.q0202, F.q0130, F.q0121, F.q0112, F.q0103, F.q0040, F.q0031, F.q0022, F.q0013, F.q0004, G.q4000, G.q3100, G.q3010, G.q3001, G.q2200, G.q2110, G.q2101, G.q2020, G.q2011, G.q2002, G.q1300, G.q1210, G.q1201, G.q1120, G.q1111, G.q1102, G.q1030, G.q1021, G.q1012, G.q1003, G.q0400, G.q0310, G.q0301, G.q0220, G.q0211, G.q0202, G.q0130, G.q0121, G.q0112, G.q0103, G.q0040, G.q0031, G.q0022, G.q0013, G.q0004]

theorem ev_smul (c : K) (F : Quartic4 K) (w x y z : K) : (c • F).ev w x y z = c * F.ev w x y z := by
  dsimp only [quartic_smul_def, Quartic4.smul, Quartic4.ev]
  exact ring_eq [c, w, x, y, z, F.q4000, F.q3100, F.q3010, F.q3001, F.q2200, F.q2110, F.q2101, F.q2020, F.q2011, F.q2002, F.q1300, F.q1210, F.q1201, F.q1120, F.q1111, F.q1102, F.q1030, F.q1021, F.q1012, F.q1003, F.q0400, F.q0310, F.q0301, F.q0220, F.q0211, F.q0202, F.q0130, F.q0121, F.q0112, F.q0103, F.q0040, F.q0031, F.q0022, F.q0013, F.q0004]

theorem q_add_assoc (F G H : Quartic4 K) : F + G + H = F + (G + H) := by
  refine Quartic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact CSemi.add_assoc _ _ _
theorem q_add_comm (F G : Quartic4 K) : F + G = G + F := by
  refine Quartic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact CSemi.add_comm _ _
theorem q_add_zero (F : Quartic4 K) : F + Quartic4.zero = F := by
  refine Quartic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact add_zero' _
theorem q_zero_add (F : Quartic4 K) : Quartic4.zero + F = F := by
  refine Quartic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact CSemi.zero_add _
theorem q_smul_add (c : K) (F G : Quartic4 K) : c • (F + G) = c • F + c • G := by
  refine Quartic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact CSemi.mul_add _ _ _
theorem q_smul_zero (c : K) : c • (Quartic4.zero : Quartic4 K) = Quartic4.zero := by
  refine Quartic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact mul_zero' _
theorem q_smul_smul (a b : K) (F : Quartic4 K) : a • (b • F) = (a * b) • F := by
  refine Quartic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact (CSemi.mul_assoc _ _ _).symm
theorem q_add_smul (a b : K) (F : Quartic4 K) : (a + b) • F = a • F + b • F := by
  refine Quartic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact add_mul' _ _ _
theorem q_one_smul (F : Quartic4 K) : (1 : K) • F = F := by
  refine Quartic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact CSemi.one_mul _
theorem q_zero_smul (F : Quartic4 K) : (0 : K) • F = Quartic4.zero := by
  refine Quartic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact CSemi.zero_mul _
theorem q_smul_sq (c : K) (f : Quad4 K) : (c • f) * (c • f) = (c * c) • (f * f) := by
  refine Quartic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [quad_mul_def, quad_smul_def, quartic_smul_def, Quad4.mul, Quad4.smul, Quartic4.smul]
     exact ring_eq [c, f.c0, f.c1, f.c2, f.c3, f.c4, f.c5, f.c6, f.c7, f.c8, f.c9])

/-- Weighted sum of squares `Σ_(i<n) a_i f_i^2`. -/
def wsum : Nat → (Nat → K) → (Nat → Quad4 K) → Quartic4 K
  | 0, _, _ => Quartic4.zero
  | n + 1, a, f => a 0 • (f 0 * f 0) + wsum n (fun i => a (i + 1)) (fun i => f (i + 1))

/-- Unweighted sum of squares `Σ_(i<n) f_i^2`. -/
def sqsum : Nat → (Nat → Quad4 K) → Quartic4 K
  | 0, _ => Quartic4.zero
  | n + 1, f => f 0 * f 0 + sqsum n (fun i => f (i + 1))

theorem wsum_one : ∀ (n : Nat) (f : Nat → Quad4 K), wsum n (fun _ => 1) f = sqsum n f
  | 0, _ => rfl
  | n + 1, f => by
    show (1 : K) • (f 0 * f 0) + wsum n (fun _ => 1) (fun i => f (i + 1)) = _
    rw [q_one_smul, wsum_one n]; rfl

theorem sqsum_congr : ∀ (n : Nat) {f g : Nat → Quad4 K}, (∀ i, i < n → f i = g i) → sqsum n f = sqsum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show f 0 * f 0 + sqsum n _ = g 0 * g 0 + _
    rw [h 0 (Nat.succ_pos n), sqsum_congr n (f := fun i => f (i + 1)) (g := fun i => g (i + 1))
      (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

/-- `F` is a sum of `k` squares of quadratic forms over `K`. -/
def IsSqSum (k : Nat) (F : Quartic4 K) : Prop := ∃ f : Nat → Quad4 K, sqsum k f = F
end

/-- `F` is a sum of squares with nonnegative weights. Over a field with square roots this is the
usual notion; over a general ordered field it is the weakest one, so its negation is strongest. -/
def IsSOS [OField K] (F : Quartic4 K) : Prop :=
  ∃ (n : Nat) (a : Nat → K) (f : Nat → Quad4 K), (∀ i, i < n → 0 ≤ a i) ∧ wsum n a f = F

theorem IsSqSum.isSOS [OField K] {k : Nat} {F : Quartic4 K} : IsSqSum k F → IsSOS F
  | ⟨f, h⟩ => ⟨k, fun _ => 1, f, fun _ _ => .inl one_pos, (wsum_one k f).trans h⟩

end ChoiLam
