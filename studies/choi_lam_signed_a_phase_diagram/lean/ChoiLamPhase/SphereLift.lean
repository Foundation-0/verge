import ChoiLamPhase.DualObstruction
/-
Radial corollary: the degree-4 Lasserre bound of `Q_CL` on the unit sphere.

`Lift` models inhomogeneous polynomials of degree at most 4 by their homogeneous parts. A value `γ` is
feasible when `Q_CL - γ = σ + (1 - |v|^2) p` with `σ` a sum of squares of polynomials of degree at
most 2 and `p` any polynomial of degree at most 2. The optimum `-4/117` at `A = B = C = D = 1` is the
radial (Capello / Henrion) case and is attributed as prior work (`N0`), not claimed as new.
-/
universe u
set_option genInjectivity false
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 0

namespace ChoiLam

/-- Linear forms. -/
structure Lin4 (K : Type u) where
  lw : K
  lx : K
  ly : K
  lz : K

/-- Cubic forms; `kabcd` is the coefficient of `w^a x^b y^c z^d`. -/
structure Cubic4 (K : Type u) where
  k3000 : K
  k2100 : K
  k2010 : K
  k2001 : K
  k1200 : K
  k1110 : K
  k1101 : K
  k1020 : K
  k1011 : K
  k1002 : K
  k0300 : K
  k0210 : K
  k0201 : K
  k0120 : K
  k0111 : K
  k0102 : K
  k0030 : K
  k0021 : K
  k0012 : K
  k0003 : K

/-- Polynomials of degree at most 2, by homogeneous parts. -/
structure Lift2 (K : Type u) where
  p2 : Quad4 K
  p1 : Lin4 K
  p0 : K

/-- Polynomials of degree at most 4, by homogeneous parts. -/
structure Lift4 (K : Type u) where
  p4 : Quartic4 K
  p3 : Cubic4 K
  p2 : Quad4 K
  p1 : Lin4 K
  p0 : K

theorem Cubic4.ext {K : Type u} : ∀ {F G : Cubic4 K}, F.k3000 = G.k3000 → F.k2100 = G.k2100 → F.k2010 = G.k2010 → F.k2001 = G.k2001 → F.k1200 = G.k1200 → F.k1110 = G.k1110 → F.k1101 = G.k1101 → F.k1020 = G.k1020 → F.k1011 = G.k1011 → F.k1002 = G.k1002 → F.k0300 = G.k0300 → F.k0210 = G.k0210 → F.k0201 = G.k0201 → F.k0120 = G.k0120 → F.k0111 = G.k0111 → F.k0102 = G.k0102 → F.k0030 = G.k0030 → F.k0021 = G.k0021 → F.k0012 = G.k0012 → F.k0003 = G.k0003 → F = G
  | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl => rfl

section
variable {K : Type u} [CRing K]

/-- Product of linear forms. -/
def Lin4.mul (f g : Lin4 K) : Quad4 K where
  c0 := f.lw * g.lw
  c1 := f.lx * g.lx
  c2 := f.ly * g.ly
  c3 := f.lz * g.lz
  c4 := f.lw * g.lx + f.lx * g.lw
  c5 := f.lw * g.ly + f.ly * g.lw
  c6 := f.lw * g.lz + f.lz * g.lw
  c7 := f.lx * g.ly + f.ly * g.lx
  c8 := f.lx * g.lz + f.lz * g.lx
  c9 := f.ly * g.lz + f.lz * g.ly

/-- Product of a linear and a quadratic form. -/
def Lin4.mulQ (f : Lin4 K) (g : Quad4 K) : Cubic4 K where
  k3000 := f.lw * g.c0
  k2100 := f.lw * g.c4 + f.lx * g.c0
  k2010 := f.lw * g.c5 + f.ly * g.c0
  k2001 := f.lw * g.c6 + f.lz * g.c0
  k1200 := f.lw * g.c1 + f.lx * g.c4
  k1110 := f.lw * g.c7 + f.lx * g.c5 + f.ly * g.c4
  k1101 := f.lw * g.c8 + f.lx * g.c6 + f.lz * g.c4
  k1020 := f.lw * g.c2 + f.ly * g.c5
  k1011 := f.lw * g.c9 + f.ly * g.c6 + f.lz * g.c5
  k1002 := f.lw * g.c3 + f.lz * g.c6
  k0300 := f.lx * g.c1
  k0210 := f.lx * g.c7 + f.ly * g.c1
  k0201 := f.lx * g.c8 + f.lz * g.c1
  k0120 := f.lx * g.c2 + f.ly * g.c7
  k0111 := f.lx * g.c9 + f.ly * g.c8 + f.lz * g.c7
  k0102 := f.lx * g.c3 + f.lz * g.c8
  k0030 := f.ly * g.c2
  k0021 := f.ly * g.c9 + f.lz * g.c2
  k0012 := f.ly * g.c3 + f.lz * g.c9
  k0003 := f.lz * g.c3

/-- Scalar multiple. -/
def Lin4.smul (c : K) (f : Lin4 K) : Lin4 K where
  lw := c * f.lw
  lx := c * f.lx
  ly := c * f.ly
  lz := c * f.lz

/-- Sum. -/
def Lin4.add (f g : Lin4 K) : Lin4 K where
  lw := f.lw + g.lw
  lx := f.lx + g.lx
  ly := f.ly + g.ly
  lz := f.lz + g.lz

/-- Zero. -/
def Lin4.zero  : Lin4 K where
  lw := 0
  lx := 0
  ly := 0
  lz := 0

/-- Scalar multiple. -/
def Cubic4.smul (c : K) (f : Cubic4 K) : Cubic4 K where
  k3000 := c * f.k3000
  k2100 := c * f.k2100
  k2010 := c * f.k2010
  k2001 := c * f.k2001
  k1200 := c * f.k1200
  k1110 := c * f.k1110
  k1101 := c * f.k1101
  k1020 := c * f.k1020
  k1011 := c * f.k1011
  k1002 := c * f.k1002
  k0300 := c * f.k0300
  k0210 := c * f.k0210
  k0201 := c * f.k0201
  k0120 := c * f.k0120
  k0111 := c * f.k0111
  k0102 := c * f.k0102
  k0030 := c * f.k0030
  k0021 := c * f.k0021
  k0012 := c * f.k0012
  k0003 := c * f.k0003

/-- Sum. -/
def Cubic4.add (f g : Cubic4 K) : Cubic4 K where
  k3000 := f.k3000 + g.k3000
  k2100 := f.k2100 + g.k2100
  k2010 := f.k2010 + g.k2010
  k2001 := f.k2001 + g.k2001
  k1200 := f.k1200 + g.k1200
  k1110 := f.k1110 + g.k1110
  k1101 := f.k1101 + g.k1101
  k1020 := f.k1020 + g.k1020
  k1011 := f.k1011 + g.k1011
  k1002 := f.k1002 + g.k1002
  k0300 := f.k0300 + g.k0300
  k0210 := f.k0210 + g.k0210
  k0201 := f.k0201 + g.k0201
  k0120 := f.k0120 + g.k0120
  k0111 := f.k0111 + g.k0111
  k0102 := f.k0102 + g.k0102
  k0030 := f.k0030 + g.k0030
  k0021 := f.k0021 + g.k0021
  k0012 := f.k0012 + g.k0012
  k0003 := f.k0003 + g.k0003

/-- Zero. -/
def Cubic4.zero  : Cubic4 K where
  k3000 := 0
  k2100 := 0
  k2010 := 0
  k2001 := 0
  k1200 := 0
  k1110 := 0
  k1101 := 0
  k1020 := 0
  k1011 := 0
  k1002 := 0
  k0300 := 0
  k0210 := 0
  k0201 := 0
  k0120 := 0
  k0111 := 0
  k0102 := 0
  k0030 := 0
  k0021 := 0
  k0012 := 0
  k0003 := 0

/-- Zero. -/
def Quad4.zero  : Quad4 K where
  c0 := 0
  c1 := 0
  c2 := 0
  c3 := 0
  c4 := 0
  c5 := 0
  c6 := 0
  c7 := 0
  c8 := 0
  c9 := 0

/-- The squared norm `w^2 + x^2 + y^2 + z^2`. -/
def nrm (K : Type u) [CRing K] : Quad4 K := Rgen 1 1 1 1

/-- Sum of lifted polynomials. -/
def Lift4.add (F G : Lift4 K) : Lift4 K :=
  ⟨F.p4 + G.p4, F.p3.add G.p3, F.p2 + G.p2, F.p1.add G.p1, F.p0 + G.p0⟩
/-- Scalar multiple of a lifted polynomial. -/
def Lift4.smul (c : K) (F : Lift4 K) : Lift4 K :=
  ⟨c • F.p4, F.p3.smul c, c • F.p2, F.p1.smul c, c * F.p0⟩
/-- Zero polynomial. -/
def Lift4.zero : Lift4 K := ⟨Quartic4.zero, Cubic4.zero, Quad4.zero, Lin4.zero, 0⟩

/-- Square of a polynomial of degree at most 2. -/
def Lift2.sq (g : Lift2 K) : Lift4 K where
  p4 := g.p2 * g.p2
  p3 := (g.p1.mulQ g.p2).smul 2
  p2 := g.p1.mul g.p1 + (2 * g.p0) • g.p2
  p1 := g.p1.smul (2 * g.p0)
  p0 := g.p0 * g.p0

/-- The multiplier term `(1 - |v|^2) p`. -/
def sphereMul (p : Lift2 K) : Lift4 K where
  p4 := (-1 : K) • (nrm K * p.p2)
  p3 := (p.p1.mulQ (nrm K)).smul (-1)
  p2 := p.p2 + (-p.p0) • nrm K
  p1 := p.p1
  p0 := p.p0

/-- The polynomial `Q_CL - γ`. -/
def shifted (γ : K) : Lift4 K := ⟨QCL, Cubic4.zero, Quad4.zero, Lin4.zero, -γ⟩

/-- Weighted sums of squares of polynomials of degree at most 2. -/
def lsum : Nat → (Nat → K) → (Nat → Lift2 K) → Lift4 K
  | 0, _, _ => Lift4.zero
  | n + 1, a, g => ((g 0).sq.smul (a 0)).add (lsum n (fun i => a (i + 1)) (fun i => g (i + 1)))

/-- Evaluation of linear forms. -/
def Lin4.ev (f : Lin4 K) (w x y z : K) : K := f.lw * w + f.lx * x + f.ly * y + f.lz * z
/-- Evaluation of cubic forms. -/
def Cubic4.ev (f : Cubic4 K) (w x y z : K) : K :=
  f.k3000 * (w * w * w) + f.k2100 * (w * w * x) + f.k2010 * (w * w * y) + f.k2001 * (w * w * z) + f.k1200 * (w * x * x) + f.k1110 * (w * x * y) + f.k1101 * (w * x * z) + f.k1020 * (w * y * y) + f.k1011 * (w * y * z) + f.k1002 * (w * z * z) + f.k0300 * (x * x * x) + f.k0210 * (x * x * y) + f.k0201 * (x * x * z) + f.k0120 * (x * y * y) + f.k0111 * (x * y * z) + f.k0102 * (x * z * z) + f.k0030 * (y * y * y) + f.k0021 * (y * y * z) + f.k0012 * (y * z * z) + f.k0003 * (z * z * z)
/-- Evaluation of polynomials of degree at most 2. -/
def Lift2.ev (g : Lift2 K) (w x y z : K) : K := g.p2.ev w x y z + g.p1.ev w x y z + g.p0
/-- Evaluation of polynomials of degree at most 4. -/
def Lift4.ev (F : Lift4 K) (w x y z : K) : K :=
  F.p4.ev w x y z + F.p3.ev w x y z + F.p2.ev w x y z + F.p1.ev w x y z + F.p0

set_option maxHeartbeats 4000000 in
/-- `Lift2.sq` is the square of the polynomial function. -/
theorem ev_sq (g : Lift2 K) (w x y z : K) : g.sq.ev w x y z = g.ev w x y z * g.ev w x y z := by
  dsimp only [Lift2.sq, sphereMul, Lift2.ev, Lift4.ev, Cubic4.ev, Lin4.ev, Quad4.ev, Quartic4.ev, Lin4.mul, Lin4.mulQ,
    Cubic4.smul, Lin4.smul, nrm, Rgen, quad_mul_def, quad_add_def, quad_smul_def, quartic_smul_def, Quad4.mul,
    Quad4.add, Quad4.smul, Quartic4.smul]
  exact ring_eq [w, x, y, z, g.p2.c0, g.p2.c1, g.p2.c2, g.p2.c3, g.p2.c4, g.p2.c5, g.p2.c6, g.p2.c7, g.p2.c8, g.p2.c9, g.p1.lw, g.p1.lx, g.p1.ly, g.p1.lz, g.p0]

set_option maxHeartbeats 4000000 in
/-- `sphereMul` is multiplication by `1 - |v|^2`. -/
theorem ev_sphereMul (p : Lift2 K) (w x y z : K) : (sphereMul p).ev w x y z =
    (1 - (w * w + x * x + y * y + z * z)) * p.ev w x y z := by
  dsimp only [Lift2.sq, sphereMul, Lift2.ev, Lift4.ev, Cubic4.ev, Lin4.ev, Quad4.ev, Quartic4.ev, Lin4.mul, Lin4.mulQ,
    Cubic4.smul, Lin4.smul, nrm, Rgen, quad_mul_def, quad_add_def, quad_smul_def, quartic_smul_def, Quad4.mul,
    Quad4.add, Quad4.smul, Quartic4.smul]
  exact ring_eq [w, x, y, z, p.p2.c0, p.p2.c1, p.p2.c2, p.p2.c3, p.p2.c4, p.p2.c5, p.p2.c6, p.p2.c7, p.p2.c8, p.p2.c9, p.p1.lw, p.p1.lx, p.p1.ly, p.p1.lz, p.p0]

/-- `shifted γ` is `Q_CL - γ`. -/
theorem ev_shifted (γ w x y z : K) : (shifted γ).ev w x y z = (QCL : Quartic4 K).ev w x y z - γ := by
  dsimp only [shifted, Lift4.ev, Cubic4.ev, Lin4.ev, Quad4.ev, Cubic4.zero, Lin4.zero, Quad4.zero]
  generalize (QCL : Quartic4 K).ev w x y z = q
  exact ring_eq [w, x, y, z, γ, q]

/-- The product of a coordinate and a linear form. -/
def coord (i : Nat) (l : Lin4 K) : Quad4 K := match i with
  | 0 => (⟨1, 0, 0, 0⟩ : Lin4 K).mul l
  | 1 => (⟨0, 1, 0, 0⟩ : Lin4 K).mul l
  | 2 => (⟨0, 0, 1, 0⟩ : Lin4 K).mul l
  | _ + 3 => (⟨0, 0, 0, 1⟩ : Lin4 K).mul l

set_option maxHeartbeats 4000000 in
/-- `|v|^2 l^2` is the sum of the four squares `(v_i l)^2`. -/
theorem nrm_mul_sq (l : Lin4 K) : nrm K * l.mul l =
    coord 0 l * coord 0 l + coord 1 l * coord 1 l + coord 2 l * coord 2 l + coord 3 l * coord 3 l := by
  refine Quartic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [coord, Lin4.mul, nrm, Rgen, quad_mul_def, quartic_add_def, Quad4.mul, Quartic4.add]
     exact ring_eq [l.lw, l.lx, l.ly, l.lz])

set_option maxHeartbeats 4000000 in
/-- Completing the square with the constant term homogenised by `|v|^2`. -/
theorem complete_sq (q : Quad4 K) (c : K) : (q + c • nrm K) * (q + c • nrm K) =
    q * q + (2 * c) • (nrm K * q) + (c * c) • (nrm K * nrm K) := by
  refine Quartic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [nrm, Rgen, quad_mul_def, quad_add_def, quad_smul_def, quartic_add_def, quartic_smul_def,
      Quad4.mul, Quad4.add, Quad4.smul, Quartic4.add, Quartic4.smul]
     exact ring_eq [c, q.c0, q.c1, q.c2, q.c3, q.c4, q.c5, q.c6, q.c7, q.c8, q.c9])

theorem nrm_mul_add (p q : Quad4 K) : nrm K * (p + q) = nrm K * p + nrm K * q := by
  refine Quartic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [nrm, Rgen, quad_mul_def, quad_add_def, quartic_add_def, Quad4.mul, Quad4.add, Quartic4.add]
     exact ring_eq [p.c0, p.c1, p.c2, p.c3, p.c4, p.c5, p.c6, p.c7, p.c8, p.c9, q.c0, q.c1, q.c2, q.c3, q.c4, q.c5, q.c6, q.c7, q.c8, q.c9])

theorem nrm_mul_smul (c : K) (q : Quad4 K) : nrm K * (c • q) = c • (nrm K * q) := by
  refine Quartic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [nrm, Rgen, quad_mul_def, quad_smul_def, quartic_smul_def, Quad4.mul, Quad4.smul, Quartic4.smul]
     exact ring_eq [c, q.c0, q.c1, q.c2, q.c3, q.c4, q.c5, q.c6, q.c7, q.c8, q.c9])

theorem nrm_mul_zero : nrm K * (Quad4.zero : Quad4 K) = Quartic4.zero := by
  refine Quartic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [nrm, Rgen, quad_mul_def, Quad4.mul, Quad4.zero, Quartic4.zero]
     exact ring_eq [])
end

section
variable {K : Type u} [OField K]
open OField

/-- `γ` is feasible for the degree-4 Lasserre relaxation on the unit sphere. -/
def LasserreFeasible (γ : K) : Prop :=
  ∃ (n : Nat) (a : Nat → K) (g : Nat → Lift2 K) (p : Lift2 K), (∀ i, i < n → 0 ≤ a i) ∧
    (lsum n a g).add (sphereMul p) = shifted γ

/-- The homogenised functional `P ↦ Λ(P4 + |v|^2 P2 + |v|^4 P0)`. -/
def LamL (h u1 u2 u3 : K) (F : Lift4 K) : K :=
  Lam h u1 u2 u3 F.p4 + Lam h u1 u2 u3 (nrm K * F.p2) + F.p0 * Lam h u1 u2 u3 (nrm K * nrm K)

theorem LamL_add (h u1 u2 u3 : K) (F G : Lift4 K) :
    LamL h u1 u2 u3 (F.add G) = LamL h u1 u2 u3 F + LamL h u1 u2 u3 G := by
  dsimp only [LamL, Lift4.add]
  rw [Lam_add, nrm_mul_add, Lam_add]
  generalize Lam h u1 u2 u3 (nrm K * nrm K) = r
  generalize Lam h u1 u2 u3 F.p4 = a
  generalize Lam h u1 u2 u3 G.p4 = b
  generalize Lam h u1 u2 u3 (nrm K * F.p2) = c
  generalize Lam h u1 u2 u3 (nrm K * G.p2) = d
  exact ring_eq [r, a, b, c, d, F.p0, G.p0]

theorem LamL_smul (h u1 u2 u3 s : K) (F : Lift4 K) :
    LamL h u1 u2 u3 (F.smul s) = s * LamL h u1 u2 u3 F := by
  dsimp only [LamL, Lift4.smul]
  rw [Lam_smul, nrm_mul_smul, Lam_smul]
  generalize Lam h u1 u2 u3 (nrm K * nrm K) = r
  generalize Lam h u1 u2 u3 F.p4 = a
  generalize Lam h u1 u2 u3 (nrm K * F.p2) = c
  exact ring_eq [r, a, c, s, F.p0]

theorem LamL_zero (h u1 u2 u3 : K) : LamL h u1 u2 u3 Lift4.zero = 0 := by
  dsimp only [LamL, Lift4.zero]
  rw [nrm_mul_zero, Lam_zero]
  exact ring_eq [Lam h u1 u2 u3 (nrm K * nrm K)]

/-- The homogenised functional kills the sphere ideal. -/
theorem LamL_sphere (h u1 u2 u3 : K) (p : Lift2 K) : LamL h u1 u2 u3 (sphereMul p) = 0 := by
  dsimp only [LamL, sphereMul]
  rw [Lam_smul, nrm_mul_add, Lam_add, nrm_mul_smul, Lam_smul]
  exact ring_eq [Lam h u1 u2 u3 (nrm K * nrm K), Lam h u1 u2 u3 (nrm K * p.p2), p.p0]

section
variable {h u1 u2 u3 : K} (hh : 0 < h) (h1 : 0 < u1) (h2 : 0 < u2) (h3 : 0 < u3)
  (hs : u1 + u2 + u3 = 2) (hp : 2 * (u1 * u2 * u3) < h)
include hh h1 h2 h3 hs hp

theorem LamL_sq (g : Lift2 K) : 0 ≤ LamL h u1 u2 u3 g.sq := by
  have psd := dual_psd hh h1 h2 h3 hs hp
  have e : LamL h u1 u2 u3 g.sq = Lam h u1 u2 u3 ((g.p2 + g.p0 • nrm K) * (g.p2 + g.p0 • nrm K)) +
      Lam h u1 u2 u3 (nrm K * g.p1.mul g.p1) := by
    dsimp only [LamL, Lift2.sq]
    rw [complete_sq, nrm_mul_add, nrm_mul_smul, Lam_add, Lam_add, Lam_add, Lam_smul, Lam_smul]
    exact ring_eq [Lam h u1 u2 u3 (nrm K * nrm K), Lam h u1 u2 u3 (nrm K * g.p2), Lam h u1 u2 u3 (g.p2 * g.p2),
      Lam h u1 u2 u3 (nrm K * g.p1.mul g.p1), g.p0]
  rw [e, nrm_mul_sq, Lam_add, Lam_add, Lam_add]
  exact nn_add (psd _) (nn_add (nn_add (nn_add (psd _) (psd _)) (psd _)) (psd _))

theorem LamL_lsum : ∀ (n : Nat) (a : Nat → K) (g : Nat → Lift2 K), (∀ i, i < n → 0 ≤ a i) →
    0 ≤ LamL h u1 u2 u3 (lsum n a g)
  | 0, _, _, _ => .inr (LamL_zero h u1 u2 u3).symm
  | n + 1, a, g, ha => by
    show 0 ≤ LamL h u1 u2 u3 (((g 0).sq.smul (a 0)).add (lsum n (fun i => a (i + 1)) (fun i => g (i + 1))))
    rw [LamL_add, LamL_smul]
    exact nn_add (nn_mul (ha 0 (Nat.succ_pos n)) (LamL_sq hh h1 h2 h3 hs hp (g 0)))
      (LamL_lsum n _ _ (fun i hi => ha (i + 1) (Nat.succ_lt_succ hi)))

/-- Feasibility of `γ` forces `Λ(Q_CL - γ |v|^4) ≥ 0`. -/
theorem feasible_dual {γ : K} (hF : LasserreFeasible γ) :
    0 ≤ Lam h u1 u2 u3 (QCL + (-γ) • (nrm K * nrm K)) := by
  obtain ⟨n, a, g, p, ha, e⟩ := hF
  have h0 := nn_add (LamL_lsum hh h1 h2 h3 hs hp n a g ha) (.inr (LamL_sphere h u1 u2 u3 p).symm)
  rw [← LamL_add, e] at h0
  refine nn_of_eq h0 ?_
  dsimp only [LamL, shifted]
  rw [Lam_add, Lam_smul, nrm_mul_zero, Lam_zero]
  exact ring_eq [Lam h u1 u2 u3 QCL, Lam h u1 u2 u3 (nrm K * nrm K), γ]
end

/-- Homogeneous squares lift to squares with no lower-order part. -/
theorem lsum_lift : ∀ (n : Nat) (a : Nat → K) (f : Nat → Quad4 K),
    lsum n a (fun i => ⟨f i, Lin4.zero, 0⟩) = ⟨wsum n a f, Cubic4.zero, Quad4.zero, Lin4.zero, 0⟩
  | 0, _, _ => rfl
  | n + 1, a, f => by
    show (((⟨f 0, Lin4.zero, 0⟩ : Lift2 K).sq.smul (a 0)).add
      (lsum n (fun i => a (i + 1)) (fun i => ⟨f (i + 1), Lin4.zero, 0⟩))) = _
    rw [lsum_lift n (fun i => a (i + 1)) (fun i => f (i + 1))]
    have e3 : (((((Lin4.zero : Lin4 K).mulQ (f 0)).smul 2).smul (a 0)).add Cubic4.zero : Cubic4 K) = Cubic4.zero := by
      dsimp only [Lin4.mulQ, Lin4.zero, Cubic4.smul, Cubic4.add, Cubic4.zero]
      refine Cubic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact ring_eq [a 0, (f 0).c0, (f 0).c1, (f 0).c2, (f 0).c3, (f 0).c4, (f 0).c5, (f 0).c6, (f 0).c7, (f 0).c8, (f 0).c9]
    have e2 : a 0 • ((Lin4.zero : Lin4 K).mul Lin4.zero + (2 * 0 : K) • f 0) + Quad4.zero = (Quad4.zero : Quad4 K) := by
      refine Quad4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (dsimp only [Lin4.mul, Lin4.zero, Quad4.zero, quad_add_def, quad_smul_def, Quad4.add, Quad4.smul]
         exact ring_eq [a 0, (f 0).c0, (f 0).c1, (f 0).c2, (f 0).c3, (f 0).c4, (f 0).c5, (f 0).c6, (f 0).c7, (f 0).c8, (f 0).c9])
    have e1 : (((Lin4.zero : Lin4 K).smul (2 * 0)).smul (a 0)).add Lin4.zero = (Lin4.zero : Lin4 K) := by
      dsimp only [Lin4.smul, Lin4.add, Lin4.zero]
      have e : a 0 * (2 * 0 * 0) + 0 = (0 : K) := ring_eq [a 0]
      rw [e]
    have e0 : a 0 * (0 * 0) + 0 = (0 : K) := ring_eq [a 0]
    dsimp only [Lift2.sq, Lift4.smul, Lift4.add]
    rw [e3, e2, e1, e0]; rfl

/-- `4/117 > 1/31`. -/
theorem bound_compare : -(4 / 117 : K) < -(1 / 31) := by
  have e1 := mul_inv' (ne_of_pos (lit_pos (K := K) 117 (by decide)))
  have e2 := mul_inv' (ne_of_pos (lit_pos (K := K) 31 (by decide)))
  apply lt_of_sub_pos
  refine pos_of_eq (pos_mul (lit_pos 7 (by decide)) (pos_mul (inv_pos (lit_pos (K := K) 117 (by decide)))
    (inv_pos (lit_pos (K := K) 31 (by decide))))) ?_
  exact stepc (inv 31) e1 (stepc (-(4 * inv 117)) e2 (ring_eq [inv 117, inv 31]))

/-- At `A = B = C = D = 1` the threshold is `eps_* = 4/117`. -/
theorem epsStar_radial : epsStar (1 : K) 3 = 4 / 117 := by
  unfold epsStar
  have e : (3 : K) * 3 * (3 * 3 + 4 * 1) = 117 := ring_eq []
  rw [e]

/-- The degree-4 Lasserre bound of `Q_CL` on the unit sphere is exactly `-4/117`: a value is feasible
if and only if it is at most `-4/117`. -/
theorem lasserre_radial (γ : K) : LasserreFeasible γ ↔ γ ≤ -(4 / 117) := by
  have e33 : (3 : K) = 1 + 1 + 1 := ring_eq []
  have h3p : (0 : K) < 3 := lit_pos 3 (by decide)
  have hA : (0 : K) < 3 * 3 + 4 * 1 := pos_of_eq (lit_pos 13 (by decide)) (ring_eq [])
  have phase := phase_unnormalised (A := (1 : K)) (L := 3) one_pos one_pos one_pos e33 hA
  have e11 : (1 : K) * 1 = 1 := ring_eq []
  rw [e11, epsStar_radial] at phase
  constructor
  · intro hF
    have u0 : (0 : K) < 2 * 1 / 3 := pos_mul (pos_mul two_pos one_pos) (inv_pos h3p)
    have hs := params_sum (K := K) (b := 1) (c := 1) (d := 1) h3p e33
    have ht := t_cond (K := K) (A := 1) h3p hA
    cases lt_or_ge (-(4 / 117)) γ with
    | inr h => exact h
    | inl h =>
      have hp := lt_trans _ _ _ (two_p_lt_one u0 u0 u0 hs)
        (lt_of_sub_pos (pos_of_eq (t1_pos ht) (ring_eq [4 * 1 / (3 * 3)])) : (1 : K) < 4 * 1 / (3 * 3) + 2)
      have h0 := feasible_dual (t2_pos ht) u0 u0 u0 hs hp hF
      have hfam := family_scale (K := K) (A := 1) (b := 1) (c := 1) (d := 1) (L := 3) h3p (-γ)
      rw [e11] at hfam
      have hfam : QCL + (-γ) • (nrm K * nrm K) = _ := hfam
      rw [hfam] at h0
      refine (dual_negative (t2_pos ht) u0 u0 u0 hs ?_ h0).elim
      -- `eps' < 1/(4(t+1))`
      have hsc := epsStar_scale (K := K) (A := 1) h3p hA
      rw [epsStar_radial] at hsc
      have hM : (0 : K) < 3 * 3 / 4 * (3 * 3 / 4) :=
        pos_mul (pos_mul (pos_mul h3p h3p) (inv_pos four_pos)) (pos_mul (pos_mul h3p h3p) (inv_pos four_pos))
      have hq := four_t1_pos ht
      have hv := mul_inv' (ne_of_pos hq)
      have ht1 := t1_pos ht
      rw [div_def' 1] at hsc
      generalize (3 : K) * 3 / 4 * (3 * 3 / 4) = M at *
      generalize (4 : K) * 1 / (3 * 3) = t at *
      generalize inv (4 * (t + 1)) = v at *
      generalize (4 : K) / 117 = E at *
      have hd : 0 < γ + E := pos_of_eq (sub_pos h) (ring_eq [γ, E])
      refine pos_of_eq (pos_mul ht1 (pos_mul hq (pos_mul hd hM))) ?_
      exact stepc (-(4 * ((t + 1) * (t + 1)))) hsc (stepc (-(t + 1)) hv (ring_eq [γ, M, t, v, E]))
  · intro h
    have he : 4 / 117 ≤ -γ := by
      apply le_of_sub_nonneg
      generalize (4 : K) / 117 = E at *
      exact nn_of_eq (sub_nonneg h) (ring_eq [γ, E])
    obtain ⟨n, a, f, ha, hF⟩ := (phase (-γ)).2 he
    refine ⟨n, a, fun i => ⟨f i, Lin4.zero, 0⟩, ⟨(-γ) • nrm K, Lin4.zero, -γ⟩, ha, ?_⟩
    rw [lsum_lift, hF]
    have c4 : (QCL + (-γ) • (Rgen (1 : K) 1 1 1 * Rgen (1 : K) 1 1 1)) + (-1 : K) • (nrm K * ((-γ) • nrm K)) = QCL := by
      rw [nrm_mul_smul, q_smul_smul, q_add_assoc]
      show QCL + ((-γ) • (nrm K * nrm K) + (-1 * -γ) • (nrm K * nrm K)) = QCL
      rw [← q_add_smul]
      have e : -γ + -1 * -γ = 0 := ring_eq [γ]
      rw [e, q_zero_smul, q_add_zero]
    have c3 : (Cubic4.zero : Cubic4 K).add (((Lin4.zero : Lin4 K).mulQ (nrm K)).smul (-1)) = Cubic4.zero := by
      dsimp only [Lin4.mulQ, Lin4.zero, Cubic4.smul, Cubic4.add, Cubic4.zero, nrm, Rgen]
      refine Cubic4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact ring_eq []
    have c2 : (Quad4.zero : Quad4 K) + ((-γ) • nrm K + (- -γ) • nrm K) = Quad4.zero := by
      refine Quad4.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (dsimp only [Quad4.zero, nrm, Rgen, quad_add_def, quad_smul_def, Quad4.add, Quad4.smul]
         exact ring_eq [γ])
    have c1 : (Lin4.zero : Lin4 K).add Lin4.zero = Lin4.zero := by
      dsimp only [Lin4.add, Lin4.zero]
      have e : (0 : K) + 0 = 0 := ring_eq []
      rw [e]
    have c0 : 0 + -γ = -γ := ring_eq [γ]
    dsimp only [Lift4.add, sphereMul, shifted]
    rw [c4, c3, c2, c1, c0]

/-- The relaxation value lies strictly below `-1/31`. -/
theorem lasserre_below (γ : K) (h : LasserreFeasible γ) : γ < -(1 / 31) :=
  lt_of_le_of_lt ((lasserre_radial γ).1 h) bound_compare
end

end ChoiLam
