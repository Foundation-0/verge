import Lean
import BlochSupercell
import VerifyAxioms

/-!
Structural kernel audit (standalone `import Lean` metaprogram; its `CoreM`/`ST.Ref` harness sits
outside the choice-free proof library `BlochSupercell` + `VerifyAxioms`).

* `Z1BSpec.*` restates every headline theorem; each statement is compared with the library
  theorem by exact expression equality (binder names modulo hygiene marks, binder infos, universe
  parameters; metadata payloads ignored when both wrappers are present).
* `Z1BAlg.*` and `Z1BDefs.*` restate the algebraic classes and core definitions; every generated
  constant is compared with its library counterpart by exact type equality, and `.defnInfo`
  constants are additionally compared by value equality (unfolding shared pattern-matching
  auxiliaries with blanked internal binder names; generated theorem proof bodies are skipped).
* All constants of all `BlochSupercell` modules are swept for their dependencies.
-/

universe u

namespace Z1BAlg

class CSemi (K : Type u) extends Add K, Mul K where
  nat : Nat → K
  add_assoc : ∀ a b c : K, a + b + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  mul_assoc : ∀ a b c : K, a * b * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_add : ∀ a b c : K, a * (b + c) = a * b + a * c
  zero_add : ∀ a : K, nat 0 + a = a
  zero_mul : ∀ a : K, nat 0 * a = nat 0
  one_mul : ∀ a : K, nat 1 * a = a
  nat_succ : ∀ n : Nat, nat (n + 1) = nat n + nat 1

class CRing (K : Type u) extends CSemi K, Neg K, Sub K where
  add_neg : ∀ a : K, a + -a = nat 0
  sub_eq : ∀ a b : K, a - b = a + -b

instance (priority := low) instOfNatCSemi {K : Type u} [CSemi K] (n : Nat) : OfNat K n :=
  ⟨CSemi.nat n⟩

def npow {K : Type u} [CSemi K] (a : K) : Nat → K
  | 0 => CSemi.nat 1
  | n + 1 => npow a n * a

instance (priority := low) instPowCSemi {K : Type u} [CSemi K] : HPow K Nat K := ⟨npow⟩

class ORing (K : Type u) extends CRing K, LE K, LT K where
  lt_irrefl : ∀ a : K, ¬ a < a
  lt_trans : ∀ {a b c : K}, a < b → b < c → a < c
  lt_tri : ∀ a b : K, a < b ∨ a = b ∨ b < a
  le_iff : ∀ {a b : K}, a ≤ b ↔ (a < b ∨ a = b)
  add_lt_add_left : ∀ {a b : K} (c : K), a < b → c + a < c + b
  mul_pos : ∀ {a b : K}, nat 0 < a → nat 0 < b → nat 0 < a * b
  zero_lt_one : (nat 0 : K) < nat 1

class OField (K : Type u) extends ORing K, Inv K where
  mul_inv : ∀ a : K, a ≠ nat 0 → a * a⁻¹ = nat 1

class NoSqrt5 (R : Type u) [CRing R] : Prop where
  eq_zero : ∀ x y : R, x * x = 5 * (y * y) → y = 0

structure PhiExt (R : Type u) where
  re : R
  im : R

abbrev ZPhi := PhiExt Int

abbrev QSqrt5 := PhiExt Rat

end Z1BAlg

namespace Z1BDefs
open BlochSupercell BlochSupercell.CSemi BlochSupercell.CRing BlochSupercell.ORing

def mkQ (n : Int) (d : Nat) (h : 0 < d) : Rat where
  num := n / (Nat.gcd n.natAbs d : Int)
  den := d / Nat.gcd n.natAbs d
  den_nz := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ h))
  reduced := by
    have e : (n / (Nat.gcd n.natAbs d : Int)).natAbs = n.natAbs / Nat.gcd n.natAbs d := by
      have hg : 0 < Nat.gcd n.natAbs d := Nat.gcd_pos_of_pos_right _ h
      have h1 : (Nat.gcd n.natAbs d : Int) * (n / (Nat.gcd n.natAbs d : Int)) = n :=
        Int.mul_ediv_cancel' (Int.ofNat_dvd_left.2 (Nat.gcd_dvd_left _ _))
      have h1 := congrArg Int.natAbs h1
      rw [Int.natAbs_mul] at h1
      have h1 : Nat.gcd n.natAbs d * (n / (Nat.gcd n.natAbs d : Int)).natAbs = n.natAbs := h1
      exact (Nat.div_eq_of_eq_mul_right hg h1.symm).symm
    show Nat.gcd _ _ = 1
    rw [e]; exact Nat.gcd_div_gcd_div_gcd_of_pos_right h

def ratAdd (a b : Rat) : Rat :=
  mkQ (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
    (Nat.mul_pos (Nat.pos_of_ne_zero a.den_nz) (Nat.pos_of_ne_zero b.den_nz))

def ratMul (a b : Rat) : Rat :=
  mkQ (a.num * b.num) (a.den * b.den)
    (Nat.mul_pos (Nat.pos_of_ne_zero a.den_nz) (Nat.pos_of_ne_zero b.den_nz))

def ratInv (a : Rat) : Rat :=
  match a.num with
  | .ofNat 0 => mkQ 0 1 Nat.one_pos
  | .ofNat (k + 1) => mkQ (a.den : Int) (k + 1) (Nat.succ_pos k)
  | .negSucc k => mkQ (-(a.den : Int)) (k + 1) (Nat.succ_pos k)

def ratNat (n : Nat) : Rat := mkQ n 1 Nat.one_pos

section
variable {R : Type u} [ORing R]
def PosXY (X Y : R) : Prop := (0 < X ∧ 5 * (Y * Y) < X * X) ∨ (0 < Y ∧ X * X < 5 * (Y * Y))
def PhiExt.Pos (a : PhiExt R) : Prop := PosXY (2 * a.re + a.im) a.im
def PhiExt.phi : PhiExt R := ⟨0, 1⟩
end

section
variable {K : Type u} [CRing K]
def chebT : Nat → K → K
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x
end

section
variable {K : Type u} [CRing K]
def meanZeroFrom (j : Nat) : List K → K → K
  | [], _ => 0
  | c :: cs, t => c * chebT j t + meanZeroFrom (j + 1) cs t
end

section
variable {K : Type u} [CRing K]
def meanZeroEval (c : List K) (t : K) : K := meanZeroFrom 1 c t
end

section
variable {K : Type u} [CRing K]
def cosPolyEval (c : List K) (t : K) : K := 1 + meanZeroEval c t
end

section
variable {K : Type u} [CRing K]
def polyEval : List K → K → K
  | [], _ => 0
  | c :: cs, t => c + t * polyEval cs t
end

section
variable {K : Type u} [CRing K]
def quotAux (r : K) : List K → List K
  | [] => []
  | c :: cs => polyEval (c :: cs) r :: quotAux r cs
end

section
variable {K : Type u} [CRing K]
def synthDiv (r : K) (a : List K) : List K := quotAux r a.tail
end

section
variable {K : Type u} [CRing K]
def sumN : Nat → (Nat → K) → K
  | 0, _ => 0
  | n + 1, f => sumN n f + f n
end

section
variable {K : Type u} [CRing K]
def prodN : Nat → (Nat → K) → K
  | 0, _ => 1
  | n + 1, f => prodN n f * f n
end

section
variable {K : Type u} [CRing K]
def Distinct (n : Nat) (x : Nat → K) : Prop := ∀ i j, i < j → j < n → x i ≠ x j
end

section
variable {K : Type u} [CRing K]
def IsPoly (n : Nat) (f : K → K) : Prop := ∃ a : List K, a.length ≤ n ∧ ∀ t, f t = polyEval a t
end

section
variable {K : Type u} [CRing K]
def polyAdd : List K → List K → List K
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: polyAdd as bs
end

section
variable {K : Type u} [CRing K]
def polySmul (c : K) : List K → List K
  | [] => []
  | a :: as => (c * a) :: polySmul c as
end

section
variable {K : Type u} [OField K]
def lagrangeFactor (x : Nat → K) (i : Nat) (t : K) (k : Nat) : K :=
  if k = i then 1 else (t - x k) * (x i - x k)⁻¹
end

section
variable {K : Type u} [OField K]
def lagrangeL (n : Nat) (x : Nat → K) (i : Nat) (t : K) : K := prodN n (lagrangeFactor x i t)
end

section
variable {K : Type u} [OField K]
def lagrangeBoundW (n : Nat) (W : Nat → Nat → K) (M : K) : K :=
  M * sumN n (fun i => prodN n (fun k => if k = i then 1 else 2 * W i k))
end

section
variable {K : Type u} [OField K]
def lagrangeBound (n : Nat) (x : Nat → K) (M : K) : K :=
  lagrangeBoundW n (fun i k => 1 + (x i - x k)⁻¹ * (x i - x k)⁻¹) M
end

section
variable {K : Type u} [CRing K]
def rot (c s : K) : Nat → K × K
  | 0 => (1, 0)
  | k + 1 => (c * (rot c s k).1 - s * (rot c s k).2, s * (rot c s k).1 + c * (rot c s k).2)
end

section
variable {K : Type u} [CRing K]
def cosO (c s : K) (k : Nat) : K := (rot c s k).1
end

section
variable {K : Type u} [CRing K]
def sinO (c s : K) (k : Nat) : K := (rot c s k).2
end

section
variable {K : Type u} [CRing K]
structure CosSinOrbit (m : Nat) (c s : K) : Prop where
  circle : c ^ 2 + s ^ 2 = 1
  close_cos : cosO c s m = 1
  close_sin : sinO c s m = 0
end

section
variable {K : Type u} [CRing K]
structure ChebOrbit (m : Nat) (c : K) : Prop where
  close : chebT m c = 1
  next : chebT (m + 1) c = c
end

section
variable {K : Type u} [ORing K]
def Primitive (m : Nat) (c : K) : Prop := ∀ j, 1 ≤ j → j < m → chebT j c ≠ 1
end

def foldedGrid (m : Nat) : List (Nat × Nat) := (List.range (m / 2 + 1)).map (fun r => (r, m))

def angEq (p q : Nat × Nat) : Bool := p.1 * q.2 == q.1 * p.2

def gridUnion (l l' : List (Nat × Nat)) : List (Nat × Nat) :=
  l ++ l'.filter (fun q => !(l.any (angEq q)))

def ratAngle (r m : Nat) : Rat := if h : 0 < m then mkQ (r : Int) m h else ratNat 0

section
variable {K : Type u} [ORing K]
structure CosMap (φ : Rat → K) : Prop where
  anti : ∀ x y : Rat, ratAngle 0 1 ≤ x → x < y → y ≤ ratAngle 1 2 → φ y < φ x
  zero : φ (ratAngle 0 1) = 1
  half : φ (ratAngle 1 2) = -1
end

section
variable {K : Type u} [ORing K]
structure ScreenPeriod (φ : Rat → K) (m : Nat) (c : K) : Prop where
  orbit : ChebOrbit m c
  node : ∀ r, r ≤ m / 2 → φ (ratAngle r m) = chebT r c
end

section
variable {K : Type u} [ORing K]
def Passes (φ : Rat → K) (m : Nat) (f : K → K) : Prop :=
  ∀ r, r ≤ m / 2 → 0 ≤ f (φ (ratAngle r m))
end

section
variable {K : Type u} [ORing K]
def twoNodes (φ : Rat → K) (a b : Nat) (i : Nat) : K :=
  φ (ratAngle (((gridUnion (foldedGrid a) (foldedGrid b))[i]?).getD (0, 1)).1
    (((gridUnion (foldedGrid a) (foldedGrid b))[i]?).getD (0, 1)).2)
end

section
variable {K : Type u} [CRing K]
def coefList (f : Nat → K) (j : Nat) : Nat → List K
  | 0 => []
  | n + 1 => f j :: coefList f (j + 1) n
end

section
variable {K : Type u} [CRing K]
def unitCoef (n : Nat) : List K := coefList (fun i => if i = n then 1 else 0) 1 n
end

section
variable {K : Type u} [CRing K]
def diffCoef (d e : Nat) : List K := polyAdd (unitCoef d) (polySmul (-1) (unitCoef e))
end

section
variable {K : Type u} [CRing K]
def fareyKernel (P : Nat) (c s t : K) : K :=
  -(sumN (P - 1) (fun k => sinO c s (k + 1) * chebT (k + 1) t))
end

section
variable {K : Type u} [CRing K]
def fareyCoef (P : Nat) (c s : K) : List K := coefList (fun k => -(sinO c s k)) 1 (P - 1)
end

section
variable {K : Type u} [OField K]
structure CosModel (φ : Rat → K) (c s : Nat → K) : Prop where
  cosMap : CosMap φ
  orbit : ∀ m, 1 ≤ m → CosSinOrbit m (c m) (s m)
  node : ∀ m, 1 ≤ m → ∀ r, r ≤ m / 2 → φ (ratAngle r m) = cosO (c m) (s m) r
  sin_pos : ∀ m, 3 ≤ m → 0 < s m
end

section
variable {K : Type u} [OField K]
def FiniteDepth (φ : Rat → K) (S : Nat → Prop) (d : Nat) : Prop :=
  ∃ B : K, ∀ p : List K, p.length ≤ d → (∀ m, S m → Passes φ m (cosPolyEval p)) →
    ∀ t, -1 ≤ t → t ≤ 1 → -B ≤ cosPolyEval p t
end

section
variable {K : Type u} [CRing K]
def quad (c1 c2 t : K) : K := 1 + c1 * t + c2 * (2 * t ^ 2 - 1)
end

section
variable {K : Type u} [ORing K]
def IsWorstDepth (d : Nat) (S : List K) (D : K) : Prop :=
  (∀ c : List K, c.length ≤ d → (∀ x, x ∈ S → 0 ≤ cosPolyEval c x) →
    ∀ t, -1 ≤ t → t ≤ 1 → -D ≤ cosPolyEval c t) ∧
  ∃ (c : List K) (t : K), c.length ≤ d ∧ (∀ x, x ∈ S → 0 ≤ cosPolyEval c x) ∧
    -1 ≤ t ∧ t ≤ 1 ∧ cosPolyEval c t = -D
end

section
variable {K : Type u} [OField K]
def vergeK (t : K) : K := (t - 3 * 5⁻¹) ^ 2 - 50⁻¹
end

section
variable {K : Type u} [OField K]
def vergeCoef : List K := [-(10 * 7⁻¹), 25 * 42⁻¹]
end

section
variable {K : Type u} [CRing K]
def cubic (c1 c2 c3 t : K) : K := 1 + c1 * t + c2 * (2 * t ^ 2 - 1) + c3 * (4 * t ^ 3 - 3 * t)
end

section
variable {K : Type u} [CRing K]
def bern3 (b0 b1 b2 b3 u w : K) : K :=
  b0 * w ^ 3 + 3 * b1 * (u * w ^ 2) + 3 * b2 * (u ^ 2 * w) + b3 * u ^ 3
end

section
variable {K : Type u} [CRing K]
def p_star_15 (g t : K) : K := 2 * (2 * g * t - 1) * (t ^ 2 - 1)
end

section
variable {K : Type u} [CRing K]
def p_star_45 (g t : K) : K := 2 * g ^ 2 * t * (1 - t) * (2 * t + g)
end

section
variable {K : Type u} [ORing K]
def BernNonneg (b0 b1 b2 b3 : K) : Prop := 0 ≤ b0 ∧ 0 ≤ b1 ∧ 0 ≤ b2 ∧ 0 ≤ b3
end

section
variable {K : Type u} [ORing K]
def IsScreenDepth (φ : Rat → K) (S : Nat → Prop) (d : Nat) (D : K) : Prop :=
  (∀ c : List K, c.length ≤ d → (∀ m, S m → Passes φ m (cosPolyEval c)) →
    ∀ t, -1 ≤ t → t ≤ 1 → -D ≤ cosPolyEval c t) ∧
  ∃ (c : List K) (t : K), c.length ≤ d ∧ (∀ m, S m → Passes φ m (cosPolyEval c)) ∧
    -1 ≤ t ∧ t ≤ 1 ∧ cosPolyEval c t = -D
end

section
variable {K : Type u} [OField K]
def quinticCos (x : K) : K :=
  64⁻¹ * (101 * (1 - 4 * x) - 46 * (1 - 4 * x) ^ 3 + 9 * (1 - 4 * x) ^ 5)
end

def halfQ5 : QSqrt5 := (2 : QSqrt5)⁻¹

def phiQ5 : QSqrt5 := PhiExt.phi

end Z1BDefs

namespace Z1BSpec
open BlochSupercell BlochSupercell.CSemi BlochSupercell.CRing BlochSupercell.ORing

theorem Spec_chebT_two {K : Type u} [CRing K] (x : K) :
    chebT 2 x = 2 * (x * x) - 1 :=
  BlochSupercell.chebT_two x

theorem Spec_chebT_three {K : Type u} [CRing K] (x : K) :
    chebT 3 x = 4 * (x * (x * x)) - 3 * x :=
  BlochSupercell.chebT_three x

theorem Spec_synthDiv_spec {K : Type u} [CRing K] (r t : K) (a : List K) :
    polyEval a t - polyEval a r = (t - r) * polyEval (synthDiv r a) t :=
  BlochSupercell.synthDiv_spec r t a

theorem Spec_isPoly_vanish {K : Type u} [ORing K] {d : Nat} {f : K → K} (hf : IsPoly (d + 1) f) {x : Nat → K} (hd : Distinct (d + 1) x) (h0 : ∀ i, i < d + 1 → f (x i) = 0) (t : K) :
    f t = 0 :=
  BlochSupercell.isPoly_vanish hf hd h0 t

theorem Spec_lagrange_identity {K : Type u} [OField K] {d : Nat} {f : K → K} (hf : IsPoly (d + 1) f) {x : Nat → K} (hd : Distinct (d + 1) x) (t : K) :
    f t = sumN (d + 1) (fun i => f (x i) * lagrangeL (d + 1) x i t) :=
  BlochSupercell.lagrange_identity hf hd t

theorem Spec_lagrangeL_abs_le {K : Type u} [OField K] {n : Nat} {x : Nat → K} {W : Nat → Nat → K} {i : Nat} {t : K} (hx : ∀ k, k < n → -1 ≤ x k ∧ x k ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1) (hW : ∀ k, k < n → k ≠ i → -(W i k) ≤ (x i - x k)⁻¹ ∧ (x i - x k)⁻¹ ≤ W i k) :
    -(prodN n (fun k => if k = i then 1 else 2 * W i k)) ≤ lagrangeL n x i t ∧
      lagrangeL n x i t ≤ prodN n (fun k => if k = i then 1 else 2 * W i k) :=
  BlochSupercell.lagrangeL_abs_le hx ht hW

theorem Spec_lagrange_lower_boundW {K : Type u} [OField K] {d : Nat} {f : K → K} (hf : IsPoly (d + 1) f) {x : Nat → K} (hd : Distinct (d + 1) x) (hx : ∀ k, k < d + 1 → -1 ≤ x k ∧ x k ≤ 1) {W : Nat → Nat → K} (hW : ∀ i k, i < d + 1 → k < d + 1 → k ≠ i → -(W i k) ≤ (x i - x k)⁻¹ ∧ (x i - x k)⁻¹ ≤ W i k) {M : K} (hM : ∀ k, k < d + 1 → 0 ≤ f (x k) ∧ f (x k) ≤ M) {t : K} (ht : -1 ≤ t ∧ t ≤ 1) :
    -(lagrangeBoundW (d + 1) W M) ≤ f t :=
  BlochSupercell.lagrange_lower_boundW hf hd hx hW hM ht

theorem Spec_lagrange_lower_bound {K : Type u} [OField K] {d : Nat} {f : K → K} (hf : IsPoly (d + 1) f) {x : Nat → K} (hd : Distinct (d + 1) x) (hx : ∀ k, k < d + 1 → -1 ≤ x k ∧ x k ≤ 1) {M : K} (hM : ∀ k, k < d + 1 → 0 ≤ f (x k) ∧ f (x k) ≤ M) {t : K} (ht : -1 ≤ t ∧ t ≤ 1) :
    -(lagrangeBound (d + 1) x M) ≤ f t :=
  BlochSupercell.lagrange_lower_bound hf hd hx hM ht

theorem Spec_cosO_eq_chebT {K : Type u} [CRing K] {c s : K} (h : c ^ 2 + s ^ 2 = 1) :
    ∀ k,
    cosO c s k = chebT k c ∧ cosO c s (k + 1) = chebT (k + 1) c :=
  BlochSupercell.cosO_eq_chebT h

theorem Spec_cosO_prod {K : Type u} [CRing K] {c s : K} (h : c ^ 2 + s ^ 2 = 1) {k r : Nat} (hr : r ≤ k) :
    cosO c s (k + r) + cosO c s (k - r) = 2 * cosO c s k * cosO c s r :=
  BlochSupercell.cosO_prod h hr

theorem Spec_chebT_comp {K : Type u} [CRing K] (x : K) (r : Nat) :
    ∀ j : Nat,
    chebT j (chebT r x) = chebT (j * r) x ∧ chebT (j + 1) (chebT r x) = chebT ((j + 1) * r) x :=
  BlochSupercell.chebT_comp x r

theorem Spec_cheb_quad_telescope {K : Type u} [ORing K] {m : Nat} {c : K} (h : ChebOrbit m c) (j : Nat) :
    (1 - chebT j c) * sumN m (fun r => chebT j (chebT r c)) = 0 :=
  BlochSupercell.cheb_quad_telescope h j

theorem Spec_cheb_quad_exact {K : Type u} [ORing K] {m : Nat} {c s : K} (h : CosSinOrbit m c s) (hp : ∀ j, 1 ≤ j → j < m → cosO c s j ≠ 1) {j : Nat} (h1 : 1 ≤ j) (h2 : j < m) :
    sumN m (fun r => chebT j (cosO c s r)) = 0 :=
  BlochSupercell.cheb_quad_exact h hp h1 h2

theorem Spec_mean_one_quadrature {K : Type u} [ORing K] {m : Nat} {c s : K} (h : CosSinOrbit m c s) (hp : ∀ j, 1 ≤ j → j < m → cosO c s j ≠ 1) {a : List K} (ha : a.length < m) :
    sumN m (fun r => cosPolyEval a (cosO c s r)) = nat m :=
  BlochSupercell.mean_one_quadrature h hp ha

theorem Spec_mean_zero_quadrature {K : Type u} [ORing K] {m : Nat} {c s : K} (h : CosSinOrbit m c s) (hp : ∀ j, 1 ≤ j → j < m → cosO c s j ≠ 1) {a : List K} (ha : a.length < m) :
    sumN m (fun r => meanZeroEval a (cosO c s r)) = 0 :=
  BlochSupercell.mean_zero_quadrature h hp ha

theorem Spec_mean_zero_nonneg_vanish {K : Type u} [ORing K] {m : Nat} {c s : K} (h : CosSinOrbit m c s) (hp : ∀ j, 1 ≤ j → j < m → cosO c s j ≠ 1) {a : List K} (ha : a.length < m) (h0 : ∀ r, r < m → 0 ≤ meanZeroEval a (cosO c s r)) :
    ∀ r, r < m → meanZeroEval a (cosO c s r) = 0 :=
  BlochSupercell.mean_zero_nonneg_vanish h hp ha h0

theorem Spec_single_period_node_count (m : Nat) :
    (foldedGrid m).length = m / 2 + 1 :=
  BlochSupercell.single_period_node_count m

theorem Spec_folded_angle_coincide {a b : Nat} (ha : 1 ≤ a) {r t : Nat} :
    (r ≤ a / 2 ∧ t ≤ b / 2 ∧ r * b = t * a) ↔
      ∃ k, k ≤ Nat.gcd a b / 2 ∧ r = a / Nat.gcd a b * k ∧ t = b / Nat.gcd a b * k :=
  BlochSupercell.folded_angle_coincide ha

theorem Spec_two_period_node_count {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (gridUnion (foldedGrid a) (foldedGrid b)).length = a / 2 + b / 2 - Nat.gcd a b / 2 + 1 :=
  BlochSupercell.two_period_node_count ha hb

theorem Spec_adjacent_pair_node_count {P : Nat} (hP : 2 ≤ P) :
    (gridUnion (foldedGrid (P - 1)) (foldedGrid P)).length = P :=
  BlochSupercell.adjacent_pair_node_count hP

theorem Spec_gridUnion_distinct {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (gridUnion (foldedGrid a) (foldedGrid b)).Pairwise (fun p q => p.1 * q.2 ≠ q.1 * p.2) :=
  BlochSupercell.gridUnion_distinct ha hb

theorem Spec_ScreenPeriod_of_cosSin {K : Type u} [ORing K] {φ : Rat → K} {m : Nat} {c s : K} (h : CosSinOrbit m c s) (hn : ∀ r, r ≤ m / 2 → φ (ratAngle r m) = cosO c s r) :
    ScreenPeriod φ m c :=
  BlochSupercell.ScreenPeriod.of_cosSin h hn

theorem Spec_twoNodes_spec {K : Type u} (φ : Rat → K) {a b i : Nat} (hi : i < (gridUnion (foldedGrid a) (foldedGrid b)).length) :
    ∃ r m, (m = a ∨ m = b) ∧ r ≤ m / 2 ∧ twoNodes φ a b i = φ (ratAngle r m) :=
  BlochSupercell.twoNodes_spec φ hi

theorem Spec_twoNodes_distinct {K : Type u} [ORing K] {φ : Rat → K} (hφ : CosMap φ) {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Distinct (gridUnion (foldedGrid a) (foldedGrid b)).length (twoNodes φ a b) :=
  BlochSupercell.twoNodes_distinct hφ ha hb

theorem Spec_two_period_supercritical_no_ray {K : Type u} [ORing K] {φ : Rat → K} (hφ : CosMap φ) {d a b : Nat} {ca cb : K} (hA : ScreenPeriod φ a ca) (hB : ScreenPeriod φ b cb) (hda : d < a) (hdb : d < b) (hcount : d ≤ a / 2 + b / 2 - Nat.gcd a b / 2) {h : List K} (hh : h.length ≤ d) (pa : Passes φ a (meanZeroEval h)) (pb : Passes φ b (meanZeroEval h)) (t : K) :
    meanZeroEval h t = 0 :=
  BlochSupercell.two_period_supercritical_no_ray hφ hA hB hda hdb hcount hh pa pb t

theorem Spec_adjacent_supercritical_no_ray {K : Type u} [ORing K] {φ : Rat → K} (hφ : CosMap φ) {d P : Nat} {c c' : K} (hA : ScreenPeriod φ (P - 1) c) (hB : ScreenPeriod φ P c') (hP : d + 2 ≤ P) {h : List K} (hh : h.length ≤ d) (pa : Passes φ (P - 1) (meanZeroEval h)) (pb : Passes φ P (meanZeroEval h)) (t : K) :
    meanZeroEval h t = 0 :=
  BlochSupercell.adjacent_supercritical_no_ray hφ hA hB hP hh pa pb t

theorem Spec_single_supercritical_no_ray {K : Type u} [ORing K] {φ : Rat → K} (hφ : CosMap φ) {d P : Nat} {c : K} (hP1 : 1 ≤ P) (hA : ScreenPeriod φ P c) (hP : 2 * d ≤ P) {h : List K} (hh : h.length ≤ d) (pa : Passes φ P (meanZeroEval h)) (t : K) :
    meanZeroEval h t = 0 :=
  BlochSupercell.single_supercritical_no_ray hφ hP1 hA hP hh pa t

theorem Spec_two_period_supercritical_finite_bound {K : Type u} [OField K] {φ : Rat → K} (hφ : CosMap φ) {d a b : Nat} {ca cb : K} (hA : ScreenPeriod φ a ca) (hB : ScreenPeriod φ b cb) (hda : d < a) (hdb : d < b) (hcount : d ≤ a / 2 + b / 2 - Nat.gcd a b / 2) {p : List K} (hp : p.length ≤ d) (pa : Passes φ a (cosPolyEval p)) (pb : Passes φ b (cosPolyEval p)) {t : K} (ht : -1 ≤ t ∧ t ≤ 1) :
    -(lagrangeBound (d + 1) (twoNodes φ a b) (nat (Nat.max a b))) ≤ cosPolyEval p t :=
  BlochSupercell.two_period_supercritical_finite_bound hφ hA hB hda hdb hcount hp pa pb ht

theorem Spec_adjacent_supercritical_finite_bound {K : Type u} [OField K] {φ : Rat → K} (hφ : CosMap φ) {d P : Nat} {c c' : K} (hA : ScreenPeriod φ (P - 1) c) (hB : ScreenPeriod φ P c') (hP : d + 2 ≤ P) {p : List K} (hp : p.length ≤ d) (pa : Passes φ (P - 1) (cosPolyEval p)) (pb : Passes φ P (cosPolyEval p)) {t : K} (ht : -1 ≤ t ∧ t ≤ 1) :
    -(lagrangeBound (d + 1) (twoNodes φ (P - 1) P) (nat P)) ≤ cosPolyEval p t :=
  BlochSupercell.adjacent_supercritical_finite_bound hφ hA hB hP hp pa pb ht

theorem Spec_single_supercritical_finite_bound {K : Type u} [OField K] {φ : Rat → K} (hφ : CosMap φ) {d P : Nat} {c : K} (hP1 : 1 ≤ P) (hA : ScreenPeriod φ P c) (hP : 2 * d ≤ P) {p : List K} (hp : p.length ≤ d) (pa : Passes φ P (cosPolyEval p)) {t : K} (ht : -1 ≤ t ∧ t ≤ 1) :
    -(lagrangeBound (d + 1) (twoNodes φ P P) (nat P)) ≤ cosPolyEval p t :=
  BlochSupercell.single_supercritical_finite_bound hφ hP1 hA hP hp pa ht

theorem Spec_deg1_exact_zero_depth {K : Type u} [ORing K] {c : List K} (hc : c.length ≤ 1) (h1 : 0 ≤ cosPolyEval c 1) (h2 : 0 ≤ cosPolyEval c (-1)) {t : K} (ht : -1 ≤ t ∧ t ≤ 1) :
    0 ≤ cosPolyEval c t :=
  BlochSupercell.deg1_exact_zero_depth hc h1 h2 ht

theorem Spec_deg1_zero_attained {K : Type u} [ORing K] :
    cosPolyEval [(1 : K)] 1 = 2 ∧ cosPolyEval [(1 : K)] (-1) = 0 :=
  BlochSupercell.deg1_zero_attained

theorem Spec_deg1_single_period3_counterexample {K : Type u} [ORing K] {h : K} (hh : 2 * h = 1) :
    cosPolyEval [(2 : K)] 1 = 3 ∧ cosPolyEval [(2 : K)] (-h) = 0 ∧ cosPolyEval [(2 : K)] (-1) = -1 :=
  BlochSupercell.deg1_single_period3_counterexample hh

theorem Spec_single_subcritical_small_P {K : Type u} [ORing K] {P : Nat} {c s : K} (h : CosSinOrbit P c s) (r : Nat) :
    chebT P (cosO c s r) = 1 :=
  BlochSupercell.single_subcritical_small_P h r

theorem Spec_single_subcritical_half_step {K : Type u} [ORing K] {P : Nat} {c' s' : K} (h : c' ^ 2 + s' ^ 2 = 1) (hh : cosO c' s' P = -1) (l : K) :
    chebT P c' = -1 ∧ 1 + l * chebT P c' = 1 - l :=
  BlochSupercell.single_subcritical_half_step h hh l

theorem Spec_single_subcritical_mid_P {K : Type u} [ORing K] {P d : Nat} {c s : K} (h : CosSinOrbit P c s) (hd : d ≤ P) (r : Nat) :
    chebT d (cosO c s r) - chebT (P - d) (cosO c s r) = 0 :=
  BlochSupercell.single_subcritical_mid_P h hd r

theorem Spec_single_subcritical_mid_P_ray {K : Type u} [ORing K] {P d : Nat} {c s : K} (h : CosSinOrbit P c s) (hd1 : 1 ≤ d) (hd : d < P) (r : Nat) (l : K) :
    cosPolyEval (polySmul l (diffCoef d (P - d))) (cosO c s r) = 1 :=
  BlochSupercell.single_subcritical_mid_P_ray h hd1 hd r l

theorem Spec_fareyCoef_eval {K : Type u} [CRing K] (P : Nat) (c s t : K) :
    meanZeroEval (fareyCoef P c s) t = fareyKernel P c s t :=
  BlochSupercell.fareyCoef_eval P c s t

theorem Spec_fareyKernel_identity {K : Type u} [CRing K] {P : Nat} (hP : 1 ≤ P) {c s : K} (h : CosSinOrbit P c s) (t : K) :
    2 * (c - t) * fareyKernel P c s t = s * (1 - chebT P t) :=
  BlochSupercell.fareyKernel_identity hP h t

theorem Spec_farey_smallest_nonzero_node {P m r : Nat} (_h1 : 1 ≤ m) (h2 : m ≤ P) (h3 : 1 ≤ r) (_h4 : r ≤ m / 2) :
    m ≤ r * P :=
  BlochSupercell.farey_smallest_nonzero_node _h1 h2 h3 _h4

theorem Spec_fareyKernel_nonneg_on_screen {K : Type u} [ORing K] {P : Nat} (hP : 1 ≤ P) {c s : K} (h : CosSinOrbit P c s) (hs : 0 < s) (hc : c ≠ 1) :
    fareyKernel P c s 1 = 0 ∧
      ∀ t, -1 ≤ t → t ≤ 1 → t ≤ c → 0 ≤ fareyKernel P c s t :=
  BlochSupercell.fareyKernel_nonneg_on_screen hP h hs hc

theorem Spec_fareyKernel_neg_on_arc {K : Type u} [ORing K] {P : Nat} (hP : 1 ≤ P) {c s : K} (h : CosSinOrbit P c s) (hs : 0 < s) {t : K} (h1 : c < t) (h2 : chebT P t < 1) :
    fareyKernel P c s t < 0 :=
  BlochSupercell.fareyKernel_neg_on_arc hP h hs h1 h2

theorem Spec_farey_screen_passes {K : Type u} [ORing K] {φ : Rat → K} (hφ : CosMap φ) {P : Nat} (hP : 3 ≤ P) {c s : K} (h : CosSinOrbit P c s) (hs : 0 < s) (hn : φ (ratAngle 1 P) = c) {m : Nat} (h1 : 1 ≤ m) (h2 : m ≤ P) :
    Passes φ m (fareyKernel P c s) :=
  BlochSupercell.farey_screen_passes hφ hP h hs hn h1 h2

theorem Spec_chebT_range {K : Type u} [ORing K] {t : K} (ht : -1 ≤ t ∧ t ≤ 1) (n : Nat) :
    -1 ≤ chebT n t ∧ chebT n t ≤ 1 :=
  BlochSupercell.chebT_range ht n

theorem Spec_witness_P1 {K : Type u} [ORing K] :
    chebT 1 (1 : K) = 1 ∧ chebT 1 (-1 : K) = -1 :=
  BlochSupercell.witness_P1

theorem Spec_witness_P2 {K : Type u} [ORing K] :
    chebT 2 (1 : K) = 1 ∧ chebT 2 (-1 : K) = 1 ∧ chebT 2 (0 : K) = -1 :=
  BlochSupercell.witness_P2

theorem Spec_witness_P3 {K : Type u} [ORing K] {h q : K} (hh : 2 * h = 1) (hq : 4 * q = 1) :
    (∀ t : K, chebT 2 t - chebT 1 t = 2 * t ^ 2 - t - 1) ∧
    chebT 2 (1 : K) - chebT 1 1 = 0 ∧ chebT 2 (-1 : K) - chebT 1 (-1) = 2 ∧
    chebT 2 (-h) - chebT 1 (-h) = 0 ∧ 8 * (chebT 2 q - chebT 1 q) = -9 :=
  BlochSupercell.witness_P3 hh hq

theorem Spec_witness_P4 {K : Type u} [ORing K] {h : K} (hh : 2 * h = 1) :
    (∀ t : K, chebT 3 t - chebT 1 t = 4 * t ^ 3 - 4 * t) ∧
    chebT 3 (1 : K) - chebT 1 1 = 0 ∧ chebT 3 (-1 : K) - chebT 1 (-1) = 0 ∧
    chebT 3 (0 : K) - chebT 1 0 = 0 ∧ 2 * (chebT 3 (-h) - chebT 1 (-h)) = 3 ∧
    2 * (chebT 3 h - chebT 1 h) = -3 :=
  BlochSupercell.witness_P4 hh

theorem Spec_infinite_depth_of_ray {K : Type u} [OField K] {φ : Rat → K} {S : Nat → Prop} {d : Nat} {h : List K} (hd : h.length ≤ d) (hS : ∀ m, S m → Passes φ m (meanZeroEval h)) {t : K} (h1 : -1 ≤ t) (h2 : t ≤ 1) (hneg : meanZeroEval h t < 0) (M : K) :
    ∃ p : List K, p.length ≤ d ∧ (∀ m, S m → Passes φ m (cosPolyEval p)) ∧
      ∃ t, -1 ≤ t ∧ t ≤ 1 ∧ cosPolyEval p t < -M :=
  BlochSupercell.infinite_depth_of_ray hd hS h1 h2 hneg M

theorem Spec_single_threshold_iff {K : Type u} [OField K] {φ : Rat → K} {c s : Nat → K} (M : CosModel φ c s) {d P : Nat} (hd : 2 ≤ d) (hP : 1 ≤ P) :
    FiniteDepth φ (fun m => m = P) d ↔ 2 * d ≤ P :=
  BlochSupercell.single_threshold_iff M hd hP

theorem Spec_adjacent_threshold_iff {K : Type u} [OField K] {φ : Rat → K} {c s : Nat → K} (M : CosModel φ c s) {d P : Nat} (hd : 2 ≤ d) (hP : 2 ≤ P) :
    FiniteDepth φ (fun m => m = P - 1 ∨ m = P) d ↔ d + 2 ≤ P :=
  BlochSupercell.adjacent_threshold_iff M hd hP

theorem Spec_cumulative_threshold_iff {K : Type u} [OField K] {φ : Rat → K} {c s : Nat → K} (M : CosModel φ c s) {d P : Nat} (hd : 2 ≤ d) (hP : 1 ≤ P) :
    FiniteDepth φ (fun m => 1 ≤ m ∧ m ≤ P) d ↔ d + 2 ≤ P :=
  BlochSupercell.cumulative_threshold_iff M hd hP

theorem Spec_cumulative_subcritical_infinite {K : Type u} [OField K] {φ : Rat → K} {c s : Nat → K} (M : CosModel φ c s) {d P : Nat} (hd : 2 ≤ d) (hP : 1 ≤ P) (h : P ≤ d + 1) :
    ¬ FiniteDepth φ (fun m => 1 ≤ m ∧ m ≤ P) d :=
  BlochSupercell.cumulative_subcritical_infinite M hd hP h

theorem Spec_quad_eq_cosPolyEval {K : Type u} [CRing K] (c1 c2 t : K) :
    cosPolyEval [c1, c2] t = quad c1 c2 t :=
  BlochSupercell.quad_eq_cosPolyEval c1 c2 t

theorem Spec_deg2_gap_dual_identity {K : Type u} [CRing K] (c1 c2 a b t : K) :
    (b - a) * (2 * a * b + 1) * quad c1 c2 t + 2 * (b - a) * (b - t) * (t - a)
      = (b - t) * (2 * b * t + 1) * quad c1 c2 a + (t - a) * (2 * a * t + 1) * quad c1 c2 b :=
  BlochSupercell.deg2_gap_dual_identity c1 c2 a b t

theorem Spec_deg2_gap_lower_bound {K : Type u} [ORing K] {c1 c2 a b t : K} (hlt : a < b) (h1 : a ≤ t) (h2 : t ≤ b) (hab : 0 ≤ a * b) (pa : 0 ≤ quad c1 c2 a) (pb : 0 ≤ quad c1 c2 b) :
    0 ≤ 2 * (2 * a * b + 1) * quad c1 c2 t + (b - a) ^ 2 :=
  BlochSupercell.deg2_gap_lower_bound hlt h1 h2 hab pa pb

theorem Spec_deg2_gap_depth {K : Type u} [ORing K] {c1 c2 a b t D : K} (hlt : a < b) (hab : 0 ≤ a * b) (h1 : a ≤ t) (h2 : t ≤ b) (hD : (b - a) ^ 2 ≤ 2 * (2 * a * b + 1) * D) (pa : 0 ≤ quad c1 c2 a) (pb : 0 ≤ quad c1 c2 b) :
    -D ≤ quad c1 c2 t :=
  BlochSupercell.deg2_gap_depth hlt hab h1 h2 hD pa pb

theorem Spec_deg2_gap_attained {K : Type u} [ORing K] {a b w : K} (hlt : a < b) (hpos : 0 < 2 * a * b + 1) (hw : w * (2 * a * b + 1) = 1) :
    (∀ t, quad (-(2 * w * (a + b))) w t = 2 * w * (t - a) * (t - b)) ∧
    (∀ x, x ≤ a ∨ b ≤ x → 0 ≤ quad (-(2 * w * (a + b))) w x) ∧
    (∀ m, 2 * m = a + b →
      2 * (2 * a * b + 1) * quad (-(2 * w * (a + b))) w m = -((b - a) ^ 2)) :=
  BlochSupercell.deg2_gap_attained hlt hpos hw

theorem Spec_deg2_gap_attained_cleared {K : Type u} [CRing K] (a b t : K) :
    (2 * a * b + 1) * 1 + (-(2 * (a + b))) * t + 1 * (2 * t ^ 2 - 1) = 2 * (t - a) * (t - b) :=
  BlochSupercell.deg2_gap_attained_cleared a b t

theorem Spec_deg2_P4_upper {K : Type u} [ORing K] {h : K} (hh : 2 * h = 1) {c : List K} (hc : c.length ≤ 2) (hS : ∀ x, x ∈ [1, 0, (-1)] → 0 ≤ cosPolyEval c x) {t : K} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    -(h) ≤ cosPolyEval c t :=
  BlochSupercell.deg2_P4_upper hh hc hS h1 h2

theorem Spec_deg2_P4_attained {K : Type u} [ORing K] {h : K} (hh : 2 * h = 1) :
    (∀ t : K, cosPolyEval [-2, 1] t = 2 * t * (t - 1)) ∧
    (∀ x, x ∈ [1, 0, -1, -h] → 0 ≤ cosPolyEval [-2, 1] x) ∧ cosPolyEval [-2, 1] h = -h :=
  BlochSupercell.deg2_P4_attained hh

theorem Spec_deg2_P4_depth {K : Type u} [ORing K] {h : K} (hh : 2 * h = 1) :
    IsWorstDepth 2 [1, 0, -1, -h] h ∧ IsWorstDepth 2 [1, 0, -1] h :=
  BlochSupercell.deg2_P4_depth hh

theorem Spec_deg2_P6_upper {K : Type u} [ORing K] {h : K} (hh : 2 * h = 1) {c : List K} (hc : c.length ≤ 2) (hS : ∀ x, x ∈ [1, 0, (-1), (-h), h] → 0 ≤ cosPolyEval c x) {t : K} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    -(h ^ 3) ≤ cosPolyEval c t :=
  BlochSupercell.deg2_P6_upper hh hc hS h1 h2

theorem Spec_deg2_P6_attained {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    (∀ t : K, cosPolyEval [1, 1] t = 2 * t * (t + h)) ∧
    (∀ x, x ∈ [1, 0, -1, -h, h, (g - 1) * h, -(g * h)] → 0 ≤ cosPolyEval [1, 1] x) ∧
    cosPolyEval [1, 1] (-(h * h)) = -(h ^ 3) :=
  BlochSupercell.deg2_P6_attained hg h0 hh

theorem Spec_deg2_P6_depth {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    IsWorstDepth 2 [1, 0, -1, -h, h, (g - 1) * h, -(g * h)] (h ^ 3) :=
  BlochSupercell.deg2_P6_depth hg h0 hh

theorem Spec_deg2_P5_cum_upper {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {c : List K} (hc : c.length ≤ 2) (hS : ∀ x, x ∈ [1, 0, (-1), (-h), ((g - 1) * h), (-(g * h))] → 0 ≤ cosPolyEval c x) {t : K} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    -(5 * (2 * g - 3) * h ^ 3) ≤ cosPolyEval c t :=
  BlochSupercell.deg2_P5_cum_upper hg h0 hh hc hS h1 h2

theorem Spec_deg2_P5_cum_attained {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    (∀ x, x ∈ [1, 0, (-1), (-h), ((g - 1) * h), (-(g * h))] → 0 ≤ cosPolyEval [-g, g - 1] x) ∧
    cosPolyEval [-g, g - 1] ((1 + g) * h ^ 2) = -(5 * (2 * g - 3) * h ^ 3) :=
  BlochSupercell.deg2_P5_cum_attained hg h0 hh

theorem Spec_deg2_P5_cum_depth {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    IsWorstDepth 2 [1, 0, -1, -h, (g - 1) * h, -(g * h)] (5 * (2 * g - 3) * h ^ 3) :=
  BlochSupercell.deg2_P5_cum_depth hg h0 hh

theorem Spec_deg2_P5_adj_upper {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {c : List K} (hc : c.length ≤ 2) (hS : ∀ x, x ∈ [1, 0, (-1), ((g - 1) * h), (-(g * h))] → 0 ≤ cosPolyEval c x) {t : K} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    -(g ^ 2 * h ^ 3) ≤ cosPolyEval c t :=
  BlochSupercell.deg2_P5_adj_upper hg h0 hh hc hS h1 h2

theorem Spec_deg2_P5_adj_attained {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    (∀ x, x ∈ [1, 0, (-1), ((g - 1) * h), (-(g * h))] → 0 ≤ cosPolyEval [g, 1] x) ∧
    cosPolyEval [g, 1] (-(g * h ^ 2)) = -(g ^ 2 * h ^ 3) :=
  BlochSupercell.deg2_P5_adj_attained hg h0 hh

theorem Spec_deg2_P5_adj_depth {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    IsWorstDepth 2 [1, 0, -1, (g - 1) * h, -(g * h)] (g ^ 2 * h ^ 3) :=
  BlochSupercell.deg2_P5_adj_depth hg h0 hh

theorem Spec_deg2_P5_separation {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    5 * (2 * g - 3) * h ^ 3 < g ^ 2 * h ^ 3 :=
  BlochSupercell.deg2_P5_separation hg h0 hh

theorem Spec_verge_cleared {K : Type u} [OField K] (t : K) :
    42 * cosPolyEval vergeCoef t = 50 * t ^ 2 - 60 * t + 17 :=
  BlochSupercell.verge_cleared t

theorem Spec_verge_mean {K : Type u} [OField K] (t : K) :
    vergeK t = 21 * 25⁻¹ + meanZeroEval [-(6 * 5⁻¹), 2⁻¹] t ∧
    vergeK t = 21 * 25⁻¹ * cosPolyEval vergeCoef t :=
  BlochSupercell.verge_mean t

theorem Spec_verge_curve_passes_1_to_5 {K : Type u} [OField K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    ∀ x, x ∈ [1, 0, -1, -h, (g - 1) * h, -(g * h)] → 0 ≤ cosPolyEval vergeCoef x :=
  BlochSupercell.verge_curve_passes_1_to_5 hg h0 hh

theorem Spec_verge_curve_buckles_at_6 {K : Type u} [OField K] {h : K} (hh : 2 * h = 1) :
    84 * cosPolyEval vergeCoef h = -1 ∧ cosPolyEval vergeCoef h < 0 :=
  BlochSupercell.verge_curve_buckles_at_6 hh

theorem Spec_verge_curve_within_envelope {K : Type u} [OField K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    (∀ t : K, -(42⁻¹) ≤ cosPolyEval vergeCoef t) ∧
    cosPolyEval vergeCoef (3 * 5⁻¹) = -((42 : K)⁻¹) ∧ 42⁻¹ < 5 * (2 * g - 3) * h ^ 3 :=
  BlochSupercell.verge_curve_within_envelope hg h0 hh

theorem Spec_cubic_eq_cosPolyEval {K : Type u} [CRing K] (c1 c2 c3 t : K) :
    cosPolyEval [c1, c2, c3] t = cubic c1 c2 c3 t :=
  BlochSupercell.cubic_eq_cosPolyEval c1 c2 c3 t

theorem Spec_p_star_15_eq_cubic {K : Type u} [CRing K] (g t : K) :
    cubic (-g) (-1) g t = p_star_15 g t :=
  BlochSupercell.p_star_15_eq_cubic g t

theorem Spec_p_star_45_eq_cubic {K : Type u} [CRing K] {g : K} (hg : g * g = g + 1) (t : K) :
    cubic (g - 1) 1 (-(g ^ 2)) t = p_star_45 g t :=
  BlochSupercell.p_star_45_eq_cubic hg t

theorem Spec_deg3_15_gap1_dual {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (hh : 2 * h = 1) (c1 c2 c3 t : K) :
    60 * cubic c1 c2 c3 t + bern3 0 (40 * g) (30 * g + 10) 0 (2 * t + 2) (-g - 2 * t) =
        bern3 (480 * g + 300) (285 * g + 170) (125 * g + 75) 0 (2 * t + 2) (-g - 2 * t) * (cubic c1 c2 c3 (-1)) +
        bern3 0 (112 * g + 64) (188 * g + 116) (240 * g + 150) (2 * t + 2) (-g - 2 * t) * (2 * cubic c1 c2 c3 (-(g * h))) +
        bern3 0 (11 * g + 2) (9 * g + 3) 0 (2 * t + 2) (-g - 2 * t) * (cubic c1 c2 c3 1) :=
  BlochSupercell.deg3_15_gap1_dual hg hh c1 c2 c3 t

theorem Spec_deg3_15_gap1_coeffs {K : Type u} [ORing K] {g : K} (h0 : 0 < g) :
    BernNonneg (K := K) (480 * g + 300) (285 * g + 170) (125 * g + 75) 0 ∧
    BernNonneg (K := K) 0 (112 * g + 64) (188 * g + 116) (240 * g + 150) ∧
    BernNonneg (K := K) 0 (11 * g + 2) (9 * g + 3) 0 :=
  BlochSupercell.deg3_15_gap1_coeffs h0

theorem Spec_deg3_15_gap1_half {K : Type u} [ORing K] {g : K} (hg : g * g = g + 1) (h0 : 0 < g) (t : K) :
    60 - 2 * (bern3 0 (40 * g) (30 * g + 10) 0 (2 * t + 2) (-g - 2 * t)) =
        bern3 (480 * g + 300) (400 * g + 300) (420 * g + 280) (480 * g + 300) (2 * t + 2) (-g - 2 * t) ∧
    BernNonneg (K := K) (480 * g + 300) (400 * g + 300) (420 * g + 280) (480 * g + 300) :=
  BlochSupercell.deg3_15_gap1_half hg h0 t

theorem Spec_deg3_15_gap1 {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {c1 c2 c3 t : K} (p1 : 0 ≤ cubic c1 c2 c3 (-1)) (p2 : 0 ≤ cubic c1 c2 c3 (-(g * h))) (p3 : 0 ≤ cubic c1 c2 c3 1) (k1 : (-1) ≤ t) (k2 : t ≤ (-(g * h))) :
    0 ≤ 2 * cubic c1 c2 c3 t + 1 :=
  BlochSupercell.deg3_15_gap1 hg h0 hh p1 p2 p3 k1 k2

theorem Spec_deg3_15_gap2_dual {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (hh : 2 * h = 1) (c1 c2 c3 t : K) :
    90 * cubic c1 c2 c3 t + bern3 0 (45 * g + 15) (45 * g) 0 (2 * t + g) (-1 - 2 * t) =
        bern3 (90 * g + 45) (57 * g + 24) (27 * g + 9) 0 (2 * t + g) (-1 - 2 * t) * (2 * cubic c1 c2 c3 (-(g * h))) +
        bern3 0 (50 * g + 25) (80 * g + 35) (90 * g + 45) (2 * t + g) (-1 - 2 * t) * (2 * cubic c1 c2 c3 (-h)) +
        bern3 0 (11 * g + 7) (11 * g + 2) 0 (2 * t + g) (-1 - 2 * t) * (cubic c1 c2 c3 1) :=
  BlochSupercell.deg3_15_gap2_dual hg hh c1 c2 c3 t

theorem Spec_deg3_15_gap2_coeffs {K : Type u} [ORing K] {g : K} (h0 : 0 < g) :
    BernNonneg (K := K) (90 * g + 45) (57 * g + 24) (27 * g + 9) 0 ∧
    BernNonneg (K := K) 0 (50 * g + 25) (80 * g + 35) (90 * g + 45) ∧
    BernNonneg (K := K) 0 (11 * g + 7) (11 * g + 2) 0 :=
  BlochSupercell.deg3_15_gap2_coeffs h0

theorem Spec_deg3_15_gap2_half {K : Type u} [ORing K] {g : K} (hg : g * g = g + 1) (h0 : 0 < g) (t : K) :
    90 - 2 * (bern3 0 (45 * g + 15) (45 * g) 0 (2 * t + g) (-1 - 2 * t)) =
        bern3 (180 * g + 90) (90 * g + 60) (90 * g + 90) (180 * g + 90) (2 * t + g) (-1 - 2 * t) ∧
    BernNonneg (K := K) (180 * g + 90) (90 * g + 60) (90 * g + 90) (180 * g + 90) :=
  BlochSupercell.deg3_15_gap2_half hg h0 t

theorem Spec_deg3_15_gap2 {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {c1 c2 c3 t : K} (p1 : 0 ≤ cubic c1 c2 c3 (-(g * h))) (p2 : 0 ≤ cubic c1 c2 c3 (-h)) (p3 : 0 ≤ cubic c1 c2 c3 1) (k1 : (-(g * h)) ≤ t) (k2 : t ≤ (-h)) :
    0 ≤ 2 * cubic c1 c2 c3 t + 1 :=
  BlochSupercell.deg3_15_gap2 hg h0 hh p1 p2 p3 k1 k2

theorem Spec_deg3_15_gap3_dual {K : Type u} [ORing K] {h : K} (hh : 2 * h = 1) (c1 c2 c3 t : K) :
    18 * cubic c1 c2 c3 t + bern3 0 9 6 0 (2 * t + 1) (-(2 * t)) =
        bern3 9 8 4 0 (2 * t + 1) (-(2 * t)) * (2 * cubic c1 c2 c3 (-h)) +
        bern3 0 9 15 18 (2 * t + 1) (-(2 * t)) * (cubic c1 c2 c3 0) +
        bern3 0 2 1 0 (2 * t + 1) (-(2 * t)) * (cubic c1 c2 c3 1) :=
  BlochSupercell.deg3_15_gap3_dual hh c1 c2 c3 t

theorem Spec_deg3_15_gap3_coeffs {K : Type u} [ORing K] :
    BernNonneg (K := K) 9 8 4 0 ∧
    BernNonneg (K := K) 0 9 15 18 ∧
    BernNonneg (K := K) 0 2 1 0 :=
  BlochSupercell.deg3_15_gap3_coeffs

theorem Spec_deg3_15_gap3_half {K : Type u} [ORing K] (t : K) :
    18 - 2 * (bern3 0 9 6 0 (2 * t + 1) (-(2 * t))) =
        bern3 18 0 6 18 (2 * t + 1) (-(2 * t)) ∧
    BernNonneg (K := K) 18 0 6 18 :=
  BlochSupercell.deg3_15_gap3_half t

theorem Spec_deg3_15_gap3 {K : Type u} [ORing K] {h : K} (hh : 2 * h = 1) {c1 c2 c3 t : K} (p1 : 0 ≤ cubic c1 c2 c3 (-h)) (p2 : 0 ≤ cubic c1 c2 c3 0) (p3 : 0 ≤ cubic c1 c2 c3 1) (k1 : (-h) ≤ t) (k2 : t ≤ 0) :
    0 ≤ 2 * cubic c1 c2 c3 t + 1 :=
  BlochSupercell.deg3_15_gap3 hh p1 p2 p3 k1 k2

theorem Spec_deg3_15_gap4_dual {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (hh : 2 * h = 1) (c1 c2 c3 t : K) :
    30 * cubic c1 c2 c3 t + bern3 0 (6 * g + 2) (7 * g + 4) 0 (2 * t) (g - 1 - 2 * t) =
        bern3 0 (3 - 1 * g) (6 - 2 * g) 0 (2 * t) (g - 1 - 2 * t) * (cubic c1 c2 c3 (-1)) +
        bern3 (60 * g + 30) (43 * g + 21) (21 * g + 12) 0 (2 * t) (g - 1 - 2 * t) * (cubic c1 c2 c3 0) +
        bern3 0 (12 * g + 4) (24 * g + 8) (30 * g + 15) (2 * t) (g - 1 - 2 * t) * (2 * cubic c1 c2 c3 ((g - 1) * h)) :=
  BlochSupercell.deg3_15_gap4_dual hg hh c1 c2 c3 t

theorem Spec_deg3_15_gap4_coeffs {K : Type u} [ORing K] {g : K} (hg : g * g = g + 1) (h0 : 0 < g) :
    BernNonneg (K := K) 0 (3 - 1 * g) (6 - 2 * g) 0 ∧
    BernNonneg (K := K) (60 * g + 30) (43 * g + 21) (21 * g + 12) 0 ∧
    BernNonneg (K := K) 0 (12 * g + 4) (24 * g + 8) (30 * g + 15) :=
  BlochSupercell.deg3_15_gap4_coeffs hg h0

theorem Spec_deg3_15_gap4_half {K : Type u} [ORing K] {g : K} (hg : g * g = g + 1) (h0 : 0 < g) (t : K) :
    30 - 2 * (bern3 0 (6 * g + 2) (7 * g + 4) 0 (2 * t) (g - 1 - 2 * t)) =
        bern3 (60 * g + 30) (48 * g + 26) (46 * g + 22) (60 * g + 30) (2 * t) (g - 1 - 2 * t) ∧
    BernNonneg (K := K) (60 * g + 30) (48 * g + 26) (46 * g + 22) (60 * g + 30) :=
  BlochSupercell.deg3_15_gap4_half hg h0 t

theorem Spec_deg3_15_gap4 {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {c1 c2 c3 t : K} (p1 : 0 ≤ cubic c1 c2 c3 (-1)) (p2 : 0 ≤ cubic c1 c2 c3 0) (p3 : 0 ≤ cubic c1 c2 c3 ((g - 1) * h)) (k1 : 0 ≤ t) (k2 : t ≤ ((g - 1) * h)) :
    0 ≤ 2 * cubic c1 c2 c3 t + 1 :=
  BlochSupercell.deg3_15_gap4 hg h0 hh p1 p2 p3 k1 k2

theorem Spec_deg3_15_dominant_dual {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (hh : 2 * h = 1) (c1 c2 c3 t : K) :
    300 * (cubic c1 c2 c3 t - p_star_15 g t) =
        bern3 0 (25 * g) (25 * g + 25) 0 (2 * t - (g - 1)) (2 - 2 * t) * (cubic c1 c2 c3 (-1)) +
        bern3 (24 * g + 18) (36 * g + 32) (48 * g + 16) 0 (2 * t - (g - 1)) (2 - 2 * t) * (2 * cubic c1 c2 c3 ((g - 1) * h)) +
        bern3 0 (21 * g + 12) (47 * g + 19) (48 * g + 36) (2 * t - (g - 1)) (2 - 2 * t) * (cubic c1 c2 c3 1) :=
  BlochSupercell.deg3_15_dominant_dual hg hh c1 c2 c3 t

theorem Spec_deg3_15_dominant_coeffs {K : Type u} [ORing K] {g : K} (h0 : 0 < g) :
    BernNonneg (K := K) 0 (25 * g) (25 * g + 25) 0 ∧
    BernNonneg (K := K) (24 * g + 18) (36 * g + 32) (48 * g + 16) 0 ∧
    BernNonneg (K := K) 0 (21 * g + 12) (47 * g + 19) (48 * g + 36) :=
  BlochSupercell.deg3_15_dominant_coeffs h0

theorem Spec_deg3_15_dominant_pointwise {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {c1 c2 c3 t : K} (p1 : 0 ≤ cubic c1 c2 c3 (-1)) (p2 : 0 ≤ cubic c1 c2 c3 ((g - 1) * h)) (p3 : 0 ≤ cubic c1 c2 c3 1) (k1 : ((g - 1) * h) ≤ t) (k2 : t ≤ 1) :
    p_star_15 g t ≤ cubic c1 c2 c3 t :=
  BlochSupercell.deg3_15_dominant_pointwise hg h0 hh p1 p2 p3 k1 k2

theorem Spec_deg3_45_dominant_dual {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (hh : 2 * h = 1) (c1 c2 c3 t : K) :
    30 * (cubic c1 c2 c3 t - p_star_45 g t) =
        bern3 (30 * g - 45) (24 * g - 32) (12 * g - 16) 0 (2 * t + g) (-(2 * t)) * (2 * cubic c1 c2 c3 (-(g * h))) +
        bern3 0 (25 * g - 25) (45 * g - 60) (60 * g - 90) (2 * t + g) (-(2 * t)) * (cubic c1 c2 c3 0) +
        bern3 0 (2 * g + 4) (1 * g + 2) 0 (2 * t + g) (-(2 * t)) * (cubic c1 c2 c3 1) :=
  BlochSupercell.deg3_45_dominant_dual hg hh c1 c2 c3 t

theorem Spec_deg3_45_dominant_coeffs {K : Type u} [ORing K] {g : K} (hg : g * g = g + 1) (h0 : 0 < g) :
    BernNonneg (K := K) (30 * g - 45) (24 * g - 32) (12 * g - 16) 0 ∧
    BernNonneg (K := K) 0 (25 * g - 25) (45 * g - 60) (60 * g - 90) ∧
    BernNonneg (K := K) 0 (2 * g + 4) (1 * g + 2) 0 :=
  BlochSupercell.deg3_45_dominant_coeffs hg h0

theorem Spec_deg3_45_dominant_pointwise {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {c1 c2 c3 t : K} (p1 : 0 ≤ cubic c1 c2 c3 (-(g * h))) (p2 : 0 ≤ cubic c1 c2 c3 0) (p3 : 0 ≤ cubic c1 c2 c3 1) (k1 : (-(g * h)) ≤ t) (k2 : t ≤ 0) :
    p_star_45 g t ≤ cubic c1 c2 c3 t :=
  BlochSupercell.deg3_45_dominant_pointwise hg h0 hh p1 p2 p3 k1 k2

theorem Spec_deg3_15_extremal_feasible {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    (∀ t : K, cosPolyEval [-g, -1, g] t = p_star_15 g t) ∧
    ∀ x, x ∈ [1, 0, -1, -h, (g - 1) * h, -(g * h)] → 0 ≤ cosPolyEval [-g, -1, g] x :=
  BlochSupercell.deg3_15_extremal_feasible hg h0 hh

theorem Spec_deg3_45_extremal_feasible {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (hh : 2 * h = 1) :
    (∀ t : K, cosPolyEval [g - 1, 1, -(g ^ 2)] t = p_star_45 g t) ∧
    ∀ x, x ∈ [1, 0, -1, (g - 1) * h, -(g * h)] → 0 ≤ cosPolyEval [g - 1, 1, -(g ^ 2)] x :=
  BlochSupercell.deg3_45_extremal_feasible hg hh

theorem Spec_deg3_45_fails_period3 {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    2 * p_star_45 g (-h) = -(3 * g) ∧ p_star_45 g (-h) < 0 :=
  BlochSupercell.deg3_45_fails_period3 hg h0 hh

theorem Spec_golden_node_inverses {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (hh : 2 * h = 1) :
    2 * g * ((g - 1) * h) = 1 ∧ 2 * g ^ 2 * ((2 - g) * h) = 1 :=
  BlochSupercell.golden_node_inverses hg hh

theorem Spec_deg3_15_exact_min {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {r T : K} (hr0 : 0 < r) (hr : r ^ 2 = 1 + 12 * g ^ 2) (hT : 6 * g * T = 1 + r) :
    (∀ t, p_star_15 g t - p_star_15 g T = 4 * g * (t - T) ^ 2 * (t + 2 * T - (g - 1) * h)) ∧
    (∀ t, (g - 1) * h ≤ t → p_star_15 g T ≤ p_star_15 g t) ∧
    27 * g ^ 2 * -(p_star_15 g T) = (1 + 12 * g ^ 2) * r - (36 * g ^ 2 - 1) :=
  BlochSupercell.deg3_15_exact_min hg h0 hh hr0 hr hT

theorem Spec_deg3_45_exact_min {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {r T : K} (hr0 : 0 < r) (hr : r ^ 2 = 1 + 6 * g ^ 5) (hT : 6 * g ^ 2 * T = 1 - r) :
    (∀ t, p_star_45 g t - p_star_45 g T = 4 * g ^ 2 * (t - T) ^ 2 * ((2 - g) * h - 2 * T - t)) ∧
    (∀ t, t ≤ 0 → p_star_45 g T ≤ p_star_45 g t) ∧
    27 * g ^ 4 * -(p_star_45 g T) = (1 + 6 * g ^ 5) * r - (1 + 9 * g ^ 5) :=
  BlochSupercell.deg3_45_exact_min hg h0 hh hr0 hr hT

theorem Spec_deg3_15_bracket {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {r T : K} (hr0 : 0 < r) (hr : r ^ 2 = 1 + 12 * g ^ 2) (hT : 6 * g * T = 1 + r) :
    12918220 < 10000000 * -(p_star_15 g T) ∧ 10000000 * -(p_star_15 g T) < 12918221 :=
  BlochSupercell.deg3_15_bracket hg h0 hh hr0 hr hT

theorem Spec_deg3_45_bracket {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {r T : K} (hr0 : 0 < r) (hr : r ^ 2 = 1 + 6 * g ^ 5) (hT : 6 * g ^ 2 * T = 1 - r) :
    24546704 < 10000000 * -(p_star_45 g T) ∧ 10000000 * -(p_star_45 g T) < 24546705 :=
  BlochSupercell.deg3_45_bracket hg h0 hh hr0 hr hT

theorem Spec_deg3_15_rational_point {K : Type u} [ORing K] {g q : K} (hg : g * g = g + 1) (h0 : 0 < g) (hq : 100 * q = 69) :
    10000 * p_star_15 g q < -12918 :=
  BlochSupercell.deg3_15_rational_point hg h0 hq

theorem Spec_deg3_45_rational_point {K : Type u} [ORing K] {g q : K} (hg : g * g = g + 1) (h0 : 0 < g) (hq : 100 * q = 46) :
    10000 * p_star_45 g (-q) < -24546 :=
  BlochSupercell.deg3_45_rational_point hg h0 hq

theorem Spec_deg3_15_uniform_bound {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {c : List K} (hc : c.length ≤ 3) (hS : ∀ x, x ∈ [1, 0, -1, -h, (g - 1) * h, -(g * h)] → 0 ≤ cosPolyEval c x) {t : K} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    0 ≤ 10 * cosPolyEval c t + 13 :=
  BlochSupercell.deg3_15_uniform_bound hg h0 hh hc hS h1 h2

theorem Spec_deg3_15_depth {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {r T : K} (hr0 : 0 < r) (hr : r ^ 2 = 1 + 12 * g ^ 2) (hT : 6 * g * T = 1 + r) :
    IsWorstDepth 3 [1, 0, -1, -h, (g - 1) * h, -(g * h)] (-(p_star_15 g T)) :=
  BlochSupercell.deg3_15_depth hg h0 hh hr0 hr hT

theorem Spec_deg3_45_depth {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {r T : K} (hr0 : 0 < r) (hr : r ^ 2 = 1 + 6 * g ^ 5) (hT : 6 * g ^ 2 * T = 1 - r) :
    IsWorstDepth 3 [1, 0, -1, (g - 1) * h, -(g * h)] (-(p_star_45 g T)) :=
  BlochSupercell.deg3_45_depth hg h0 hh hr0 hr hT

theorem Spec_deg3_P5_separation {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) {r1 t1 r2 t2 : K} (hr1 : 0 < r1) (e1 : r1 ^ 2 = 1 + 12 * g ^ 2) (k1 : 6 * g * t1 = 1 + r1) (hr2 : 0 < r2) (e2 : r2 ^ 2 = 1 + 6 * g ^ 5) (k2 : 6 * g ^ 2 * t2 = 1 - r2) :
    IsWorstDepth 3 [1, 0, -1, -h, (g - 1) * h, -(g * h)] (-(p_star_15 g t1)) ∧
    IsWorstDepth 3 [1, 0, -1, (g - 1) * h, -(g * h)] (-(p_star_45 g t2)) ∧
    10 * -(p_star_15 g t1) < 13 ∧ 24 < 10 * -(p_star_45 g t2) :=
  BlochSupercell.deg3_P5_separation hg h0 hh hr1 e1 k1 hr2 e2 k2

theorem Spec_deg3_P5_separation_rootfree {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (h0 : 0 < g) (hh : 2 * h = 1) :
    (∀ c : List K, c.length ≤ 3 → (∀ x, x ∈ [1, 0, -1, -h, (g - 1) * h, -(g * h)] → 0 ≤ cosPolyEval c x) →
      ∀ t, -1 ≤ t → t ≤ 1 → 0 ≤ 10 * cosPolyEval c t + 13) ∧
    ∃ c : List K, c.length ≤ 3 ∧ (∀ x, x ∈ [1, 0, -1, (g - 1) * h, -(g * h)] → 0 ≤ cosPolyEval c x) ∧
      10 * cosPolyEval c (-h) < -24 :=
  BlochSupercell.deg3_P5_separation_rootfree hg h0 hh

theorem Spec_screen_4_iff {K : Type u} [ORing K] {φ : Rat → K} (hφ : CosMap φ) {c4 : K} (H4 : ScreenPeriod φ 4 c4) (f : K → K) :
    Passes φ 4 f ↔ ∀ x, x ∈ [(1 : K), 0, -1] → 0 ≤ f x :=
  BlochSupercell.screen_4_iff hφ H4 f

theorem Spec_screen_1_to_4_iff {K : Type u} [ORing K] {φ : Rat → K} (hφ : CosMap φ) {c3 c4 h : K} (hh : 2 * h = 1) (H3 : ScreenPeriod φ 3 c3) (H4 : ScreenPeriod φ 4 c4) (f : K → K) :
    (∀ m, 1 ≤ m ∧ m ≤ 4 → Passes φ m f) ↔ ∀ x, x ∈ [1, 0, -1, -h] → 0 ≤ f x :=
  BlochSupercell.screen_1_to_4_iff hφ hh H3 H4 f

theorem Spec_screen_5_iff {K : Type u} [ORing K] {φ : Rat → K} (hφ : CosMap φ) {c4 c5 h : K} (hh : 2 * h = 1) (H4 : ScreenPeriod φ 4 c4) (H5 : ScreenPeriod φ 5 c5) (f : K → K) :
    Passes φ 5 f ↔
      0 ≤ f 1 ∧ 0 ≤ f (((2 * c5 + 1) - 1) * h) ∧ 0 ≤ f (-((2 * c5 + 1) * h)) :=
  BlochSupercell.screen_5_iff hφ hh H4 H5 f

theorem Spec_screen_1_to_5_iff {K : Type u} [ORing K] {φ : Rat → K} (hφ : CosMap φ) {c3 c4 c5 h : K} (hh : 2 * h = 1) (H3 : ScreenPeriod φ 3 c3) (H4 : ScreenPeriod φ 4 c4) (H5 : ScreenPeriod φ 5 c5) (f : K → K) :
    (∀ m, 1 ≤ m ∧ m ≤ 5 → Passes φ m f) ↔
      ∀ x, x ∈ [1, 0, -1, -h, ((2 * c5 + 1) - 1) * h, -((2 * c5 + 1) * h)] → 0 ≤ f x :=
  BlochSupercell.screen_1_to_5_iff hφ hh H3 H4 H5 f

theorem Spec_screen_4_5_iff {K : Type u} [ORing K] {φ : Rat → K} (hφ : CosMap φ) {c4 c5 h : K} (hh : 2 * h = 1) (H4 : ScreenPeriod φ 4 c4) (H5 : ScreenPeriod φ 5 c5) (f : K → K) :
    (∀ m, m = 4 ∨ m = 5 → Passes φ m f) ↔
      ∀ x, x ∈ [1, 0, -1, ((2 * c5 + 1) - 1) * h, -((2 * c5 + 1) * h)] → 0 ≤ f x :=
  BlochSupercell.screen_4_5_iff hφ hh H4 H5 f

theorem Spec_screen_1_to_6_iff {K : Type u} [ORing K] {φ : Rat → K} (hφ : CosMap φ) {c3 c4 c5 c6 h : K} (hh : 2 * h = 1) (H3 : ScreenPeriod φ 3 c3) (H4 : ScreenPeriod φ 4 c4) (H5 : ScreenPeriod φ 5 c5) (H6 : ScreenPeriod φ 6 c6) (f : K → K) :
    (∀ m, 1 ≤ m ∧ m ≤ 6 → Passes φ m f) ↔
      ∀ x, x ∈ [1, 0, -1, -h, h, ((2 * c5 + 1) - 1) * h, -((2 * c5 + 1) * h)] → 0 ≤ f x :=
  BlochSupercell.screen_1_to_6_iff hφ hh H3 H4 H5 H6 f

theorem Spec_deg2_screen_depths {K : Type u} [ORing K] {φ : Rat → K} (hφ : CosMap φ) {c3 c4 c5 c6 h : K} (hh : 2 * h = 1) (H3 : ScreenPeriod φ 3 c3) (H4 : ScreenPeriod φ 4 c4) (H5 : ScreenPeriod φ 5 c5) (H6 : ScreenPeriod φ 6 c6) :
    IsScreenDepth φ (fun m => 1 ≤ m ∧ m ≤ 4) 2 h ∧
    IsScreenDepth φ (fun m => 1 ≤ m ∧ m ≤ 5) 2 (5 * (2 * (2 * c5 + 1) - 3) * h ^ 3) ∧
    IsScreenDepth φ (fun m => m = 4 ∨ m = 5) 2 ((2 * c5 + 1) ^ 2 * h ^ 3) ∧
    IsScreenDepth φ (fun m => 1 ≤ m ∧ m ≤ 6) 2 (h ^ 3) :=
  BlochSupercell.deg2_screen_depths hφ hh H3 H4 H5 H6

theorem Spec_deg3_screen_depths {K : Type u} [ORing K] {φ : Rat → K} (hφ : CosMap φ) {c3 c4 c5 h r1 t1 r2 t2 : K} (hh : 2 * h = 1) (H3 : ScreenPeriod φ 3 c3) (H4 : ScreenPeriod φ 4 c4) (H5 : ScreenPeriod φ 5 c5) (hr1 : 0 < r1) (e1 : r1 ^ 2 = 1 + 12 * (2 * c5 + 1) ^ 2) (k1 : 6 * (2 * c5 + 1) * t1 = 1 + r1) (hr2 : 0 < r2) (e2 : r2 ^ 2 = 1 + 6 * (2 * c5 + 1) ^ 5) (k2 : 6 * (2 * c5 + 1) ^ 2 * t2 = 1 - r2) :
    IsScreenDepth φ (fun m => 1 ≤ m ∧ m ≤ 5) 3 (-(p_star_15 (2 * c5 + 1) t1)) ∧
    IsScreenDepth φ (fun m => m = 4 ∨ m = 5) 3 (-(p_star_45 (2 * c5 + 1) t2)) ∧
    10 * -(p_star_15 (2 * c5 + 1) t1) < 13 ∧ 24 < 10 * -(p_star_45 (2 * c5 + 1) t2) :=
  BlochSupercell.deg3_screen_depths hφ hh H3 H4 H5 hr1 e1 k1 hr2 e2 k2

theorem Spec_rat_cosine_model :
    CosMap (quinticCos : Rat → Rat) ∧
    ScreenPeriod (quinticCos : Rat → Rat) 1 (ratAngle 1 1) ∧
    ScreenPeriod (quinticCos : Rat → Rat) 2 (Rat.neg (ratAngle 1 1)) ∧
    ScreenPeriod (quinticCos : Rat → Rat) 3 (Rat.neg (ratAngle 1 2)) ∧
    ScreenPeriod (quinticCos : Rat → Rat) 4 (ratAngle 0 1) ∧
    ScreenPeriod (quinticCos : Rat → Rat) 6 (ratAngle 1 2) :=
  BlochSupercell.rat_cosine_model

theorem Spec_rat_adjacent_34_no_ray {h : List Rat} (hh : h.length ≤ 2) (p3 : Passes quinticCos 3 (meanZeroEval h)) (p4 : Passes quinticCos 4 (meanZeroEval h)) (t : Rat) :
    meanZeroEval h t = nat 0 :=
  BlochSupercell.rat_adjacent_34_no_ray hh p3 p4 t

theorem Spec_int_quarter_orbit :
    CosSinOrbit 4 (0 : Int) 1 ∧ (0 : Int) < 1 :=
  BlochSupercell.int_quarter_orbit

theorem Spec_golden_orbit5 {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (hh : 2 * h = 1) :
    ChebOrbit 5 ((g - 1) * h) :=
  BlochSupercell.golden_orbit5 hg hh

theorem Spec_qsqrt5_benchmarks :
    IsWorstDepth 2 [1, 0, -1, -halfQ5, (phiQ5 - 1) * halfQ5, -(phiQ5 * halfQ5)]
      (5 * (2 * phiQ5 - 3) * halfQ5 ^ 3) ∧
    IsWorstDepth 2 [1, 0, -1, (phiQ5 - 1) * halfQ5, -(phiQ5 * halfQ5)]
      (phiQ5 ^ 2 * halfQ5 ^ 3) ∧
    5 * (2 * phiQ5 - 3) * halfQ5 ^ 3 < phiQ5 ^ 2 * halfQ5 ^ 3 ∧
    ∃ c : List QSqrt5, c.length ≤ 3 ∧
      (∀ x, x ∈ [1, 0, -1, (phiQ5 - 1) * halfQ5, -(phiQ5 * halfQ5)] →
        0 ≤ cosPolyEval c x) ∧ 10 * cosPolyEval c (-halfQ5) < -24 :=
  BlochSupercell.qsqrt5_benchmarks

end Z1BSpec

namespace Z1BInst
open BlochSupercell

theorem instORingInt_add : @Add.add Int instORingInt.toAdd = Int.add := rfl
theorem instORingInt_mul : @Mul.mul Int instORingInt.toMul = Int.mul := rfl
theorem instORingInt_nat : instORingInt.nat = Int.ofNat := rfl
theorem instORingInt_neg : @Neg.neg Int instORingInt.toNeg = Int.neg := rfl
theorem instORingInt_sub : @Sub.sub Int instORingInt.toSub = Int.sub := rfl
theorem instORingInt_lt : @LT.lt Int instORingInt.toLT = Int.lt := rfl
theorem instORingInt_le : @LE.le Int instORingInt.toLE = Int.le := rfl

theorem instOFieldRat_add : @Add.add Rat instOFieldRat.toAdd = ratAdd := rfl
theorem instOFieldRat_mul : @Mul.mul Rat instOFieldRat.toMul = ratMul := rfl
theorem instOFieldRat_nat : instOFieldRat.nat = ratNat := rfl
theorem instOFieldRat_neg : @Neg.neg Rat instOFieldRat.toNeg = Rat.neg := rfl
theorem instOFieldRat_sub : @Sub.sub Rat instOFieldRat.toSub = (fun a b => ratAdd a (Rat.neg b)) := rfl
theorem instOFieldRat_inv : @Inv.inv Rat instOFieldRat.toInv = ratInv := rfl
theorem instOFieldRat_lt : @LT.lt Rat instOFieldRat.toLT = (fun a b => a.blt b = true) := rfl
theorem instOFieldRat_le : @LE.le Rat instOFieldRat.toLE = (fun a b => b.blt a = false) := rfl

theorem phiExtCRing_add {R : Type u} [ORing R] :
    @Add.add (PhiExt R) PhiExt.instCRing.toAdd = (fun a b => ⟨a.re + b.re, a.im + b.im⟩) := rfl
theorem phiExtCRing_mul {R : Type u} [ORing R] :
    @Mul.mul (PhiExt R) PhiExt.instCRing.toMul =
      (fun a b => ⟨a.re * b.re + a.im * b.im, a.re * b.im + a.im * b.re + a.im * b.im⟩) := rfl
theorem phiExtCRing_neg {R : Type u} [ORing R] :
    @Neg.neg (PhiExt R) PhiExt.instCRing.toNeg = (fun a => ⟨-a.re, -a.im⟩) := rfl
theorem phiExtCRing_sub {R : Type u} [ORing R] :
    @Sub.sub (PhiExt R) PhiExt.instCRing.toSub = (fun a b => ⟨a.re - b.re, a.im - b.im⟩) := rfl
theorem phiExtCRing_nat {R : Type u} [ORing R] :
    (PhiExt.instCRing (R := R)).nat = (fun n => ⟨CSemi.nat n, 0⟩) := rfl

theorem phiExtORing_toCRing {R : Type u} [ORing R] [NoSqrt5 R] :
    (PhiExt.instORing (R := R)).toCRing = PhiExt.instCRing := rfl
theorem phiExtORing_lt {R : Type u} [ORing R] [NoSqrt5 R] :
    @LT.lt (PhiExt R) PhiExt.instORing.toLT = (fun a b => PhiExt.Pos (b - a)) := rfl
theorem phiExtORing_le {R : Type u} [ORing R] [NoSqrt5 R] :
    @LE.le (PhiExt R) PhiExt.instORing.toLE = (fun a b => PhiExt.Pos (b - a) ∨ a = b) := rfl

theorem phiExtOField_toORing {F : Type u} [OField F] [NoSqrt5 F] :
    (PhiExt.instOField (F := F)).toORing = PhiExt.instORing := rfl
theorem phiExtOField_inv {F : Type u} [OField F] [NoSqrt5 F] :
    @Inv.inv (PhiExt F) PhiExt.instOField.toInv = (fun a =>
      let w := (a.re * a.re + a.re * a.im - a.im * a.im)⁻¹
      ⟨(a.re + a.im) * w, -(a.im * w)⟩) := rfl

end Z1BInst

namespace Z1BCheck
open Lean

/-- Headline theorems, each matched against `Z1BSpec.Spec_*`. -/
def headline : List (Name × Name) := [
  (``BlochSupercell.chebT_two, ``Z1BSpec.Spec_chebT_two),
  (``BlochSupercell.chebT_three, ``Z1BSpec.Spec_chebT_three),
  (``BlochSupercell.synthDiv_spec, ``Z1BSpec.Spec_synthDiv_spec),
  (``BlochSupercell.isPoly_vanish, ``Z1BSpec.Spec_isPoly_vanish),
  (``BlochSupercell.lagrange_identity, ``Z1BSpec.Spec_lagrange_identity),
  (``BlochSupercell.lagrangeL_abs_le, ``Z1BSpec.Spec_lagrangeL_abs_le),
  (``BlochSupercell.lagrange_lower_boundW, ``Z1BSpec.Spec_lagrange_lower_boundW),
  (``BlochSupercell.lagrange_lower_bound, ``Z1BSpec.Spec_lagrange_lower_bound),
  (``BlochSupercell.cosO_eq_chebT, ``Z1BSpec.Spec_cosO_eq_chebT),
  (``BlochSupercell.cosO_prod, ``Z1BSpec.Spec_cosO_prod),
  (``BlochSupercell.chebT_comp, ``Z1BSpec.Spec_chebT_comp),
  (``BlochSupercell.cheb_quad_telescope, ``Z1BSpec.Spec_cheb_quad_telescope),
  (``BlochSupercell.cheb_quad_exact, ``Z1BSpec.Spec_cheb_quad_exact),
  (``BlochSupercell.mean_one_quadrature, ``Z1BSpec.Spec_mean_one_quadrature),
  (``BlochSupercell.mean_zero_quadrature, ``Z1BSpec.Spec_mean_zero_quadrature),
  (``BlochSupercell.mean_zero_nonneg_vanish, ``Z1BSpec.Spec_mean_zero_nonneg_vanish),
  (``BlochSupercell.single_period_node_count, ``Z1BSpec.Spec_single_period_node_count),
  (``BlochSupercell.folded_angle_coincide, ``Z1BSpec.Spec_folded_angle_coincide),
  (``BlochSupercell.two_period_node_count, ``Z1BSpec.Spec_two_period_node_count),
  (``BlochSupercell.adjacent_pair_node_count, ``Z1BSpec.Spec_adjacent_pair_node_count),
  (``BlochSupercell.gridUnion_distinct, ``Z1BSpec.Spec_gridUnion_distinct),
  (``BlochSupercell.ScreenPeriod.of_cosSin, ``Z1BSpec.Spec_ScreenPeriod_of_cosSin),
  (``BlochSupercell.twoNodes_spec, ``Z1BSpec.Spec_twoNodes_spec),
  (``BlochSupercell.twoNodes_distinct, ``Z1BSpec.Spec_twoNodes_distinct),
  (``BlochSupercell.two_period_supercritical_no_ray, ``Z1BSpec.Spec_two_period_supercritical_no_ray),
  (``BlochSupercell.adjacent_supercritical_no_ray, ``Z1BSpec.Spec_adjacent_supercritical_no_ray),
  (``BlochSupercell.single_supercritical_no_ray, ``Z1BSpec.Spec_single_supercritical_no_ray),
  (``BlochSupercell.two_period_supercritical_finite_bound, ``Z1BSpec.Spec_two_period_supercritical_finite_bound),
  (``BlochSupercell.adjacent_supercritical_finite_bound, ``Z1BSpec.Spec_adjacent_supercritical_finite_bound),
  (``BlochSupercell.single_supercritical_finite_bound, ``Z1BSpec.Spec_single_supercritical_finite_bound),
  (``BlochSupercell.deg1_exact_zero_depth, ``Z1BSpec.Spec_deg1_exact_zero_depth),
  (``BlochSupercell.deg1_zero_attained, ``Z1BSpec.Spec_deg1_zero_attained),
  (``BlochSupercell.deg1_single_period3_counterexample, ``Z1BSpec.Spec_deg1_single_period3_counterexample),
  (``BlochSupercell.single_subcritical_small_P, ``Z1BSpec.Spec_single_subcritical_small_P),
  (``BlochSupercell.single_subcritical_half_step, ``Z1BSpec.Spec_single_subcritical_half_step),
  (``BlochSupercell.single_subcritical_mid_P, ``Z1BSpec.Spec_single_subcritical_mid_P),
  (``BlochSupercell.single_subcritical_mid_P_ray, ``Z1BSpec.Spec_single_subcritical_mid_P_ray),
  (``BlochSupercell.fareyCoef_eval, ``Z1BSpec.Spec_fareyCoef_eval),
  (``BlochSupercell.fareyKernel_identity, ``Z1BSpec.Spec_fareyKernel_identity),
  (``BlochSupercell.farey_smallest_nonzero_node, ``Z1BSpec.Spec_farey_smallest_nonzero_node),
  (``BlochSupercell.fareyKernel_nonneg_on_screen, ``Z1BSpec.Spec_fareyKernel_nonneg_on_screen),
  (``BlochSupercell.fareyKernel_neg_on_arc, ``Z1BSpec.Spec_fareyKernel_neg_on_arc),
  (``BlochSupercell.farey_screen_passes, ``Z1BSpec.Spec_farey_screen_passes),
  (``BlochSupercell.chebT_range, ``Z1BSpec.Spec_chebT_range),
  (``BlochSupercell.witness_P1, ``Z1BSpec.Spec_witness_P1),
  (``BlochSupercell.witness_P2, ``Z1BSpec.Spec_witness_P2),
  (``BlochSupercell.witness_P3, ``Z1BSpec.Spec_witness_P3),
  (``BlochSupercell.witness_P4, ``Z1BSpec.Spec_witness_P4),
  (``BlochSupercell.infinite_depth_of_ray, ``Z1BSpec.Spec_infinite_depth_of_ray),
  (``BlochSupercell.single_threshold_iff, ``Z1BSpec.Spec_single_threshold_iff),
  (``BlochSupercell.adjacent_threshold_iff, ``Z1BSpec.Spec_adjacent_threshold_iff),
  (``BlochSupercell.cumulative_threshold_iff, ``Z1BSpec.Spec_cumulative_threshold_iff),
  (``BlochSupercell.cumulative_subcritical_infinite, ``Z1BSpec.Spec_cumulative_subcritical_infinite),
  (``BlochSupercell.quad_eq_cosPolyEval, ``Z1BSpec.Spec_quad_eq_cosPolyEval),
  (``BlochSupercell.deg2_gap_dual_identity, ``Z1BSpec.Spec_deg2_gap_dual_identity),
  (``BlochSupercell.deg2_gap_lower_bound, ``Z1BSpec.Spec_deg2_gap_lower_bound),
  (``BlochSupercell.deg2_gap_depth, ``Z1BSpec.Spec_deg2_gap_depth),
  (``BlochSupercell.deg2_gap_attained, ``Z1BSpec.Spec_deg2_gap_attained),
  (``BlochSupercell.deg2_gap_attained_cleared, ``Z1BSpec.Spec_deg2_gap_attained_cleared),
  (``BlochSupercell.deg2_P4_upper, ``Z1BSpec.Spec_deg2_P4_upper),
  (``BlochSupercell.deg2_P4_attained, ``Z1BSpec.Spec_deg2_P4_attained),
  (``BlochSupercell.deg2_P4_depth, ``Z1BSpec.Spec_deg2_P4_depth),
  (``BlochSupercell.deg2_P6_upper, ``Z1BSpec.Spec_deg2_P6_upper),
  (``BlochSupercell.deg2_P6_attained, ``Z1BSpec.Spec_deg2_P6_attained),
  (``BlochSupercell.deg2_P6_depth, ``Z1BSpec.Spec_deg2_P6_depth),
  (``BlochSupercell.deg2_P5_cum_upper, ``Z1BSpec.Spec_deg2_P5_cum_upper),
  (``BlochSupercell.deg2_P5_cum_attained, ``Z1BSpec.Spec_deg2_P5_cum_attained),
  (``BlochSupercell.deg2_P5_cum_depth, ``Z1BSpec.Spec_deg2_P5_cum_depth),
  (``BlochSupercell.deg2_P5_adj_upper, ``Z1BSpec.Spec_deg2_P5_adj_upper),
  (``BlochSupercell.deg2_P5_adj_attained, ``Z1BSpec.Spec_deg2_P5_adj_attained),
  (``BlochSupercell.deg2_P5_adj_depth, ``Z1BSpec.Spec_deg2_P5_adj_depth),
  (``BlochSupercell.deg2_P5_separation, ``Z1BSpec.Spec_deg2_P5_separation),
  (``BlochSupercell.verge_cleared, ``Z1BSpec.Spec_verge_cleared),
  (``BlochSupercell.verge_mean, ``Z1BSpec.Spec_verge_mean),
  (``BlochSupercell.verge_curve_passes_1_to_5, ``Z1BSpec.Spec_verge_curve_passes_1_to_5),
  (``BlochSupercell.verge_curve_buckles_at_6, ``Z1BSpec.Spec_verge_curve_buckles_at_6),
  (``BlochSupercell.verge_curve_within_envelope, ``Z1BSpec.Spec_verge_curve_within_envelope),
  (``BlochSupercell.cubic_eq_cosPolyEval, ``Z1BSpec.Spec_cubic_eq_cosPolyEval),
  (``BlochSupercell.p_star_15_eq_cubic, ``Z1BSpec.Spec_p_star_15_eq_cubic),
  (``BlochSupercell.p_star_45_eq_cubic, ``Z1BSpec.Spec_p_star_45_eq_cubic),
  (``BlochSupercell.deg3_15_gap1_dual, ``Z1BSpec.Spec_deg3_15_gap1_dual),
  (``BlochSupercell.deg3_15_gap1_coeffs, ``Z1BSpec.Spec_deg3_15_gap1_coeffs),
  (``BlochSupercell.deg3_15_gap1_half, ``Z1BSpec.Spec_deg3_15_gap1_half),
  (``BlochSupercell.deg3_15_gap1, ``Z1BSpec.Spec_deg3_15_gap1),
  (``BlochSupercell.deg3_15_gap2_dual, ``Z1BSpec.Spec_deg3_15_gap2_dual),
  (``BlochSupercell.deg3_15_gap2_coeffs, ``Z1BSpec.Spec_deg3_15_gap2_coeffs),
  (``BlochSupercell.deg3_15_gap2_half, ``Z1BSpec.Spec_deg3_15_gap2_half),
  (``BlochSupercell.deg3_15_gap2, ``Z1BSpec.Spec_deg3_15_gap2),
  (``BlochSupercell.deg3_15_gap3_dual, ``Z1BSpec.Spec_deg3_15_gap3_dual),
  (``BlochSupercell.deg3_15_gap3_coeffs, ``Z1BSpec.Spec_deg3_15_gap3_coeffs),
  (``BlochSupercell.deg3_15_gap3_half, ``Z1BSpec.Spec_deg3_15_gap3_half),
  (``BlochSupercell.deg3_15_gap3, ``Z1BSpec.Spec_deg3_15_gap3),
  (``BlochSupercell.deg3_15_gap4_dual, ``Z1BSpec.Spec_deg3_15_gap4_dual),
  (``BlochSupercell.deg3_15_gap4_coeffs, ``Z1BSpec.Spec_deg3_15_gap4_coeffs),
  (``BlochSupercell.deg3_15_gap4_half, ``Z1BSpec.Spec_deg3_15_gap4_half),
  (``BlochSupercell.deg3_15_gap4, ``Z1BSpec.Spec_deg3_15_gap4),
  (``BlochSupercell.deg3_15_dominant_dual, ``Z1BSpec.Spec_deg3_15_dominant_dual),
  (``BlochSupercell.deg3_15_dominant_coeffs, ``Z1BSpec.Spec_deg3_15_dominant_coeffs),
  (``BlochSupercell.deg3_15_dominant_pointwise, ``Z1BSpec.Spec_deg3_15_dominant_pointwise),
  (``BlochSupercell.deg3_45_dominant_dual, ``Z1BSpec.Spec_deg3_45_dominant_dual),
  (``BlochSupercell.deg3_45_dominant_coeffs, ``Z1BSpec.Spec_deg3_45_dominant_coeffs),
  (``BlochSupercell.deg3_45_dominant_pointwise, ``Z1BSpec.Spec_deg3_45_dominant_pointwise),
  (``BlochSupercell.deg3_15_extremal_feasible, ``Z1BSpec.Spec_deg3_15_extremal_feasible),
  (``BlochSupercell.deg3_45_extremal_feasible, ``Z1BSpec.Spec_deg3_45_extremal_feasible),
  (``BlochSupercell.deg3_45_fails_period3, ``Z1BSpec.Spec_deg3_45_fails_period3),
  (``BlochSupercell.golden_node_inverses, ``Z1BSpec.Spec_golden_node_inverses),
  (``BlochSupercell.deg3_15_exact_min, ``Z1BSpec.Spec_deg3_15_exact_min),
  (``BlochSupercell.deg3_45_exact_min, ``Z1BSpec.Spec_deg3_45_exact_min),
  (``BlochSupercell.deg3_15_bracket, ``Z1BSpec.Spec_deg3_15_bracket),
  (``BlochSupercell.deg3_45_bracket, ``Z1BSpec.Spec_deg3_45_bracket),
  (``BlochSupercell.deg3_15_rational_point, ``Z1BSpec.Spec_deg3_15_rational_point),
  (``BlochSupercell.deg3_45_rational_point, ``Z1BSpec.Spec_deg3_45_rational_point),
  (``BlochSupercell.deg3_15_uniform_bound, ``Z1BSpec.Spec_deg3_15_uniform_bound),
  (``BlochSupercell.deg3_15_depth, ``Z1BSpec.Spec_deg3_15_depth),
  (``BlochSupercell.deg3_45_depth, ``Z1BSpec.Spec_deg3_45_depth),
  (``BlochSupercell.deg3_P5_separation, ``Z1BSpec.Spec_deg3_P5_separation),
  (``BlochSupercell.deg3_P5_separation_rootfree, ``Z1BSpec.Spec_deg3_P5_separation_rootfree),
  (``BlochSupercell.screen_4_iff, ``Z1BSpec.Spec_screen_4_iff),
  (``BlochSupercell.screen_1_to_4_iff, ``Z1BSpec.Spec_screen_1_to_4_iff),
  (``BlochSupercell.screen_5_iff, ``Z1BSpec.Spec_screen_5_iff),
  (``BlochSupercell.screen_1_to_5_iff, ``Z1BSpec.Spec_screen_1_to_5_iff),
  (``BlochSupercell.screen_4_5_iff, ``Z1BSpec.Spec_screen_4_5_iff),
  (``BlochSupercell.screen_1_to_6_iff, ``Z1BSpec.Spec_screen_1_to_6_iff),
  (``BlochSupercell.deg2_screen_depths, ``Z1BSpec.Spec_deg2_screen_depths),
  (``BlochSupercell.deg3_screen_depths, ``Z1BSpec.Spec_deg3_screen_depths),
  (``BlochSupercell.rat_cosine_model, ``Z1BSpec.Spec_rat_cosine_model),
  (``BlochSupercell.rat_adjacent_34_no_ray, ``Z1BSpec.Spec_rat_adjacent_34_no_ray),
  (``BlochSupercell.int_quarter_orbit, ``Z1BSpec.Spec_int_quarter_orbit),
  (``BlochSupercell.golden_orbit5, ``Z1BSpec.Spec_golden_orbit5),
  (``BlochSupercell.qsqrt5_benchmarks, ``Z1BSpec.Spec_qsqrt5_benchmarks)]

/-- Core definitions and structures, each matched against its copy in
`Z1BAlg` or `Z1BDefs`. -/
def coreDefs : List Name := [
  `Z1BAlg.CSemi,
  `Z1BAlg.CRing,
  `Z1BAlg.instOfNatCSemi,
  `Z1BAlg.npow,
  `Z1BAlg.instPowCSemi,
  `Z1BAlg.ORing,
  `Z1BAlg.OField,
  `Z1BAlg.NoSqrt5,
  `Z1BAlg.PhiExt,
  `Z1BAlg.ZPhi,
  `Z1BAlg.QSqrt5,
  `Z1BDefs.mkQ,
  `Z1BDefs.ratAdd,
  `Z1BDefs.ratMul,
  `Z1BDefs.ratInv,
  `Z1BDefs.ratNat,
  `Z1BDefs.PosXY,
  `Z1BDefs.PhiExt.Pos,
  `Z1BDefs.PhiExt.phi,
  `Z1BDefs.chebT,
  `Z1BDefs.meanZeroFrom,
  `Z1BDefs.meanZeroEval,
  `Z1BDefs.cosPolyEval,
  `Z1BDefs.polyEval,
  `Z1BDefs.quotAux,
  `Z1BDefs.synthDiv,
  `Z1BDefs.sumN,
  `Z1BDefs.prodN,
  `Z1BDefs.Distinct,
  `Z1BDefs.IsPoly,
  `Z1BDefs.polyAdd,
  `Z1BDefs.polySmul,
  `Z1BDefs.lagrangeFactor,
  `Z1BDefs.lagrangeL,
  `Z1BDefs.lagrangeBoundW,
  `Z1BDefs.lagrangeBound,
  `Z1BDefs.rot,
  `Z1BDefs.cosO,
  `Z1BDefs.sinO,
  `Z1BDefs.CosSinOrbit,
  `Z1BDefs.ChebOrbit,
  `Z1BDefs.Primitive,
  `Z1BDefs.foldedGrid,
  `Z1BDefs.angEq,
  `Z1BDefs.gridUnion,
  `Z1BDefs.ratAngle,
  `Z1BDefs.CosMap,
  `Z1BDefs.ScreenPeriod,
  `Z1BDefs.Passes,
  `Z1BDefs.twoNodes,
  `Z1BDefs.coefList,
  `Z1BDefs.unitCoef,
  `Z1BDefs.diffCoef,
  `Z1BDefs.fareyKernel,
  `Z1BDefs.fareyCoef,
  `Z1BDefs.CosModel,
  `Z1BDefs.FiniteDepth,
  `Z1BDefs.quad,
  `Z1BDefs.IsWorstDepth,
  `Z1BDefs.vergeK,
  `Z1BDefs.vergeCoef,
  `Z1BDefs.cubic,
  `Z1BDefs.bern3,
  `Z1BDefs.p_star_15,
  `Z1BDefs.p_star_45,
  `Z1BDefs.BernNonneg,
  `Z1BDefs.IsScreenDepth,
  `Z1BDefs.quinticCos,
  `Z1BDefs.halfQ5,
  `Z1BDefs.phiQ5]

/-- Name equality modulo hygiene marks. -/
def eqName (a b : Name) : Bool := a.eraseMacroScopes == b.eraseMacroScopes

/-- Exact structural equality: constructors, binder names, binder infos, levels, literals. -/
def eqExprExact : Expr → Expr → Bool
  | .bvar i, .bvar j => i == j
  | .fvar a, .fvar b => a == b
  | .mvar a, .mvar b => a == b
  | .sort a, .sort b => a == b
  | .const a us, .const b vs => a == b && us == vs
  | .app f a, .app g b => eqExprExact f g && eqExprExact a b
  | .lam n t b i, .lam m s c j => eqName n m && i == j && eqExprExact t s && eqExprExact b c
  | .forallE n t b i, .forallE m s c j =>
    eqName n m && i == j && eqExprExact t s && eqExprExact b c
  | .letE n t v b x, .letE m s w c y =>
    eqName n m && x == y && eqExprExact t s && eqExprExact v w && eqExprExact b c
  | .lit a, .lit b => a == b
  | .mdata _ a, .mdata _ b => eqExprExact a b
  | .proj s i a, .proj t j b => s == t && i == j && eqExprExact a b
  | _, _ => false

/-- Is this a constant of one of the two restatement namespaces? -/
def isCopy (n : Name) : Bool := (`Z1BDefs).isPrefixOf n || (`Z1BAlg).isPrefixOf n

/-- Send names of the copied definitions to the library namespace. -/
def toLib (n : Name) : Name :=
  (n.replacePrefix `Z1BDefs `BlochSupercell).replacePrefix `Z1BAlg `BlochSupercell

/-- Rename every copied constant inside an expression. -/
def toLibExpr : Expr → Expr
  | .const n us => .const (toLib n) us
  | .app f a => .app (toLibExpr f) (toLibExpr a)
  | .lam n t b i => .lam n (toLibExpr t) (toLibExpr b) i
  | .forallE n t b i => .forallE n (toLibExpr t) (toLibExpr b) i
  | .letE n t v b x => .letE n (toLibExpr t) (toLibExpr v) (toLibExpr b) x
  | .mdata m e => .mdata m (toLibExpr e)
  | .proj s i e => .proj (toLib s) i (toLibExpr e)
  | e => e

/-- Blank all bound names. -/
def blankNames : Expr → Expr
  | .app f a => .app (blankNames f) (blankNames a)
  | .lam _ t b i => .lam `m (blankNames t) (blankNames b) i
  | .forallE _ t b i => .forallE `m (blankNames t) (blankNames b) i
  | .letE _ t v b x => .letE `m (blankNames t) (blankNames v) (blankNames b) x
  | .mdata m e => .mdata m (blankNames e)
  | .proj s i e => .proj s i (blankNames e)
  | e => e

/-- Unfold pattern-matching auxiliaries. Lean shares identical matchers between definitions, so
their generated names, and the bound names inside them, depend on which definition came first.
Bound names are therefore blanked inside matcher bodies, and only there. -/
def openMatchers (env : Environment) (e : Expr) : Expr := e.replace fun
  | .const n us =>
    match n with
    | .str _ s =>
      if s.startsWith "match_" then
        match env.find? n with
        | some i => (i.value?).map fun v => blankNames (v.instantiateLevelParams i.levelParams us)
        | none => none
      else none
    | _ => none
  | _ => none

/-- Number of fields expected for each structure or class of the library. -/
def fieldCounts : List (Name × Nat) := [
  (``BlochSupercell.CSemi, 12), (``BlochSupercell.CRing, 5), (``BlochSupercell.ORing, 10),
  (``BlochSupercell.OField, 3), (``BlochSupercell.NoSqrt5, 1), (``BlochSupercell.PhiExt, 2),
  (``BlochSupercell.CosSinOrbit, 3), (``BlochSupercell.ChebOrbit, 2), (``BlochSupercell.CosMap, 3),
  (``BlochSupercell.ScreenPeriod, 2), (``BlochSupercell.CosModel, 4)]

/-- Library modules under audit. -/
def isLib (m : Name) : Bool := (`BlochSupercell).isPrefixOf m

/-- Compiler-generated companions that the kernel marks as not safe. -/
def isCompilerAux (n : Name) : Bool :=
  let s := n.toString
  s.endsWith "ctorIdx._impl" || s.endsWith "._unsafe_rec"

def headlineCheck : CoreM Nat := do
  let env ← getEnv
  for (a, b) in headline do
    let some (.thmInfo x) := env.find? a | throwError "missing theorem {a}"
    let some (.thmInfo y) := env.find? b | throwError "missing statement {b}"
    unless x.levelParams == y.levelParams do throwError "universe mismatch at {a}"
    unless eqExprExact x.type y.type do throwError "statement mismatch at {a}"
  return headline.length

def defCheck : CoreM (Nat × Nat) := do
  let env ← getEnv
  let mut n := 0
  for d in coreDefs do
    unless env.contains d && env.contains (toLib d) do
      throwError "missing definition {d}"
  for (c, i) in env.constants.map₂.toList do
    if isCopy c then
      let some j := env.find? (toLib c) | throwError "no library counterpart for {c}"
      unless i.levelParams == j.levelParams do throwError "universe mismatch at {c}"
      unless eqExprExact (toLibExpr i.type) j.type do throwError "type mismatch at {c}"
      match i, j with
      | .defnInfo v, .defnInfo w =>
        unless eqExprExact (toLibExpr (openMatchers env v.value)) (openMatchers env w.value) do throwError "value mismatch at {c}"
      | .thmInfo _, .thmInfo _ | .inductInfo _, .inductInfo _ | .ctorInfo _, .ctorInfo _
      | .recInfo _, .recInfo _ => pure ()
      | _, _ => throwError "kind mismatch at {c}"
      n := n + 1
  return (coreDefs.length, n)

def structCheck : CoreM Nat := do
  let env ← getEnv
  for (s, k) in fieldCounts do
    let some (.inductInfo i) := env.find? s | throwError "missing structure {s}"
    let [c] := i.ctors | throwError "{s} is not a structure"
    let some (.ctorInfo ci) := env.find? c | throwError "missing constructor {c}"
    unless ci.numFields == k do throwError "{s} has {ci.numFields} constructor fields, expected {k}"
  return fieldCounts.length

def importCheck : CoreM Nat := do
  let env ← getEnv
  let mut n := 0
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if isLib m || m == `VerifyAxioms then
      n := n + 1
      for i in d.imports do
        unless i.module == `Init || isLib i.module do throwError "{m} imports {i.module}"
  return n

def sweep : CoreM Unit := do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound]
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut defs : Nat := 0
  let mut inds : Nat := 0
  let mut ctors : Nat := 0
  let mut recs : Nat := 0
  let mut none' : Nat := 0
  let mut pOnly : Nat := 0
  let mut qOnly : Nat := 0
  let mut both : Nat := 0
  let mut aux : Nat := 0
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    unless isLib m do continue
    for c in d.constNames do
      let some i := env.find? c | throwError "missing constant {c}"
      total := total + 1
      match i with
      | .axiomInfo _ => throwError "declared assumption {c}"
      | .opaqueInfo _ => throwError "sealed constant {c}"
      | .quotInfo _ => throwError "unexpected quotient primitive {c}"
      | .thmInfo _ => thms := thms + 1
      | .defnInfo _ => defs := defs + 1
      | .inductInfo _ => inds := inds + 1
      | .ctorInfo _ => ctors := ctors + 1
      | .recInfo _ => recs := recs + 1
      if i.isUnsafe || i.isPartial then
        unless isCompilerAux c do throwError "not kernel-safe: {c}"
        aux := aux + 1
      let ax ← collectAxioms c
      for a in ax do
        unless allowed.contains a do throwError "{c} depends on {a}"
      match ax.contains ``propext, ax.contains ``Quot.sound with
      | false, false => none' := none' + 1
      | true, false => pOnly := pOnly + 1
      | false, true => qOnly := qOnly + 1
      | true, true => both := both + 1
  logInfo m!"constants={total} theorems={thms} definitions={defs} inductives={inds} \
    constructors={ctors} recursors={recs}\n\
    deps_none={none'} deps_propext={pOnly} deps_quot={qOnly} deps_propext_quot={both}\n\
    choice=0 sorry=0 declared=0 sealed=0 compiler_aux={aux}"

def concreteInstances : List Name := [
  ``BlochSupercell.instORingInt,
  ``BlochSupercell.instOFieldRat,
  ``BlochSupercell.PhiExt.instCRing,
  ``BlochSupercell.PhiExt.instORing,
  ``BlochSupercell.PhiExt.instOField]

def instanceLocks : List Name := [
  ``Z1BInst.instORingInt_add, ``Z1BInst.instORingInt_mul, ``Z1BInst.instORingInt_nat,
  ``Z1BInst.instORingInt_neg, ``Z1BInst.instORingInt_sub, ``Z1BInst.instORingInt_lt,
  ``Z1BInst.instORingInt_le,
  ``Z1BInst.instOFieldRat_add, ``Z1BInst.instOFieldRat_mul, ``Z1BInst.instOFieldRat_nat,
  ``Z1BInst.instOFieldRat_neg, ``Z1BInst.instOFieldRat_sub, ``Z1BInst.instOFieldRat_inv,
  ``Z1BInst.instOFieldRat_lt, ``Z1BInst.instOFieldRat_le,
  ``Z1BInst.phiExtCRing_add, ``Z1BInst.phiExtCRing_mul, ``Z1BInst.phiExtCRing_neg,
  ``Z1BInst.phiExtCRing_sub, ``Z1BInst.phiExtCRing_nat,
  ``Z1BInst.phiExtORing_toCRing, ``Z1BInst.phiExtORing_lt, ``Z1BInst.phiExtORing_le,
  ``Z1BInst.phiExtOField_toORing, ``Z1BInst.phiExtOField_inv]

def instanceCheck : CoreM (Nat × Nat) := do
  let env ← getEnv
  for inst in concreteInstances do
    unless env.contains inst do throwError "missing concrete instance {inst}"
  for lk in instanceLocks do
    let some (.thmInfo _) := env.find? lk | throwError "missing instance lock {lk}"
    let ax ← collectAxioms lk
    unless ax.all (fun a => a == ``propext || a == ``Quot.sound) do
      throwError "instance lock {lk} depends on forbidden axiom {ax}"
  return (concreteInstances.length, instanceLocks.length)

def main : CoreM Unit := do
  let h ← headlineCheck
  let (d, g) ← defCheck
  let s ← structCheck
  let (ci, il) ← instanceCheck
  let m ← importCheck
  sweep
  logInfo m!"headline_theorems={h} core_definitions={d} (generated constants compared={g}) \
    structures={s} concrete_instances={ci} instance_locks={il} init_only_modules={m}\nZ1B_CHECK_SIGNATURES_OK=1"

end Z1BCheck

#eval Z1BCheck.main
