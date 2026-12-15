import VergeCore.Quartic.Forms

namespace VergeCore.Quartic
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

/-- Coefficients in the order w², x², y², z², wx, wy, wz, xy, xz, yz. -/
structure Ten (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α
  f : α
  g : α
  h : α
  i : α
  j : α

abbrev V := Ten Int
abbrev Moment := Mon → Int

def dot {α : Type} [Add α] [Mul α] (v : Ten α) (l : Mon → α) :=
  v.a*l [0,0]+v.b*l [1,1]+v.c*l [2,2]+v.d*l [3,3]+
  v.e*l [0,1]+v.f*l [0,2]+v.g*l [0,3]+v.h*l [1,2]+v.i*l [1,3]+v.j*l [2,3]

def gram {α : Type} [Add α] [Mul α] (l : Mon → α) (v : Ten α) :=
  dot v fun m => dot v fun n => l (merge m n)

def table (m : Mon) : Int :=
  if m = [0,0,0,0] then 5
  else if m = [1,1,1,1] ∨ m = [2,2,2,2] ∨ m = [3,3,3,3] then 51
  else if m = [0,0,1,1] ∨ m = [0,0,2,2] ∨ m = [0,0,3,3] then 10
  else if m = [1,1,2,2] ∨ m = [1,1,3,3] ∨ m = [2,2,3,3] then 5
  else if m = [0,1,2,3] then 7 else 0

def qMoment (l : Moment) :=
  l [0,0,0,0]+l [1,1,2,2]+l [2,2,3,3]+l [1,1,3,3]-4*l [0,1,2,3]

def trace4 {α : Type} [Add α] (l : Mon → α) := l [0,0]+l [1,1]+l [2,2]+l [3,3]
def lower (l : Moment) (m : Mon) := trace4 fun n => l (merge m n)
def mass (l : Moment) := trace4 (lower l)

theorem evaluations : qMoment table = -8 ∧ mass table = 248 ∧
    32*qMoment table + mass table = -8 := ⟨rfl,rfl,rfl⟩

section
variable {α : Type} [Add α] [Mul α] [Sub α] [OfNat α 2] [OfNat α 5] [OfNat α 7]

def factors (v : Ten α) : Ten α :=
  ⟨v.a+2*(v.b+v.c+v.d), v.b+v.c+v.d, v.b-v.c, v.b+v.c-2*v.d,
   v.e,v.f,v.g,7*v.g+5*v.h,7*v.f+5*v.i,7*v.e+5*v.j⟩

def energy [OfNat α 150] [OfNat α 10] [OfNat α 690] [OfNat α 230] [OfNat α 6]
    (t : Ten α) :=
  150*double t.a+10*double t.b+690*double t.c+230*double t.d+
  6*double t.e+6*double t.f+6*double t.g+6*double t.h+6*double t.i+6*double t.j
end

def vars : Ten Expr :=
  ⟨.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.var 9⟩
def coords (v : V) : Env := [v.a,v.b,v.c,v.d,v.e,v.f,v.g,v.h,v.i,v.j]

theorem ldl (v : V) : 30*gram table v = energy (factors v) := by
  exact reflect (coords v) (30*gram (fun m => Expr.con (table m)) vars)
    (energy (factors vars)) (by decide +kernel)

def origin : V := ⟨0,0,0,0,0,0,0,0,0,0⟩

def Controls (a : Int) (P : Prop) : Prop := NN a ∧ (a = 0 → P)

theorem combine {a b : Int} {P R : Prop} (h : Controls a P) (k : Controls b R) :
    Controls (a+b) (P ∧ R) := by
  obtain ⟨ha, hp⟩ := h
  obtain ⟨hb, hr⟩ := k
  refine ⟨na ha hb, fun e => ?_⟩
  obtain ⟨ea, eb⟩ := sumZero ha hb e
  exact ⟨hp ea, hr eb⟩

theorem weight (b : Int) {a : Int} (h : Pos a) : Controls (a*sq b) (b = 0) :=
  ⟨np (weaken h) (sn b), weightZero h⟩

theorem energyControl (t : V) : Controls (energy t) (t = origin) := by
  have h := combine (combine (combine (combine (combine (combine (combine (combine (combine
    (weight t.a (show Pos 150 from ⟨149,rfl⟩)) (weight t.b (show Pos 10 from ⟨9,rfl⟩)))
    (weight t.c (show Pos 690 from ⟨689,rfl⟩))) (weight t.d (show Pos 230 from ⟨229,rfl⟩)))
    (weight t.e (show Pos 6 from ⟨5,rfl⟩))) (weight t.f (show Pos 6 from ⟨5,rfl⟩)))
    (weight t.g (show Pos 6 from ⟨5,rfl⟩))) (weight t.h (show Pos 6 from ⟨5,rfl⟩)))
    (weight t.i (show Pos 6 from ⟨5,rfl⟩))) (weight t.j (show Pos 6 from ⟨5,rfl⟩))
  refine ⟨h.1, fun e => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩,g⟩,i⟩,j⟩,k⟩,l⟩ := h.2 e
  change Ten.mk t.a t.b t.c t.d t.e t.f t.g t.h t.i t.j = origin
  rw [a,b,c,d,f,g,i,j,k,l]
  rfl

theorem kill {a b : Int} (h : Pos a) (k : a*b = 0) : b = 0 := by
  apply weightZero h
  change a*(b*b) = 0
  rw [← ma,k,zm]

theorem inverseTriple (b c d : Int) (h : b+c+d = 0) (i : b-c = 0)
    (j : b+c-2*d = 0) : b = 0 ∧ c = 0 ∧ d = 0 := by
  let x := Expr.var 0
  let y := Expr.var 1
  let z := Expr.var 2
  have u : 6*b = 2*(b+c+d)+3*(b-c)+(b+c-2*d) :=
    reflect [b,c,d] (6*x) (2*(x+y+z)+3*(x-y)+(x+y-2*z)) (by decide +kernel)
  have v : 6*c = 2*(b+c+d)-3*(b-c)+(b+c-2*d) :=
    reflect [b,c,d] (6*y) (2*(x+y+z)-3*(x-y)+(x+y-2*z)) (by decide +kernel)
  have w : 3*d = (b+c+d)-(b+c-2*d) :=
    reflect [b,c,d] (3*z) ((x+y+z)-(x+y-2*z)) (by decide +kernel)
  rw [h,i,j] at u v
  rw [h,j] at w
  exact ⟨kill ⟨5,rfl⟩ u, kill ⟨5,rfl⟩ v, kill ⟨2,rfl⟩ w⟩

theorem invert (v : V) (h : factors v = origin) : v = origin := by
  cases v with
  | mk a b c d e f g i j k =>
    obtain ⟨ha,hb,hc,hd,he,hf,hg,hi,hj,hk⟩ := Ten.mk.inj h
    obtain ⟨rfl,rfl,rfl⟩ := inverseTriple b c d hb hc hd
    change e = 0 at he
    change f = 0 at hf
    change g = 0 at hg
    subst e f g
    change a + 0 = 0 at ha
    rw [az] at ha
    change 0 + 5*i = 0 at hi
    change 0 + 5*j = 0 at hj
    change 0 + 5*k = 0 at hk
    rw [za] at hi hj hk
    rw [ha,kill ⟨4,rfl⟩ hi,kill ⟨4,rfl⟩ hj,kill ⟨4,rfl⟩ hk]
    rfl

def PSD (l : Moment) := ∀ v : V, 0 ≤ gram l v

theorem positive : PSD table := by
  intro v
  apply nn
  apply unscale (show Pos 30 from ⟨29,rfl⟩)
  rw [ldl]
  exact (energyControl _).1

theorem definite (v : V) : gram table v = 0 ↔ v = origin := by
  constructor
  · intro h
    apply invert
    apply (energyControl _).2
    rw [← ldl,h,mz]
  · intro h
    rw [h]
    rfl

end VergeCore.Quartic
