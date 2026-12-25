import VergeCore.Quartic.Moment

namespace VergeCore.Quartic
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

/-- Sorted index lists identify monomials. Odd moments vanish by antipodal symmetry. -/
def lift (l : Moment) (m : Mon) :=
  if m.length = 0 then mass l else if m.length = 2 then lower l m
  else if m.length = 4 then l m else 0

structure Linear where
  w : Int
  x : Int
  y : Int
  z : Int

structure Quad where
  u : Int
  r : Linear
  v : V

def lin (r : Linear) (l : Moment) :=
  r.w*l [0]+r.x*l [1]+r.y*l [2]+r.z*l [3]

def ideal (l : Moment) (q : Quad) :=
  let diffM := fun m => l m - lower l m
  q.u*diffM [] + lin q.r diffM + dot q.v diffM

theorem annihilate (l : Moment) (q : Quad) : ideal (lift l) q = 0 := by
  unfold ideal lin dot
  dsimp only
  have t (m : Mon) (e : lift l m = lower (lift l) m) :
      lift l m - lower (lift l) m = 0 := by
    rw [e]
    exact cancel _
  rw [t [] rfl,t [0] rfl,t [1] rfl,t [2] rfl,t [3] rfl,
      t [0,0] rfl,t [1,1] rfl,t [2,2] rfl,t [3,3] rfl,
      t [0,1] rfl,t [0,2] rfl,t [0,3] rfl,t [1,2] rfl,t [1,3] rfl,t [2,3] rfl]
  repeat rw [mz]
  rfl

def shift (u : Int) (v : V) : V :=
  ⟨v.a+u,v.b+u,v.c+u,v.d+u,v.e,v.f,v.g,v.h,v.i,v.j⟩

def augmented (l : Moment) (u : Int) (v : V) :=
  u*(u*l [] + dot v l) + dot v fun m =>
    u*l m + dot v fun n => l (merge m n)

theorem shiftDot (u : Int) (v : V) (l : Moment) :
    dot (shift u v) l = u*trace4 l + dot v l := by
  have h (a b c d x y z t : Int) :
      (a+u)*x+(b+u)*y+(c+u)*z+(d+u)*t =
      u*(x+y+z+t)+(a*x+b*y+c*z+d*t) := by
    let i := Expr.var 0
    let j := Expr.var 1
    let k := Expr.var 2
    let m := Expr.var 3
    let p := Expr.var 4
    let q := Expr.var 5
    let r := Expr.var 6
    let s := Expr.var 7
    let e := Expr.var 8
    exact reflect [a,b,c,d,x,y,z,t,u]
      ((i+e)*p+(j+e)*q+(k+e)*r+(m+e)*s)
      (e*(p+q+r+s)+(i*p+j*q+k*r+m*s)) (by decide +kernel)
  unfold dot shift trace4
  dsimp only
  rw [h]
  repeat rw [assoc]

theorem dotAdd (v : V) (l k : Moment) :
    dot v (fun m => l m+k m) = dot v l + dot v k := by
  unfold dot
  repeat rw [rd]
  have swap (a b c d : Int) : a+b+(c+d) = a+c+(b+d) := by
    rw [assoc, ← assoc b, comm b, assoc c, assoc]
  have step {x a b : Int} (c d : Int) (h : x = a+b) : x+(c+d) = a+c+(b+d) := by
    rw [h,swap]
  repeat apply step
  rfl

theorem dotCongr (v : V) (l k : Moment) (h : ∀ m, l m = k m) : dot v l = dot v k := by
  unfold dot
  repeat rw [h]

theorem collapse (l : Moment) (u : Int) (v : V) :
    augmented (lift l) u v = gram l (shift u v) := by
  let rowM := fun m n => l (merge m n)
  let f := fun m => u*lower l m + dot v (rowM m)
  have t : trace4 f = u*mass l + dot v (lower l) := by
    have d : dot v (lower l) =
        dot v (rowM [0,0])+dot v (rowM [1,1])+dot v (rowM [2,2])+dot v (rowM [3,3]) := by
      rw [← dotAdd, ← dotAdd, ← dotAdd]
      rfl
    rw [d]
    unfold mass trace4 f
    have swap (a b c d : Int) : a+b+(c+d) = a+c+(b+d) := by
      rw [assoc, ← assoc b, comm b, assoc c, assoc]
    rw [rd,rd u,rd u]
    rw [swap (u*lower l [0,0]) (dot v (rowM [0,0])),
        swap (_+_) (_+_) (u*lower l [2,2]),swap (_+_) (_+_) (u*lower l [3,3])]
  have e : gram l (shift u v) = dot (shift u v) f :=
    dotCongr _ _ _ (fun m => shiftDot u v (rowM m))
  rw [e,shiftDot,t]
  rfl

theorem augmentedPSD (l : Moment) (h : PSD l) (u : Int) (v : V) :
    0 ≤ augmented (lift l) u v := by
  rw [collapse]
  exact h _

theorem nullspace (u : Int) (v : V) :
    augmented (lift table) u v = 0 ↔ v = ⟨-u,-u,-u,-u,0,0,0,0,0,0⟩ := by
  rw [collapse]
  apply Iff.trans (definite _)
  have undo (a : Int) : a+u = 0 → a = -u := by
    intro h
    have t := congrArg (fun b => b + -u) h
    change a+u + -u = 0 + -u at t
    rw [assoc,cancel,az,za] at t
    exact t
  constructor
  · intro h
    obtain ⟨a,b,c,d,e,f,g,i,j,k⟩ := Ten.mk.inj h
    change Ten.mk v.a v.b v.c v.d v.e v.f v.g v.h v.i v.j = _
    rw [undo _ a,undo _ b,undo _ c,undo _ d,e,f,g,i,j,k]
  · intro h
    rw [h]
    unfold shift
    dsimp only
    rw [comm (-u),cancel]
    rfl

def oddGram (l : Moment) (r : Linear) :=
  lin r fun m => lin r fun n => l (merge m n)

def mixed (l : Moment) (q : Quad) :=
  q.u * lin q.r l + dot q.v fun m => lin q.r fun n => l (merge m n)

def squareAt (l : Moment) (q : Quad) :=
  augmented l q.u q.v + oddGram l q.r + 2*mixed l q

theorem crossZero (l : Moment) (q : Quad) : mixed (lift l) q = 0 := by
  let z : Moment := fun _ => 0
  have t : lin q.r z = 0 := by
    unfold lin z
    repeat rw [mz]
    rfl
  change q.u * lin q.r z + dot q.v (fun _ => lin q.r z) = 0
  rw [t]
  unfold dot
  repeat rw [mz]
  rfl

theorem oddDiagonal (r : Linear) : oddGram (lift table) r =
    sq r.w*35+sq r.x*71+sq r.y*71+sq r.z*71 := by
  let a := Expr.var 0
  let b := Expr.var 1
  let c := Expr.var 2
  let d := Expr.var 3
  unfold oddGram lin
  change r.w*(r.w*35+r.x*0+r.y*0+r.z*0)+r.x*(r.w*0+r.x*71+r.y*0+r.z*0)+
    r.y*(r.w*0+r.x*0+r.y*71+r.z*0)+r.z*(r.w*0+r.x*0+r.y*0+r.z*71) = _
  repeat rw [mz]
  repeat rw [az]
  repeat rw [za]
  exact reflect [r.w,r.x,r.y,r.z]
    (a*(a*35)+b*(b*71)+c*(c*71)+d*(d*71))
    (a*a*35+b*b*71+c*c*71+d*d*71) (by decide +kernel)

theorem spherePSD (q : Quad) : 0 ≤ squareAt (lift table) q := by
  unfold squareAt
  rw [oddDiagonal,crossZero,mz,az]
  exact nn (na (fromNN (augmentedPSD table positive _ _))
    (na (na (na (np (sn _) (.mk 35)) (np (sn _) (.mk 71)))
      (np (sn _) (.mk 71))) (np (sn _) (.mk 71))))

def sumAt {α : Type} (f : α → Int) (xs : List α) := xs.foldr (fun x y => f x+y) 0

theorem sumNN {α : Type} (f : α → Int) (h : ∀ x, 0 ≤ f x) (xs : List α) :
    0 ≤ sumAt f xs := by
  induction xs with
  | nil => exact nn (.mk 0)
  | cons x xs ih => exact nn (na (fromNN (h x)) (fromNN ih))

theorem sos (l : Moment) (h : PSD l) (xs : List V) : 0 ≤ sumAt (gram l) xs :=
  sumNN _ h xs

/-- Coefficient equality tested against every monomial weight function. -/
def Represents (d p : Int) (xs : List V) :=
  ∀ l : Moment, d*qMoment l + p*mass l = sumAt (gram l) xs

theorem separate (d p : Int) (h : Pos (-(d*qMoment table+p*mass table))) (xs : List V) :
    ¬ Represents d p xs := by
  intro e
  have t := fromNN (sos table positive xs)
  rw [← e table] at t
  exact incompatible t h

theorem scaledSeparation (k : Int) (hk : 0 < k) (xs : List V) :
    ¬ Represents (k*32) k xs ∧ ¬ Represents k 0 xs := by
  constructor
  · apply separate
    rw [ma, ← rd, ← nm, ← ma, mc (-1), ma, nm]
    exact pm (fromPos hk) ⟨7,rfl⟩
  · apply separate
    rw [zm, az, ← nm, ← ma, mc (-1), ma, nm]
    exact pm (fromPos hk) ⟨7,rfl⟩

theorem persistent (xs : List V) : ¬ Represents 32 1 xs :=
  separate _ _ ⟨7,rfl⟩ xs

theorem original (xs : List V) : ¬ Represents 1 0 xs :=
  separate _ _ ⟨7,rfl⟩ xs

def Certificate (d g : Int) (xs : List Quad) (q : Quad) :=
  ∀ l : Moment, d*qMoment l - g*l [] = sumAt (squareAt l) xs + ideal l q

theorem negative {a : Int} (h : ¬ NN a) : a < 0 := by
  cases a with
  | ofNat => exact False.elim (h (.mk _))
  | negSucc n =>
    change NN (0 + -(Int.subNatNat 1 (n+1)))
    rw [za]
    cases n with
    | zero => exact .mk 0
    | succ n =>
      unfold Int.subNatNat
      rw [Nat.succ_sub_succ]
      exact .mk _

theorem gap (d g : Int) (hd : 0 < d) (xs : List Quad) (q : Quad)
    (h : Certificate d g xs q) :
    g*mass table ≤ d*qMoment table ∧ d*qMoment table < 0 ∧ g < 0 := by
  have t := fromNN (sumNN _ spherePSD xs)
  have e := h (lift table)
  rw [annihilate,az] at e
  rw [← e] at t
  change NN (d*qMoment table + -(g*mass table)) at t
  have k : Pos (-(d*qMoment table)) := by
    rw [← nm, ← ma, mc (-1), ma, nm]
    exact pm (fromPos hd) ⟨7,rfl⟩
  have bad := fun h => incompatible h k
  refine ⟨t,negative bad,negative (fun hg => bad ?_)⟩
  have u := na t (np hg (show NN (mass table) from .mk 248))
  rw [assoc,comm (-(g*mass table)),cancel,az] at u
  exact u

end VergeCore.Quartic
