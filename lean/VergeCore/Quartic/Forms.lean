import VergeCore.Quartic.Polynomial

namespace VergeCore.Quartic
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def Q (w x y z : Int) :=
  sq (sq w) + sq x*sq y + sq y*sq z + sq z*sq x - 4*w*x*y*z

def S (w x y z : Int) := sq w + sq x + sq y + sq z

def double {α : Type} [Mul α] (a : α) := a*a

theorem unsigned (w x y z : Int) :
    sq (sq w - x*y) + sq z*sq (y-x) + 2*x*y*sq (w-z) = Q w x y z := by
  let a := Expr.var 0
  let b := Expr.var 1
  let c := Expr.var 2
  let d := Expr.var 3
  exact reflect [w,x,y,z]
    (double (a*a-b*c)+d*d*double (c-b)+2*b*c*double (a-d))
    (double (a*a)+b*b*(c*c)+c*c*(d*d)+d*d*(b*b)-4*a*b*c*d) (by decide +kernel)

theorem absolute (w x y z : Int) :
    sq (sq w - mag x*mag y) + sq z*sq (mag y-mag x) +
      2*mag x*mag y*sq (mag w-mag z) =
    sq (sq w) + sq x*sq y + sq y*sq z + sq z*sq x - 4*mag w*mag x*mag y*mag z := by
  rw [squares w, squares x, squares y, squares z]
  exact unsigned _ _ _ _

theorem magMul (a b : Int) : mag (a*b) = mag a * mag b := by
  have h (n : Nat) : mag (Int.negOfNat n) = Int.ofNat n := by cases n <;> rfl
  cases a <;> cases b
  · rfl
  · exact h _
  · exact h _
  · rfl

theorem magDiff (a : Int) : NN (mag a - a) := by
  cases a with
  | ofNat n =>
    change NN (Int.ofNat n + -Int.ofNat n)
    rw [cancel]
    exact .mk 0
  | negSucc => exact .mk _

theorem telescope (a b c : Int) : a-b+(b-c) = a-c := by
  change a + -b + (b + -c) = _
  rw [← assoc, assoc a, comm (-b), cancel, az]
  rfl

theorem nonnegative (w x y z : Int) : 0 ≤ Q w x y z := by
  have t := na (na (sn (sq w - mag x*mag y)) (np (sn z) (sn (mag y-mag x))))
    (np (np (np (.mk 2) (.mk x.natAbs)) (.mk y.natAbs)) (sn (mag w-mag z)))
  change NN (sq (sq w - mag x*mag y) + sq z*sq (mag y-mag x) +
    2*mag x*mag y*sq (mag w-mag z)) at t
  rw [absolute] at t
  have h := magDiff (4*w*x*y*z)
  rw [magMul, magMul, magMul, magMul, show mag 4 = 4 from rfl] at h
  have k := na t h
  rw [telescope] at k
  exact nn k

theorem radiusPositive (w x y z : Int) (h : w ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    Pos (S w x y z) := by
  rcases h with h|h|h|h
  · exact pa (pa (pa (sp h) (sn x)) (sn y)) (sn z)
  · exact pa (pa (ap (sn w) (sp h)) (sn y)) (sn z)
  · exact pa (ap (na (sn w) (sn x)) (sp h)) (sn z)
  · exact ap (na (na (sn w) (sn x)) (sn y)) (sp h)

theorem strict (w x y z p d : Int) (hp : 0 < p) (hd : 0 < d)
    (h : w ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < p*sq (S w x y z) ∧ p*sq (S w x y z) ≤ d*Q w x y z + p*sq (S w x y z) := by
  have t := radiusPositive _ _ _ _ h
  refine ⟨pp (pm (fromPos hp) (pm t t)), ?_⟩
  change NN (d*Q w x y z + p*sq (S w x y z) + -(p*sq (S w x y z)))
  rw [assoc, cancel, az]
  exact np (weaken (fromPos hd)) (fromNN (nonnegative _ _ _ _))

theorem zeros (w x y z : Int) (a : sq w = 1) (b : sq x = 1) (c : sq y = 1)
    (d : sq z = 1) (e : w*x*y*z = 1) : S w x y z = 4 ∧ Q w x y z = 0 := by
  unfold S Q
  rw [a,b,c,d,ma 4,ma 4,ma 4,e]
  exact ⟨rfl,rfl⟩

theorem sliceZero (w x y : Int) : Q w x y 0 = sq (sq w) + sq (x*y) := by
  unfold Q
  rw [show sq 0 = 0 from rfl, mz, zm, mz, az, az]
  change (sq (sq w) + sq x * sq y) + 0 = _
  unfold sq
  rw [az, ma x x, ← ma x y y, ← ma x (x*y), mc x (x*y), ma (x*y)]

theorem sliceWX (x y z : Int) : Q x x y z = sq (sq x-y*z) + sq (x*(y-z)) := by
  let a := Expr.var 0
  let b := Expr.var 1
  let c := Expr.var 2
  exact reflect [x,y,z]
    (double (a*a)+a*a*(b*b)+b*b*(c*c)+c*c*(a*a)-4*a*a*b*c)
    (double (a*a-b*c)+double (a*(b-c))) (by decide +kernel)

theorem sliceYZ (w x y : Int) : Q w x y y = sq (sq w-sq y) + 2*sq (y*(w-x)) := by
  let a := Expr.var 0
  let b := Expr.var 1
  let c := Expr.var 2
  exact reflect [w,x,y]
    (double (a*a)+b*b*(c*c)+c*c*(c*c)+c*c*(b*b)-4*a*b*c*c)
    (double (a*a-c*c)+2*double (c*(a-b))) (by decide +kernel)

def block {α : Type} [Mul α] [Sub α] [Add α] (w x y z : α) :=
  let a := x*w*w-w*y*z
  let b := x*y*y-w*y*z
  let c := x*z*z-w*y*z
  double a + double b + double c + double (a-b) + double (a-c) + double (b+c)

theorem sextic (w x y z : Int) :
    3*(S w x y z*Q w x y z) = 3*sq (w*w*w-x*y*z) +
      block w x y z + block w y z x + block w z x y := by
  let a := Expr.var 0
  let b := Expr.var 1
  let c := Expr.var 2
  let d := Expr.var 3
  exact reflect [w,x,y,z]
    (3*((a*a+b*b+c*c+d*d)*(double (a*a)+b*b*(c*c)+c*c*(d*d)+d*d*(b*b)-4*a*b*c*d)))
    (3*double (a*a*a-b*c*d)+block a b c d+block a c d b+block a d b c)
    (by decide +kernel)

def cubicSquares {α : Type} [Mul α] [Add α] [Sub α] [OfNat α 6] (x y z : α) :=
  6*(double (x+y*z)+double (y+z*x)+double (z+x*y)) +
    double (x*x-y*y)+double (y*y-z*z)+double (z*z-x*x)

theorem cubic (x y z : Int) :
    cubicSquares x y z = 36*(1+x*y*z) + (sq x+sq y+sq z-3)*(2*(sq x+sq y+sq z)+12) := by
  let a := Expr.var 0
  let b := Expr.var 1
  let c := Expr.var 2
  let r := a*a+b*b+c*c
  exact reflect [x,y,z] (cubicSquares a b c) (36*(1+a*b*c)+(r-3)*(2*r+12))
    (by decide +kernel)

theorem cubicBound (x y z : Int) (h : sq x+sq y+sq z = 3) : -1 ≤ x*y*z := by
  have k : NN (cubicSquares x y z) :=
    na (na (na (np (.mk 6) (na (na (sn _) (sn _)) (sn _))) (sn _)) (sn _)) (sn _)
  rw [cubic,h,show (3:Int)-3 = 0 from rfl,zm,az,comm 1] at k
  exact unscale (show Pos 36 from ⟨35,rfl⟩) k

theorem cubicHit : cubicSquares (-1:Int) 1 1 = 0 ∧ (-1:Int)*1*1 = -1 := ⟨rfl,rfl⟩

end VergeCore.Quartic
