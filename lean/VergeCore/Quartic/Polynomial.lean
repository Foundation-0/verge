import VergeCore.Quartic.Arithmetic

/- Sparse polynomial reflection. The kernel computes both normal forms.
   Soundness only needs each insertion to preserve evaluation. -/
namespace VergeCore.Quartic

abbrev Mon := List Nat
abbrev Poly := List (Mon × Int)
abbrev Env := List Int

def value : Env → Nat → Int
  | [], _ => 0
  | a::_, 0 => a
  | _::v, i+1 => value v i
def prod (v : Env) : Mon → Int
  | [] => 1
  | i::m => value v i * prod v m

def insertVar (i : Nat) : Mon → Mon
  | [] => [i]
  | j::m => if i ≤ j then i::j::m else j::insertVar i m

def merge (m n : Mon) := m.foldr insertVar n

theorem insertProd (v : Env) (i : Nat) (m : Mon) :
    prod v (insertVar i m) = value v i * prod v m := by
  induction m with
  | nil => rfl
  | cons j m ih =>
    change prod v (if i ≤ j then i::j::m else j::insertVar i m) = _
    by_cases h : i ≤ j
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
      change value v j * prod v (insertVar i m) = value v i * (value v j * prod v m)
      rw [ih, ← ma, mc (value v j), ma]

theorem mergeProd (v : Env) (m n : Mon) : prod v (merge m n) = prod v m * prod v n := by
  induction m with
  | nil => exact ((mc 1 _).trans (mo _)).symm
  | cons i m ih =>
    change prod v (insertVar i (merge m n)) = value v i * prod v m * prod v n
    rw [insertProd, ih, ma]

def eval (v : Env) : Poly → Int
  | [] => 0
  | (m,a)::p => a * prod v m + eval v p

theorem evalCons (v : Env) (m : Mon) (a : Int) (p : Poly) :
    eval v ((m,a)::p) = a * prod v m + eval v p := rfl

def put (m : Mon) (a : Int) : Poly → Poly
  | [] => [(m,a)]
  | (n,b)::p =>
    if m = n then
      if a+b = 0 then p else (m,a+b)::p
    else if m < n then (m,a)::(n,b)::p else (n,b)::put m a p

theorem putEval (v : Env) (m : Mon) (a : Int) (p : Poly) :
    eval v (put m a p) = a * prod v m + eval v p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨n,b⟩ := t
    rw [put]
    by_cases h : m = n
    · rw [ite_eq_left h]
      subst n
      rw [evalCons, ← assoc, ← dist]
      by_cases k : a+b = 0
      · rw [ite_eq_left k, k, zm, za]
      · rw [ite_eq_right k]; rfl
    · rw [ite_eq_right h]
      by_cases k : m < n
      · rw [ite_eq_left k]; rfl
      · rw [ite_eq_right k, evalCons, ih, evalCons, ← assoc, comm (b * _), assoc]

def addP (p q : Poly) := p.foldr (fun t => put t.1 t.2) q
def row (m : Mon) (a : Int) (q : Poly) : Poly :=
  q.map (fun t => (merge m t.1, a*t.2))
def mulP (p q : Poly) : Poly := p.foldr (fun t => addP (row t.1 t.2 q)) []

theorem addEval (v : Env) (p q : Poly) : eval v (addP p q) = eval v p + eval v q := by
  induction p with
  | nil => exact (za _).symm
  | cons t p ih =>
    obtain ⟨m,a⟩ := t
    change eval v (put m a (addP p q)) = _
    rw [putEval, ih, evalCons, assoc]

theorem rowEval (v : Env) (m : Mon) (a : Int) (q : Poly) :
    eval v (row m a q) = a * prod v m * eval v q := by
  induction q with
  | nil => exact (mz _).symm
  | cons t q ih =>
    obtain ⟨n,b⟩ := t
    change a*b * prod v (merge m n) + eval v (row m a q) = _
    rw [mergeProd, ih, evalCons, rd, ← ma, ma a b, mc b (prod v m), ← ma, ma (a * prod v m)]

theorem mulEval (v : Env) (p q : Poly) : eval v (mulP p q) = eval v p * eval v q := by
  induction p with
  | nil => exact (zm _).symm
  | cons t p ih =>
    obtain ⟨m,a⟩ := t
    change eval v (addP (row m a q) (mulP p q)) = _
    rw [addEval, rowEval, ih, evalCons, dist]

inductive Expr where
  | con (a : Int)
  | var (i : Nat)
  | add (a b : Expr)
  | mul (a b : Expr)
  | sub (a b : Expr)

instance : Add Expr := ⟨.add⟩
instance : Mul Expr := ⟨.mul⟩
instance : Sub Expr := ⟨.sub⟩
instance {n : Nat} : OfNat Expr n := ⟨.con (.ofNat n)⟩

def run (v : Env) : Expr → Int
  | .con a => a
  | .var i => value v i
  | .add a b => run v a + run v b
  | .mul a b => run v a * run v b
  | .sub a b => run v a - run v b

def norm : Expr → Poly
  | .con a => [([],a)]
  | .var i => [([i],1)]
  | .add a b => addP (norm a) (norm b)
  | .mul a b => mulP (norm a) (norm b)
  | .sub a b => addP (norm a) (mulP [([],-1)] (norm b))

theorem sound (v : Env) (e : Expr) : eval v (norm e) = run v e := by
  induction e with
  | con a => exact (az (a*1)).trans (mo _)
  | var i =>
    change 1 * (value v i * 1) + 0 = value v i
    rw [az, mo, mc, mo]
  | add a b ha hb => rw [norm, addEval, ha, hb]; rfl
  | mul a b ha hb => rw [norm, mulEval, ha, hb]; rfl
  | sub a b ha hb =>
    rw [norm, addEval, mulEval, ha, hb, show eval v [([],-1)] = -1 from rfl, nm]
    rfl

theorem reflect (v : Env) (a b : Expr) (h : norm a = norm b) : run v a = run v b :=
  (sound v a).symm.trans ((congrArg (eval v) h).trans (sound v b))

end VergeCore.Quartic
