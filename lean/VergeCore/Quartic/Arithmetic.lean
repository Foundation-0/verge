import VergeCore.SignedArith

/- Transport the constructive pair arithmetic to the native Int operations. -/
namespace VergeCore.Quartic

def enc : Int → Z
  | .ofNat n => ⟨n,0⟩
  | .negSucc n => ⟨0,n+1⟩

theorem faithful {a b : Int} (h : (enc a).eq (enc b)) : a = b := by
  unfold Z.eq at h
  cases a <;> cases b
  · exact congrArg Int.ofNat h
  · contradiction
  · contradiction
  · change 0 + (_+1) = 0 + (_+1) at h
    rw [Nat.zero_add, Nat.zero_add] at h
    exact congrArg Int.negSucc (Nat.succ.inj h.symm)

theorem diff (a b : Nat) : (enc (Int.subNatNat a b)).eq ⟨a,b⟩ := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b =>
      unfold Int.subNatNat
      rw [Nat.zero_sub]
      rfl
  | succ a ih =>
    cases b with
    | zero =>
      unfold Int.subNatNat
      rw [Nat.zero_sub]
      rfl
    | succ b =>
      have h := ih b
      unfold Z.eq at *
      unfold Int.subNatNat at *
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
      exact (congrArg Nat.succ h).trans (Nat.succ_add a _).symm

theorem plus (a b : Int) : (enc (a+b)).eq ((enc a).add (enc b)) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat => rfl
    | negSucc b =>
      change (enc (Int.subNatNat a (b+1))).eq ⟨a,0+(b+1)⟩
      rw [Nat.zero_add]
      exact diff _ _
  | negSucc a =>
    cases b with
    | ofNat b =>
      change (enc (Int.subNatNat b (a+1))).eq ⟨0+b,a+1⟩
      rw [Nat.zero_add]
      exact diff _ _
    | negSucc b =>
      change 0 + ((a+1)+(b+1)) = 0 + ((a+b)+1+1)
      rw [Nat.succ_add]
      rfl

theorem negNat (a : Nat) : enc (Int.negOfNat a) = ⟨0,a⟩ := by cases a <;> rfl

theorem times (a b : Int) : (enc (a*b)).eq ((enc a).mul (enc b)) := by
  cases a <;> cases b
  · rename_i a b
    change a*b + (a*0+0*b) = a*b+0*0+0
    rw [Nat.zero_mul]
    rfl
  · rename_i a b
    change (enc (Int.negOfNat (a*(b+1)))).eq ⟨a*0+0*(b+1),a*(b+1)+0*0⟩
    rw [negNat, Nat.zero_mul]
    rfl
  · rename_i a b
    change (enc (Int.negOfNat ((a+1)*b))).eq ⟨0*b+(a+1)*0,0*0+(a+1)*b⟩
    rw [negNat, Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add]
    rfl
  · rename_i a b
    change (a+1)*(b+1) + (0*(b+1)+(a+1)*0) = 0*0+(a+1)*(b+1)+0
    rw [Nat.zero_mul, Nat.zero_add, Nat.zero_mul, Nat.zero_add]
    rfl

theorem negation (a : Int) : enc (-a) = (enc a).neg := by
  cases a with
  | ofNat a => exact negNat a
  | negSucc => rfl

theorem assoc (a b c : Int) : a+b+c = a+(b+c) :=
  faithful (Z.eq_trans (Z.eq_trans (plus _ _) (Z.eq_add (plus a b) (Z.eq_refl _)))
    (Z.eq_trans (Z.add_assoc _ _ _) (Z.eq_symm (Z.eq_trans (plus _ _) (Z.eq_add (Z.eq_refl _) (plus b c))))))

theorem comm (a b : Int) : a+b = b+a :=
  faithful (Z.eq_trans (plus a b) (Z.eq_trans (Z.add_comm _ _) (Z.eq_symm (plus b a))))

theorem az (a : Int) : a+0 = a := faithful (Z.eq_trans (plus a 0) (Z.add_zero _))
theorem za (a : Int) : 0+a = a := (comm _ _).trans (az _)
theorem cancel (a : Int) : a + -a = 0 := by
  apply faithful
  apply Z.eq_trans (plus _ _)
  rw [negation]
  exact Z.add_neg_cancel _

theorem ma (a b c : Int) : a*b*c = a*(b*c) :=
  faithful (Z.eq_trans (Z.eq_trans (times _ _) (Z.eq_mul (times a b) (Z.eq_refl _)))
    (Z.eq_trans (Z.mul_assoc _ _ _) (Z.eq_symm (Z.eq_trans (times _ _) (Z.eq_mul (Z.eq_refl _) (times b c))))))

theorem mc (a b : Int) : a*b = b*a :=
  faithful (Z.eq_trans (times a b) (Z.eq_trans (Z.mul_comm _ _) (Z.eq_symm (times b a))))

theorem mo (a : Int) : a*1 = a := faithful (Z.eq_trans (times a 1) (Z.mul_one _))
theorem mz (a : Int) : a*0 = 0 := faithful (Z.eq_trans (times a 0) (Z.mul_zero _))
theorem zm (a : Int) : 0*a = 0 := (mc _ _).trans (mz _)
theorem dist (a b c : Int) : (a+b)*c = a*c+b*c :=
  faithful (Z.eq_trans (Z.eq_trans (times _ _) (Z.eq_mul (plus a b) (Z.eq_refl _)))
    (Z.eq_trans (Z.add_mul _ _ _) (Z.eq_symm (Z.eq_trans (plus _ _) (Z.eq_add (times a c) (times b c))))))

theorem rd (a b c : Int) : a*(b+c) = a*b+a*c := by
  rw [mc, dist, mc b, mc c]

theorem nm (a : Int) : -1*a = -a := by
  apply faithful
  apply Z.eq_trans (times _ _)
  rw [negation, negation]
  exact Z.eq_trans (Z.mul_neg_left _ _) (Z.eq_neg (Z.one_mul _))

abbrev NN := Int.NonNeg
def Pos (a : Int) := ∃ n : Nat, a = .ofNat (n+1)
def sq (a : Int) := a*a
def mag (a : Int) := Int.ofNat a.natAbs

theorem nn {a : Int} (h : NN a) : 0 ≤ a := by
  change NN (a+0)
  rw [az]
  exact h

theorem fromNN {a : Int} (h : 0 ≤ a) : NN a := by
  change NN (a+0) at h
  rw [az] at h
  exact h

theorem pp {a : Int} (h : Pos a) : 0 < a := by
  obtain ⟨n,rfl⟩ := h
  change NN (Int.subNatNat (n+1) 1)
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ, Nat.zero_sub]
  exact .mk _

theorem fromPos {a : Int} (h : 0 < a) : Pos a := by
  change NN (a + -1) at h
  generalize he : a + -1 = b at h
  cases h with
  | mk n =>
    refine ⟨n, ?_⟩
    have t := congrArg (fun u : Int => u+1) he
    change a + -1 + 1 = Int.ofNat (n+1) at t
    rw [assoc, show (-1:Int)+1 = 0 from rfl, az] at t
    exact t

theorem weaken {a : Int} (h : Pos a) : NN a := by
  obtain ⟨n,rfl⟩ := h
  exact .mk _

theorem pa {a b : Int} (h : Pos a) (k : NN b) : Pos (a+b) := by
  obtain ⟨n,rfl⟩ := h
  cases k with
  | mk m => exact ⟨n+m, congrArg Int.ofNat (Nat.succ_add n m)⟩

theorem ap {a b : Int} (h : NN a) (k : Pos b) : Pos (a+b) := by
  rw [comm]
  exact pa k h

theorem na {a b : Int} (h : NN a) (k : NN b) : NN (a+b) := by
  cases h
  cases k
  exact .mk _

theorem np {a b : Int} (h : NN a) (k : NN b) : NN (a*b) := by
  cases h
  cases k
  exact .mk _

theorem pm {a b : Int} (h : Pos a) (k : Pos b) : Pos (a*b) := by
  obtain ⟨n,rfl⟩ := h
  obtain ⟨m,rfl⟩ := k
  exact ⟨(n+1)*m+n,rfl⟩

theorem nz {a : Int} (h : Pos a) : a ≠ 0 := by
  obtain ⟨n,rfl⟩ := h
  intro e
  cases e

theorem squares (a : Int) : sq a = sq (mag a) := by cases a <;> rfl
theorem sn (a : Int) : NN (sq a) := by rw [squares]; exact .mk _
theorem sp {a : Int} (h : a ≠ 0) : Pos (sq a) := by
  rw [squares]
  have hp : Pos (mag a) := by
    cases a with
    | negSucc n => exact ⟨n,rfl⟩
    | ofNat n =>
      cases n with
      | zero => exact False.elim (h rfl)
      | succ n => exact ⟨n,rfl⟩
  exact pm hp hp

theorem splitSign (a : Int) : NN a ∨ Pos (-a) := by
  cases a with
  | ofNat => exact .inl (.mk _)
  | negSucc n => exact .inr ⟨n,rfl⟩

theorem incompatible {a : Int} (h : NN a) (k : Pos (-a)) : False := by
  have t := ap h k
  rw [cancel] at t
  exact nz t rfl

theorem unscale {a b : Int} (h : Pos a) (k : NN (a*b)) : NN b := by
  cases splitSign b with
  | inl t => exact t
  | inr t =>
    have u := ap k (pm h t)
    rw [← rd, cancel, mz] at u
    exact False.elim (nz u rfl)

theorem sumZero {a b : Int} (h : NN a) (k : NN b) (e : a+b = 0) : a = 0 ∧ b = 0 := by
  cases h with
  | mk n =>
    cases k with
    | mk m =>
      cases m with
      | succ m => exact False.elim (nz (show Pos (Int.ofNat n + Int.ofNat (m+1)) from ⟨n+m,rfl⟩) e)
      | zero => exact ⟨e,rfl⟩

theorem weightZero {a b : Int} (h : Pos a) (e : a*sq b = 0) : b = 0 := by
  cases decEq b 0 with
  | isTrue t => exact t
  | isFalse t => exact False.elim (nz (pm h (sp t)) e)

end VergeCore.Quartic
