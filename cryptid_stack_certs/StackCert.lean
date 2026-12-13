prelude
import Init.Data.Nat.Basic
import Init.WF
import Init.RCases
import Init.NotationExtra

/- Every time index counts edges. A compressed edge need not have unit
   duration, so the refinement results deliberately quantify the new time. -/
namespace StackCert

section Paths

variable {C : Type} {step block : C → C → Prop} {halt I : C → Prop}
variable {x y z : C} {t k : Nat}

inductive Path (edge : C → C → Prop) : Nat → C → C → Prop where
  | nil (c) : Path edge 0 c c
  | cons {c d e n} : edge c d → Path edge n d e → Path edge (n + 1) c e

def HaltsIn (edge : C → C → Prop) (terminal : C → Prop) (n : Nat) (c : C) :=
  ∃ d, Path edge n c d ∧ terminal d

def Immortal (edge : C → C → Prop) (terminal : C → Prop) (c : C) :=
  ∀ n, ¬ HaltsIn edge terminal n c

theorem preserves (closed : ∀ a b, I a → step a b → I b)
    (p : Path step t x y) (start : I x) : I y := by
  induction p with
  | nil => exact start
  | cons e _ ih => exact ih (closed _ _ start e)

theorem invariant (start : I x) (closed : ∀ a b, I a → step a b → I b)
    (safe : ∀ c, I c → ¬ halt c) : ∀ n, ¬ HaltsIn step halt n x := by
  intro _ h
  obtain ⟨d, p, hd⟩ := h
  exact safe d (preserves closed p start) hd

theorem append (p : Path step k x y) (q : Path step t y z) :
    Path step (t + k) x z := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

theorem expand (refine : ∀ a b, block a b → ∃ n, Path step n a b)
    (p : Path block t x y) : ∃ k, Path step k x y := by
  induction p with
  | nil a => exact ⟨0, .nil a⟩
  | cons e _ ih =>
    obtain ⟨m, left⟩ := refine _ _ e
    obtain ⟨n, right⟩ := ih
    exact ⟨n + m, append left right⟩

theorem compressedImmortal (refine : ∀ a b, block a b → ∃ n, Path step n a b)
    (never : Immortal step halt x) : Immortal block halt x := by
  intro _ h
  obtain ⟨d, p, hd⟩ := h
  obtain ⟨n, q⟩ := expand refine p
  exact never n ⟨d, q, hd⟩

/-- On a deterministic machine with terminal halts, a halting run must
    contain any available prefix. This also rules out skipping over a halt. -/
theorem strip (det : ∀ a b c, step a b → step a c → b = c)
    (stop : ∀ a b, halt a → ¬ step a b)
    (p : Path step k x y) (h : HaltsIn step halt t x) :
    ∃ n, t = n + k ∧ HaltsIn step halt n y := by
  induction p generalizing t with
  | nil => exact ⟨t, rfl, h⟩
  | cons e _ ih =>
    obtain ⟨d, q, hd⟩ := h
    cases q with
    | nil => exact False.elim (stop _ _ hd e)
    | cons f tail =>
      cases det _ _ _ e f
      obtain ⟨n, len, rest⟩ := ih ⟨d, tail, hd⟩
      exact ⟨n, congrArg Nat.succ len, rest⟩

/-- The converse transfer needs progress. At each non-terminal boundary
    we can follow a block which consumes at least one elementary step. -/
theorem expandedImmortal (det : ∀ a b c, step a b → step a c → b = c)
    (stop : ∀ a b, halt a → ¬ step a b)
    (progress : ∀ a, ¬ halt a → ∃ b k, block a b ∧ Path step (k + 1) a b)
    (never : Immortal block halt x) : Immortal step halt x := by
  intro n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    intro h
    obtain ⟨b, m, e, p⟩ := progress x (fun hx => never 0 ⟨x, .nil x, hx⟩)
    obtain ⟨r, len, rest⟩ := strip det stop p h
    have lt : r < n := len.symm ▸ Nat.lt_succ_of_le (Nat.le_add_right r m)
    apply ih r lt _ rest
    intro t bad
    obtain ⟨d, q, hd⟩ := bad
    exact never (t + 1) ⟨d, .cons e q, hd⟩

/-- Index by the ray and its parameter. Two rays can contain the same
    configuration with different ranks, and each edge specifies which
    index to follow. On a deterministic table this witnesses the unique run. -/
theorem ranking {R : Type} (point : R → C) (rank : R → Nat × Nat)
    (progress : ∀ i, ∃ b, step (point i) b ∧
      (halt b ∨ ∃ j, point j = b ∧ Prod.Lex Nat.lt Nat.lt (rank j) (rank i)))
    (start : R) : ∃ n, HaltsIn step halt n (point start) := by
  have wf := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  refine wf.induction (C := fun p => ∀ i, rank i = p →
    ∃ n, HaltsIn step halt n (point i)) (rank start) ?_ start rfl
  intro p ih i eq
  obtain ⟨b, e, outcome⟩ := progress i
  cases outcome with
  | inl done => exact ⟨1, b, .cons e (.nil b), done⟩
  | inr next =>
    obtain ⟨j, rfl, lt⟩ := next
    obtain ⟨n, d, q, hd⟩ := ih (rank j) (eq ▸ lt) j rfl
    exact ⟨n + 1, d, .cons e q, hd⟩

end Paths

/- Positive inputs use the residue branch. Write the signed intercept
   as plus - minus, moving minus to the other side before checking.
   The remainder and exact quotient each have a natural witness. -/
section Rays

theorem mulAssoc (u v w : Nat) : (u * v) * w = u * (v * w) := by
  induction w with
  | zero => rfl
  | succ w ih => rw [Nat.mul_succ, ih, Nat.mul_succ v, Nat.mul_add]

theorem commuteFactors (u v w : Nat) : u * (v * w) = v * (u * w) := by
  rw [← mulAssoc, Nat.mul_comm u v, mulAssoc]

/-- The two counters are run lengths above the protected stack markers.
    One non-final rewrite consumes d input symbols and writes a symbols.
    The final rewrite consumes r and writes c. -/
inductive Rewrite (d r a c : Nat) : Nat × Nat → Nat × Nat → Prop where
  | more {n out} : 0 < n → Rewrite d r a c (n + d, out) (n, out + a)
  | last {out} : r ≤ d → Rewrite d r a c (r, out) (0, out + c)

theorem sweepPath {d r : Nat} (pos : 0 < r) (fits : r ≤ d) (a c t out : Nat) :
    Path (Rewrite d r a c) (t + 1) (r + d * t, out) (0, c + (out + a * t)) := by
  induction t generalizing out with
  | zero =>
    rw [Nat.add_comm c (out + a * 0)]
    exact .cons (.last fits) (.nil _)
  | succ t ih =>
    rw [Nat.mul_succ d, ← Nat.add_assoc r, Nat.mul_succ a,
        Nat.add_comm (a * t) a, ← Nat.add_assoc out]
    exact .cons (.more (Nat.lt_of_lt_of_le pos (Nat.le_add_right r _))) (ih (out + a))

/-- With an initially empty output, the shift intercept is d*c - a*r. -/
theorem lowerSweep (d r a c t : Nat) :
    a * (r + d * t) + d * c = d * (c + a * t) + a * r := by
  rw [Nat.mul_add a, commuteFactors a d, Nat.mul_add d, Nat.add_comm (a * r),
      Nat.add_right_comm, Nat.add_comm (d * (a * t)) (d * c)]

theorem splitIndex {d : Nat} (positive : 0 < d) (k : Nat) :
    ∃ j t, j < d ∧ k = j + d * t := by
  induction k with
  | zero => exact ⟨0, 0, positive, rfl⟩
  | succ k ih =>
    obtain ⟨j, t, small, eq⟩ := ih
    cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt small) with
    | inl lt =>
      exact ⟨j + 1, t, lt, by rw [eq, Nat.succ_add]⟩
    | inr carry =>
      refine ⟨0, t + 1, positive, ?_⟩
      rw [eq, Nat.zero_add, Nat.mul_succ, Nat.add_comm (d * t), ← carry, Nat.succ_add]

variable {S : Type} {step : (S × Nat) → (S × Nat) → Prop}
variable {I : S → Nat → Nat → Prop}

def Covered (rays : S → Nat → Nat → Prop) (x : S × Nat) :=
  ∃ q b m k, rays q b m ∧ x = (q, b + m * k)

/-- One positive slice starts at x and advances by m*d. Its image
    starts at y with stride a*m, contained in the ray (q', B, M).
    The rule hypothesis gives the semantics of the selected row. -/
inductive Slice (edge : (S × Nat) → (S × Nat) → Prop)
    (rays : S → Nat → Nat → Prop) (q : S) (x m d : Nat) : Prop where
  | intro {q' : S} {r u a plus minus y B M v w : Nat}
      (positive : 0 < x) (small : r < d) (guard : x = r + d * u)
      (rule : ∀ n h z, 0 < n → n = r + d * h → a * n + plus = d * z + minus →
        edge (q, n) (q', z))
      (exactAtBase : a * x + plus = d * y + minus)
      (target : rays q' B M) (base : y = B + M * v) (slope : a * m = M * w) :
      Slice edge rays q x m d

theorem sliceSound {q : S} {x m d : Nat} (ok : Slice step I q x m d) (t : Nat) :
    ∃ z, step (q, x + m * (d * t)) z ∧ Covered I z := by
  cases ok with
  | @intro q' r u a plus minus y B M v w pos _ guard rule eq target base slope =>
    refine ⟨(q', y + a * m * t), rule _ (u + m * t) _
      (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)) ?_ ?_,
      q', B, M, v + w * t, target, ?_⟩
    · rw [guard, Nat.mul_add d, Nat.add_assoc, commuteFactors m d]
    · rw [Nat.mul_add a, Nat.add_right_comm, eq, Nat.add_right_comm,
        Nat.mul_add d, commuteFactors m d, commuteFactors a d, mulAssoc]
    · rw [base, slope, Nat.mul_add M, Nat.add_assoc, mulAssoc]

/-- Check singletons directly. For base zero and a positive stride,
    check k = 0 separately, then partition k = 1 + j + d*t. -/
theorem rayStep (den : S → Nat) (pos : ∀ q, 0 < den q)
    (point : ∀ q b m, I q b m → b = 0 ∨ m = 0 →
      ∃ z, step (q, b) z ∧ Covered I z)
    (slices : ∀ q b m, I q b m → 0 < m → ∀ j, j < den q →
      Slice step I q (b + m * ((if b = 0 then 1 else 0) + j)) m (den q))
    (x : S × Nat) (hx : Covered I x) : ∃ z, step x z ∧ Covered I z := by
  obtain ⟨q, b, m, k, ray, rfl⟩ := hx
  cases m with
  | zero =>
    rw [Nat.zero_mul]
    exact point q b 0 ray (.inr rfl)
  | succ n =>
    have all (l : Nat) : ∃ z,
        step (q, b + (n + 1) * ((if b = 0 then 1 else 0) + l)) z ∧ Covered I z := by
      obtain ⟨j, t, lt, rfl⟩ := splitIndex (pos q) l
      rw [← Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc]
      exact sliceSound (slices q b (n + 1) ray (Nat.zero_lt_succ _) j lt) t
    cases b with
    | zero =>
      cases k with
      | zero => exact point q 0 _ ray (.inl rfl)
      | succ k =>
        have h := all k
        change ∃ z, step (q, 0 + (n + 1) * (1 + k)) z ∧ Covered I z at h
        rw [Nat.add_comm 1 k] at h
        exact h
    | succ b =>
      have h := all k
      change ∃ z, step (q, b + 1 + (n + 1) * (0 + k)) z ∧ Covered I z at h
      rw [Nat.zero_add] at h
      exact h

theorem closedRays {halt : S × Nat → Prop} {x : S × Nat}
    (det : ∀ a b c, step a b → step a c → b = c)
    (start : Covered I x)
    (verified : ∀ a, Covered I a → ∃ b, step a b ∧ Covered I b)
    (safe : ∀ a, Covered I a → ¬ halt a) : Immortal step halt x := by
  refine invariant start ?_ safe
  intro a b ha e
  obtain ⟨c, f, hc⟩ := verified a ha
  exact det _ _ _ f e ▸ hc

end Rays

theorem compose (a b u v t : Nat) :
    a + b * (u + v * t) = a + b * u + (b * v) * t := by
  rw [Nat.mul_add, Nat.add_assoc, mulAssoc]

theorem lineDrop {a b e f : Nat} (lt : e < a) (le : f ≤ b) (t : Nat) :
    e + f * t < a + b * t :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right lt _) (Nat.add_le_add_left (Nat.mul_le_mul_right t le) _)

/-- If only the leading intercepts tie, the second comparison may
    matter just once, at t = 0. -/
theorem lexDrop {a b c d e f g h : Nat} (slope : f ≤ b)
    (check : e < a ∨ a = e ∧ g < c ∧ (f < b ∨ h ≤ d)) (t : Nat) :
    Prod.Lex Nat.lt Nat.lt (e + f * t, g + h * t) (a + b * t, c + d * t) := by
  cases check with
  | inl lt => exact .left _ _ (lineDrop lt slope t)
  | inr tie =>
    obtain ⟨rfl, lt, later⟩ := tie
    cases Nat.lt_or_eq_of_le slope with
    | inl strict =>
      cases t with
      | zero => exact .right _ lt
      | succ n =>
        exact .left _ _ (Nat.add_lt_add_left
          (Nat.mul_lt_mul_of_pos_right strict (Nat.zero_lt_succ n)) _)
    | inr same =>
      cases same
      cases later with
      | inl bad => exact False.elim (Nat.lt_irrefl _ bad)
      | inr le => exact .right _ (lineDrop lt le t)

/- The three countdown tables differ only at an empty scan. Write the
   positive shift rows in reduced form, e.g. (2*n + 4)/2 = n + 2.
   Even and odd include an explicit quotient witness. -/

inductive State where
  | scan | loop | emit | halt

abbrev Config := State × Nat

def Odd (n : Nat) := ∃ k, n = 2 * k + 1
def Even (n : Nat) := ∃ k, n = 2 * k

theorem disjoint {n : Nat} (odd : Odd n) (even : Even n) : False := by
  obtain ⟨a, rfl⟩ := odd
  obtain ⟨b, eq⟩ := even
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => cases eq
    | succ => cases Nat.succ.inj eq
  | succ a ih =>
    cases b with
    | zero => cases eq
    | succ b => exact ih b (Nat.succ.inj (Nat.succ.inj eq))

inductive Shift (exit : Config) : Config → Config → Prop where
  | tick (n : Nat) : Shift exit (.scan, n + 1) (.scan, n)
  | empty : Shift exit (.scan, 0) exit
  | grow {n} : Odd n → Shift exit (.loop, n) (.loop, n + 2)
  | stop {n} : Even n → Shift exit (.loop, n) (.halt, 0)
  | send (n : Nat) : Shift exit (.emit, n) (.loop, 2 * n + 1)

def Halt (x : Config) := x.1 = .halt

theorem uniqueStep (exit : Config) (a b c : Config)
    (e : Shift exit a b) (f : Shift exit a c) : b = c := by
  cases e <;> cases f <;> try rfl
  · exact False.elim (disjoint (by assumption) (by assumption))
  · exact False.elim (disjoint (by assumption) (by assumption))

theorem terminal (exit : Config) (a b : Config) (h : Halt a) (e : Shift exit a b) :
    False := by
  cases e <;> cases h

theorem progress (exit : Config) (x : Config) (live : ¬ Halt x) :
    ∃ y, Shift exit x y := by
  obtain ⟨q, n⟩ := x
  cases q with
  | scan =>
    cases n with
    | zero => exact ⟨_, .empty⟩
    | succ n => exact ⟨_, .tick n⟩
  | emit => exact ⟨_, .send n⟩
  | halt => exact False.elim (live rfl)
  | loop =>
    obtain ⟨j, k, lt, eq⟩ := splitIndex (Nat.zero_lt_succ 1) n
    cases j with
    | zero => exact ⟨_, .stop ⟨k, eq.trans (Nat.zero_add _)⟩⟩
    | succ j =>
      cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ lt))
      exact ⟨_, .grow ⟨k, eq.trans (Nat.add_comm _ _)⟩⟩

theorem sharedPrefix (exit : Config) (n t : Nat) :
    Path (Shift exit) t (.scan, n + t) (.scan, n) := by
  induction t with
  | zero => exact .nil _
  | succ t ih => exact .cons (.tick _) ih

theorem countdown (exit : Config) (n : Nat) :
    Path (Shift exit) (n + 1) (.scan, n) exit := by
  induction n with
  | zero => exact .cons .empty (.nil exit)
  | succ n ih => exact .cons (.tick n) ih

theorem haltTime (n t : Nat) :
    HaltsIn (Shift (.halt, 0)) Halt t (.scan, n) ↔ t = n + 1 := by
  constructor
  · intro h
    obtain ⟨r, eq, d, p, _⟩ := strip (uniqueStep _) (terminal _) (countdown _ n) h
    cases p with
    | nil => exact eq.trans (Nat.zero_add _)
    | cons e _ => cases e
  · intro eq
    cases eq
    exact ⟨_, countdown _ n, rfl⟩

theorem delayedHalt (t : Nat) :
    HaltsIn (Shift (.halt, 0)) Halt t (.scan, 4096) ↔ t = 4097 :=
  haltTime 4096 t

def Safe (x : Config) : Prop :=
  match x.1 with
  | .scan | .emit => True
  | .loop => Odd x.2
  | .halt => False

theorem persistent {x exit : Config} (init : Safe x) (safeExit : Safe exit) :
    Immortal (Shift exit) Halt x := by
  refine invariant init ?_ ?_
  · intro _ _ h e
    cases e with
    | tick => exact True.intro
    | empty => exact safeExit
    | send n => exact ⟨n, rfl⟩
    | grow odd =>
      obtain ⟨k, rfl⟩ := odd
      exact ⟨k + 1, rfl⟩
    | stop even => exact False.elim (disjoint h even)
  · intro a ha endState
    unfold Safe at ha
    unfold Halt at endState
    rw [endState] at ha
    exact ha

theorem delayedEscape :
    Path (Shift (.loop, 1)) 4097 (.scan, 4096) (.loop, 1) ∧
    Immortal (Shift (.loop, 1)) Halt (.scan, 4096) :=
  ⟨countdown _ 4096, persistent True.intro ⟨0, rfl⟩⟩

theorem closedCycle :
    Path (Shift (.scan, 4096)) 4097 (.scan, 4096) (.scan, 4096) ∧
    Immortal (Shift (.scan, 4096)) Halt (.scan, 4096) :=
  ⟨countdown _ 4096, persistent True.intro True.intro⟩

/-- In [2^53, 2^54) consecutive binary64 values are two apart. For a
    midpoint, choose the neighbour with an even significand. -/
def roundBinade (n : Nat) : Nat :=
  if n % 2 = 0 ∨ (n / 2) % 2 = 0 then 2 * (n / 2) else 2 * ((n / 2) + 1)

theorem residueFlip :
    Shift (.loop, 1) (.emit, 2^52) (.loop, 2^53 + 1) ∧
    Immortal (Shift (.loop, 1)) Halt (.emit, 2^52) ∧
    roundBinade (2^53 + 1) = 2^53 ∧
    HaltsIn (Shift (.loop, 1)) Halt 1 (.loop, roundBinade (2^53 + 1)) :=
  ⟨.send (2^52), persistent True.intro ⟨0, rfl⟩, rfl,
    (.halt, 0), .cons (.stop ⟨2^52, rfl⟩) (.nil _), rfl⟩

theorem wrapResidue :
    (4 * 2^62 + 1) % 3 = 2 ∧
    (4 * 2^62 + 1) % 2^64 = 1 ∧
    ((4 * 2^62 + 1) % 2^64) % 3 = 1 := ⟨rfl, rfl, rfl⟩

/-- The second gate accepts exactly the residue class 2 modulo 3. -/
def TwoModThree (n : Nat) := ∃ k, n = 3 * k + 2

inductive Ternary : Config → Config → Prop where
  | send (n : Nat) : Ternary (.emit, n) (.loop, 4 * n + 1)
  | grow {n} : TwoModThree n → Ternary (.loop, n) (.loop, n + 3)
  | stop {n} : ¬ TwoModThree n → Ternary (.loop, n) (.halt, 0)

def SafeThird (x : Config) : Prop :=
  match x.1 with
  | .emit => x.2 = 2^62
  | .loop => TwoModThree x.2
  | .scan | .halt => False

theorem wrapDivergence :
    Ternary (.emit, 2^62) (.loop, 2^64 + 1) ∧
    Immortal Ternary Halt (.emit, 2^62) ∧
    HaltsIn Ternary Halt 1 (.loop, (2^64 + 1) % 2^64) := by
  refine ⟨.send _, invariant (I := SafeThird) rfl ?_ ?_,
    (.halt, 0), .cons (.stop ?_) (.nil _), rfl⟩
  · intro _ _ h e
    cases e with
    | send n =>
      change n = 2^62 at h
      cases h
      exact ⟨(2^64 - 1) / 3, rfl⟩
    | grow live =>
      obtain ⟨k, rfl⟩ := live
      exact ⟨k + 1, rfl⟩
    | stop dead => exact False.elim (dead h)
  · intro a ha endState
    unfold SafeThird at ha
    unfold Halt at endState
    rw [endState] at ha
    exact ha
  · intro h
    obtain ⟨k, eq⟩ := h
    change 1 = 3 * k + 2 at eq
    cases Nat.succ.inj eq

end StackCert

#print axioms StackCert.preserves
#print axioms StackCert.invariant
#print axioms StackCert.append
#print axioms StackCert.expand
#print axioms StackCert.compressedImmortal
#print axioms StackCert.strip
#print axioms StackCert.expandedImmortal
#print axioms StackCert.ranking
#print axioms StackCert.mulAssoc
#print axioms StackCert.commuteFactors
#print axioms StackCert.sweepPath
#print axioms StackCert.lowerSweep
#print axioms StackCert.splitIndex
#print axioms StackCert.sliceSound
#print axioms StackCert.rayStep
#print axioms StackCert.closedRays
#print axioms StackCert.compose
#print axioms StackCert.lineDrop
#print axioms StackCert.lexDrop
#print axioms StackCert.disjoint
#print axioms StackCert.uniqueStep
#print axioms StackCert.terminal
#print axioms StackCert.progress
#print axioms StackCert.sharedPrefix
#print axioms StackCert.countdown
#print axioms StackCert.haltTime
#print axioms StackCert.delayedHalt
#print axioms StackCert.persistent
#print axioms StackCert.delayedEscape
#print axioms StackCert.closedCycle
#print axioms StackCert.residueFlip
#print axioms StackCert.wrapResidue
#print axioms StackCert.wrapDivergence
