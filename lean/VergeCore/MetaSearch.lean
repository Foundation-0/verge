/-
  VergeCore.MetaSearch: exact guarantees behind regime-gated search.

  Pure `Init`, zero Mathlib/Std, zero tactic automation. Every public and private
  theorem below compiles to literal `[]` axioms.

  1. The terminal gate admits only gate-accepted outputs, whatever the search state.
  2. With a sound orbit key, refuting one representative refutes its whole orbit.
  3. The two-stage orbit-first enumerator visits every candidate exactly once in
     total length, even under an arbitrary (unsound) key.
  4. Verified-only credit never gives a failing outcome a positive update.
  5. Port leverage inverts the refutation order exactly when the port is larger
     than the repulsion ratio.
  6. Pinning an exactly closed block of a separable defect preserves solutions.
  7. Per-goal axiom admission rejects cross-goal axiom smuggling that a
     union-only check admits.
-/

import VergeCore.SignedArith
import VergeCore.ReverseMath

namespace VergeCore

/-! ## 1. Terminal gate isolation -/

/-- Gate step: keep a proposal only if the exact gate accepts it. -/
def admitGate {I C : Type} (g : I → C → Bool) (i : I) : Option C → Option C
  | none => none
  | some c => cond (g i c) (some c) none

/-- Any search policy `f`, with any state `s`, wrapped by the gate. -/
def admitSearch {I C S : Type} (g : I → C → Bool) (f : I → S → Option C) (i : I) (s : S) :
    Option C :=
  admitGate g i (f i s)

private theorem ms_admitGate_sound {I C : Type} (g : I → C → Bool) (i : I) :
    ∀ (o : Option C) (c : C), admitGate g i o = some c → g i c = true
  | none, _, h => nomatch h
  | some c', c, h => by
    cases hg : g i c' with
    | false =>
      have h' : cond (g i c') (some c') none = some c := h
      rw [hg] at h'
      exact nomatch h'
    | true =>
      have h' : cond (g i c') (some c') none = some c := h
      rw [hg] at h'
      cases Option.some.inj h'
      exact hg

/-- Firewall soundness: every admitted output passes the gate, for every search state,
    so the admitted image is contained in the gate's accepted set. -/
theorem meta_firewall_soundness_invariance {I C S : Type}
    (g : I → C → Bool) (f : I → S → Option C) (i : I) :
    (∀ s c, admitSearch g f i s = some c → g i c = true) ∧
    (∀ c, (∃ s, admitSearch g f i s = some c) → g i c = true) :=
  ⟨fun s c h => ms_admitGate_sound g i (f i s) c h,
   fun c ⟨s, h⟩ => ms_admitGate_sound g i (f i s) c h⟩

/-! ## 2. Sound orbit exclusion -/

/-- With a sound key, one refuted representative refutes every candidate sharing its key. -/
theorem orbit_quotient_sound_exclusion {X K : Type} (key : X → K) (gate : X → Bool)
    (hSound : ∀ x y, key x = key y → gate x = gate y) :
    ∀ x y, key x = key y → gate x = false → gate y = false :=
  fun x y hk hx => (hSound x y hk).symm.trans hx

/-! ## 3. Two-stage orbit-first enumeration -/

/-- Membership on candidate lists. -/
def MemX (a : Nat) : List Nat → Prop
  | [] => False
  | x :: xs => a = x ∨ MemX a xs

/-- Boolean membership on candidate lists. -/
def memB (a : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => Nat.beq a x || memB a xs

/-- Order-preserving filter. -/
def filterX (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | x :: xs => cond (p x) (x :: filterX p xs) (filterX p xs)

/-- First candidate in `order` whose key equals `k`. -/
def firstWithKey (key : Nat → Nat) (k : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs => cond (Nat.beq (key x) k) (some x) (firstWithKey key k xs)

/-- `x` is the stage-1 representative of its key: the first candidate in `order` with that key. -/
def isRep (key : Nat → Nat) (order : List Nat) (x : Nat) : Bool :=
  match firstWithKey key (key x) order with
  | none => false
  | some y => Nat.beq y x

/-- Stage 1: one representative per key, in enumeration order. -/
def stage1 (key : Nat → Nat) (order : List Nat) : List Nat :=
  filterX (isRep key order) order

/-- Stage 2: every candidate of `order` not yet visited, in enumeration order. -/
def stage2 (visited order : List Nat) : List Nat :=
  filterX (fun x => !memB x visited) order

/-- Full evaluation order of the two-stage enumerator. -/
def twoStageOrder (key : Nat → Nat) (order : List Nat) : List Nat :=
  stage1 key order ++ stage2 (stage1 key order) order

private theorem ms_beq_eq : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (ms_beq_eq a b h)

private theorem ms_beq_refl : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => ms_beq_refl a

private theorem ms_len_append : ∀ (l1 l2 : List Nat),
    (l1 ++ l2).length = l1.length + l2.length
  | [], l2 => (Nat.zero_add l2.length).symm
  | _ :: xs, l2 => by
    show (xs ++ l2).length + 1 = (xs.length + 1) + l2.length
    rw [ms_len_append xs l2, Nat.succ_add]

private theorem ms_len_split (p : Nat → Bool) : ∀ l : List Nat,
    (filterX p l).length + (filterX (fun x => !p x) l).length = l.length
  | [] => rfl
  | x :: xs => by
    cases hp : p x with
    | true =>
      have e1 : filterX p (x :: xs) = x :: filterX p xs := by
        show cond (p x) (x :: filterX p xs) (filterX p xs) = _
        rw [hp]
        rfl
      have e2 : filterX (fun y => !p y) (x :: xs) = filterX (fun y => !p y) xs := by
        show cond (!p x) (x :: filterX (fun y => !p y) xs) (filterX (fun y => !p y) xs) = _
        rw [hp]
        rfl
      rw [e1, e2]
      show (filterX p xs).length + 1 + (filterX (fun y => !p y) xs).length = xs.length + 1
      rw [Nat.succ_add, ms_len_split p xs]
    | false =>
      have e1 : filterX p (x :: xs) = filterX p xs := by
        show cond (p x) (x :: filterX p xs) (filterX p xs) = _
        rw [hp]
        rfl
      have e2 : filterX (fun y => !p y) (x :: xs) = x :: filterX (fun y => !p y) xs := by
        show cond (!p x) (x :: filterX (fun y => !p y) xs) (filterX (fun y => !p y) xs) = _
        rw [hp]
        rfl
      rw [e1, e2]
      show (filterX p xs).length + ((filterX (fun y => !p y) xs).length + 1) = xs.length + 1
      rw [← Nat.add_assoc, ms_len_split p xs]

private theorem ms_filter_congr (p q : Nat → Bool) : ∀ l : List Nat,
    (∀ x, MemX x l → p x = q x) → filterX p l = filterX q l
  | [], _ => rfl
  | x :: xs, h => by
    have hx : p x = q x := h x (Or.inl rfl)
    have ht : filterX p xs = filterX q xs :=
      ms_filter_congr p q xs (fun y hy => h y (Or.inr hy))
    show cond (p x) (x :: filterX p xs) (filterX p xs) =
      cond (q x) (x :: filterX q xs) (filterX q xs)
    rw [hx, ht]

private theorem ms_memB_filter_false (p : Nat → Bool) (a : Nat) (hpa : p a = false) :
    ∀ l : List Nat, memB a (filterX p l) = false
  | [] => rfl
  | x :: xs => by
    cases hpx : p x with
    | false =>
      show memB a (cond (p x) (x :: filterX p xs) (filterX p xs)) = false
      rw [hpx]
      exact ms_memB_filter_false p a hpa xs
    | true =>
      show memB a (cond (p x) (x :: filterX p xs) (filterX p xs)) = false
      rw [hpx]
      show (Nat.beq a x || memB a (filterX p xs)) = false
      cases hb : Nat.beq a x with
      | true =>
        have hax : a = x := ms_beq_eq a x hb
        rw [← hax, hpa] at hpx
        exact Bool.noConfusion hpx
      | false =>
        show memB a (filterX p xs) = false
        exact ms_memB_filter_false p a hpa xs

private theorem ms_memB_filter_true (p : Nat → Bool) (a : Nat) (hpa : p a = true) :
    ∀ l : List Nat, MemX a l → memB a (filterX p l) = true
  | [], h => False.elim h
  | x :: xs, h => by
    cases hpx : p x with
    | true =>
      show memB a (cond (p x) (x :: filterX p xs) (filterX p xs)) = true
      rw [hpx]
      show (Nat.beq a x || memB a (filterX p xs)) = true
      cases h with
      | inl hax =>
        rw [hax, ms_beq_refl x]
        rfl
      | inr hxs =>
        rw [ms_memB_filter_true p a hpa xs hxs]
        cases Nat.beq a x <;> rfl
    | false =>
      show memB a (cond (p x) (x :: filterX p xs) (filterX p xs)) = true
      rw [hpx]
      cases h with
      | inl hax =>
        rw [hax, hpx] at hpa
        exact Bool.noConfusion hpa
      | inr hxs => exact ms_memB_filter_true p a hpa xs hxs

private theorem ms_memB_filter (p : Nat → Bool) (l : List Nat) (a : Nat) (h : MemX a l) :
    memB a (filterX p l) = p a := by
  cases hpa : p a with
  | false => exact ms_memB_filter_false p a hpa l
  | true => exact ms_memB_filter_true p a hpa l h

private theorem ms_mem_filter (p : Nat → Bool) (a : Nat) (hpa : p a = true) :
    ∀ l : List Nat, MemX a l → MemX a (filterX p l)
  | [], h => h
  | x :: xs, h => by
    cases hpx : p x with
    | true =>
      show MemX a (cond (p x) (x :: filterX p xs) (filterX p xs))
      rw [hpx]
      cases h with
      | inl hax => exact Or.inl hax
      | inr hxs => exact Or.inr (ms_mem_filter p a hpa xs hxs)
    | false =>
      show MemX a (cond (p x) (x :: filterX p xs) (filterX p xs))
      rw [hpx]
      cases h with
      | inl hax =>
        rw [hax, hpx] at hpa
        exact Bool.noConfusion hpa
      | inr hxs => exact ms_mem_filter p a hpa xs hxs

private theorem ms_mem_append_left (a : Nat) (l2 : List Nat) :
    ∀ l1 : List Nat, MemX a l1 → MemX a (l1 ++ l2)
  | [], h => False.elim h
  | _ :: xs, h => by
    cases h with
    | inl hax => exact Or.inl hax
    | inr hxs => exact Or.inr (ms_mem_append_left a l2 xs hxs)

private theorem ms_mem_append_right (a : Nat) (l2 : List Nat) (h : MemX a l2) :
    ∀ l1 : List Nat, MemX a (l1 ++ l2)
  | [] => h
  | _ :: xs => Or.inr (ms_mem_append_right a l2 h xs)

private theorem ms_stage2_eq (key : Nat → Nat) (order : List Nat) :
    stage2 (stage1 key order) order = filterX (fun x => !isRep key order x) order :=
  ms_filter_congr _ _ order (fun x hx => by
    show (!memB x (filterX (isRep key order) order)) = !isRep key order x
    rw [ms_memB_filter (isRep key order) order x hx])

/-- Two-stage completeness under an arbitrary key: every candidate is evaluated, and the
    evaluation order has exactly `order.length` entries (no repeats, termination within `n`). -/
theorem two_stage_unsound_key_completeness (key : Nat → Nat) (order : List Nat) :
    (∀ x, MemX x order → MemX x (twoStageOrder key order)) ∧
    (twoStageOrder key order).length = order.length := by
  constructor
  · intro x hx
    cases hr : isRep key order x with
    | true =>
      exact ms_mem_append_left x _ _ (ms_mem_filter (isRep key order) x hr order hx)
    | false =>
      have hp : (fun y => !isRep key order y) x = true := by
        show (!isRep key order x) = true
        rw [hr]
        rfl
      have h2 : MemX x (stage2 (stage1 key order) order) := by
        rw [ms_stage2_eq key order]
        exact ms_mem_filter _ x hp order hx
      exact ms_mem_append_right x _ h2 _
  · show (stage1 key order ++ stage2 (stage1 key order) order).length = order.length
    rw [ms_len_append, ms_stage2_eq key order]
    exact ms_len_split (isRep key order) order

/-! ## 4. Verified-only credit -/

/-- `min(0, d)` on constructive signed integers: `⟨0, d.n - d.p⟩`. -/
def Z.negPart (d : Z) : Z := ⟨0, d.n - d.p⟩

/-- Verified-only advantage: a failing outcome (`r <= 0`) receives `min(0, r - rBar)`;
    a verified outcome receives the plain centred advantage `r - rBar`. -/
def safeAdv (r rBar : Z) : Z :=
  cond (Nat.ble r.p r.n) (Z.negPart (Z.sub r rBar)) (Z.sub r rBar)

/-- Sum of a reward list. -/
def sumZ : List Z → Z
  | [] => Z.zero
  | x :: xs => Z.add x (sumZ xs)

private theorem ms_ble_of_le : ∀ a b : Nat, a ≤ b → Nat.ble a b = true
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => ms_ble_of_le a b (Nat.le_of_succ_le_succ h)

private theorem ms_negPart_nonpos (d : Z) : Z.le (Z.negPart d) Z.zero := by
  show 0 + 0 ≤ 0 + (d.n - d.p)
  rw [Nat.zero_add, Nat.zero_add]
  exact Nat.zero_le _

/-- No spurious positive credit: an unverified or failing outcome never gets a positive update. -/
theorem verified_negative_only_no_spurious_pos (r rBar : Z) (h : Z.le r Z.zero) :
    Z.le (safeAdv r rBar) Z.zero := by
  have h' : r.p ≤ r.n := by
    have h0 : r.p + 0 ≤ 0 + r.n := h
    rw [Nat.add_zero, Nat.zero_add] at h0
    exact h0
  show Z.le (cond (Nat.ble r.p r.n) (Z.negPart (Z.sub r rBar)) (Z.sub r rBar)) Z.zero
  rw [ms_ble_of_le r.p r.n h']
  exact ms_negPart_nonpos _

/-- Explicit inversion: rewards `[-2,-2,-2,-2,0,0,0,0]` have mean `-1`. Plain centring gives the
    failing outcome `0` the positive advantage `+1`; verified-only credit gives it `0`. -/
theorem verified_centering_inversion_witness :
    Z.eq (Z.mul (Z.ofNat 8) (Z.negOfNat 1))
      (sumZ [Z.negOfNat 2, Z.negOfNat 2, Z.negOfNat 2, Z.negOfNat 2,
             Z.zero, Z.zero, Z.zero, Z.zero]) ∧
    Z.le Z.zero Z.zero ∧
    Z.lt Z.zero (Z.sub Z.zero (Z.negOfNat 1)) ∧
    Z.eq (safeAdv Z.zero (Z.negOfNat 1)) Z.zero :=
  ⟨rfl, Nat.le_refl 0, Nat.lt_succ_self 0, rfl⟩

/-! ## 5. Port leverage repulsion inversion -/

private theorem ms_mul_lt_mul_left : ∀ (g : Nat) {a b : Nat}, a < b → (g + 1) * a < (g + 1) * b
  | 0, a, b, h => by
    rw [Nat.one_mul, Nat.one_mul]
    exact h
  | g + 1, a, b, h => by
    rw [Nat.succ_mul (g + 1) a, Nat.succ_mul (g + 1) b]
    exact Nat.add_lt_add (ms_mul_lt_mul_left g h) h

/-- Cross-multiplied comparison of `g0 / kp` (unrefuted candidate in a `kp`-edge port) with
    `g0 / r` (refuted singleton at repulsion ratio `r`). If `r < kp` the unrefuted candidate trails
    the refuted one; if `kp <= r` it does not. -/
theorem port_leverage_repulsion_inversion_guard {g0 kp r : Nat} (hg : 0 < g0) :
    (r < kp → g0 * r < g0 * kp) ∧ (kp ≤ r → g0 * kp ≤ g0 * r) := by
  constructor
  · intro hlt
    cases g0 with
    | zero => exact absurd hg (Nat.lt_irrefl 0)
    | succ g => exact ms_mul_lt_mul_left g hlt
  · intro hle
    exact Nat.mul_le_mul_left g0 hle

/-! ## 6. Separable closed-block pinning -/

/-- A sum of two block defects vanishes iff both vanish, and pinning an exactly closed first
    block keeps every global solution's second block a global solution. -/
theorem separable_closed_pinning_monotone {X1 X2 : Type} (d1 : X1 → Nat) (d2 : X2 → Nat)
    (x1 : X1) (hx1 : d1 x1 = 0) :
    (∀ a b : Nat, a + b = 0 ↔ a = 0 ∧ b = 0) ∧
    (∀ y1 y2, d1 y1 + d2 y2 = 0 → d1 x1 + d2 y2 = 0) := by
  have split : ∀ a b : Nat, a + b = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    cases b with
    | zero => exact ⟨h, rfl⟩
    | succ k => exact Nat.noConfusion h
  refine ⟨fun a b => ⟨split a b, fun ⟨ha, hb⟩ => ?_⟩, fun y1 y2 h => ?_⟩
  · rw [ha, hb]
  · rw [hx1, (split _ _ h).2]

/-! ## 7. Per-goal axiom admission -/

/-- Every goal `(baseTotal, efTotal, baseUsed, efUsed)` must compress and stay inside its own
    baseline axioms. -/
def PerGoalDI1Admitted : List (Nat × Nat × List Nat × List Nat) → Prop
  | [] => True
  | (bt, et, bu, eu) :: gs => DI1Admitted bt et bu eu ∧ PerGoalDI1Admitted gs

/-- One goal that uses an axiom absent from its own baseline rejects the whole goal list,
    wherever it sits in the list. -/
theorem di1_per_goal_axiom_guard {bt et : Nat} {bu eu : List Nat} {a : Nat}
    (hin : MemAx a eu) (hout : ¬ MemAx a bu) :
    ∀ pre post, ¬ PerGoalDI1Admitted (pre ++ (bt, et, bu, eu) :: post)
  | [], _, h => hout (h.1.2 a hin)
  | _ :: pre, post, h => di1_per_goal_axiom_guard hin hout pre post h.2

/-- Cross-goal smuggling: goal 1 borrows axiom `1` that only goal 2's baseline used. The union
    check `[1] ++ [1] ⊆ [] ++ [1]` passes, yet per-goal admission rejects. -/
theorem di1_per_goal_rejects_cross_goal_smuggling :
    DI1Admitted 20 10 ([] ++ [1]) ([1] ++ [1]) ∧
    ¬ PerGoalDI1Admitted [(10, 5, [], [1]), (10, 5, [1], [1])] := by
  refine ⟨⟨Nat.le_of_ble_eq_true rfl, fun a h => ?_⟩, fun h => h.1.2 1 (Or.inl rfl)⟩
  cases h with
  | inl h1 => exact Or.inl h1
  | inr h2 =>
    cases h2 with
    | inl h1 => exact Or.inl h1
    | inr h3 => exact False.elim h3

end VergeCore
