import BlochSupercell.DegreeThreeExact
/-
Bridge between the abstract cosine screens and the algebraic node lists, and concrete models.

* The node lists used in the exact-depth theorems are the folded screens `S({1..4})`, `S({1..5})`,
  `S({1..6})`, `S({4})` and `S({4, 5})` of any cosine map.
* An explicit rational quintic is a cosine map carrying the periods `1, 2, 3, 4, 6`, so the
  hypotheses of the threshold theorems are satisfiable.
* The golden benchmarks are instantiated in `Q(sqrt 5)`.
-/
universe u

namespace BlochSupercell
open CSemi CRing ORing

section Nodes
variable {K : Type u} [ORing K]

theorem node_third {φ : Rat → K} (hφ : CosMap φ) {c h : K} (hh : 2 * h = 1)
    (H : ScreenPeriod φ 3 c) : φ (ratAngle 1 3) = -h := by
  have h1 : φ (ratAngle 1 3) = c := H.node 1 (by decide)
  have h2 : chebT 2 c = c := H.orbit.reflect (k := 1) (by decide)
  have hne : c ≠ 1 := H.primitive hφ 1 (by decide) (by decide)
  rw [chebT_two] at h2
  have h3 : (c - 1) * (2 * c + 1) = 0 := lc1 [c] 1 h2
  have h4 := eq_zero_of_mul (fun e => hne (lc1 [c] 1 e)) h3
  rw [h1]
  refine mul_cancel (ne_of_gt (two_pos (K := K))) ?_
  exact lc2 [c, h] 1 h4 1 hh

theorem node_quarter {φ : Rat → K} (hφ : CosMap φ) {c : K}
    (H : ScreenPeriod φ 4 c) : φ (ratAngle 1 4) = 0 := by
  have h1 : φ (ratAngle 1 4) = c := H.node 1 (by decide)
  have h2 : φ (ratAngle 2 4) = chebT 2 c := H.node 2 (by decide)
  rw [ratAngle_eq (r' := 1) (m' := 2) (by decide) (by decide) (by decide), hφ.half,
    chebT_two] at h2
  rw [h1]
  refine eq_zero_of_sq (mul_cancel (ne_of_gt (two_pos (K := K))) ?_)
  exact lc1 [c] (-1) h2

/-- The golden ratio read off a period-5 screen: `g = 2 cos (2 pi / 5) + 1`. -/
theorem node_fifths {φ : Rat → K} (hφ : CosMap φ) {c c' h : K} (hh : 2 * h = 1)
    (H4 : ScreenPeriod φ 4 c') (H : ScreenPeriod φ 5 c) :
    (2 * c + 1) * (2 * c + 1) = (2 * c + 1) + 1 ∧ 0 < 2 * c + 1 ∧
    φ (ratAngle 1 5) = ((2 * c + 1) - 1) * h ∧ φ (ratAngle 2 5) = -((2 * c + 1) * h) := by
  have h1 : φ (ratAngle 1 5) = c := H.node 1 (by decide)
  have h2 : φ (ratAngle 2 5) = chebT 2 c := H.node 2 (by decide)
  have h3 : chebT 3 c = chebT 2 c := H.orbit.reflect (k := 2) (by decide)
  have hne : c ≠ 1 := H.primitive hφ 1 (by decide) (by decide)
  rw [chebT_three, chebT_two] at h3
  have h4 : (c - 1) * (4 * (c * c) + 2 * c - 1) = 0 := lc1 [c] 1 h3
  have h5 := eq_zero_of_mul (fun e => hne (lc1 [c] 1 e)) h4
  have hpos : 0 < c := by
    rw [← h1, ← node_quarter hφ H4]
    exact hφ.lt (by decide) (by decide) (by decide) (by decide)
  refine ⟨lc1 [c] 1 h5, add_pos (mul_pos two_pos hpos) zero_le_one, ?_, ?_⟩
  · rw [h1]; exact lc1 [c, h] (-c) hh
  · rw [h2, chebT_two]
    refine mul_cancel (ne_of_gt (two_pos (K := K))) ?_
    exact lc2 [c, h] 1 h5 (2 * c + 1) hh

theorem node_sixth {φ : Rat → K} (hφ : CosMap φ) {c c' c'' h : K} (hh : 2 * h = 1)
    (H3 : ScreenPeriod φ 3 c'') (H4 : ScreenPeriod φ 4 c') (H : ScreenPeriod φ 6 c) :
    φ (ratAngle 1 6) = h := by
  have h1 : φ (ratAngle 1 6) = c := H.node 1 (by decide)
  have h2 : φ (ratAngle 2 6) = chebT 2 c := H.node 2 (by decide)
  rw [ratAngle_eq (r' := 1) (m' := 3) (by decide) (by decide) (by decide),
    node_third hφ hh H3, chebT_two] at h2
  have hpos : 0 < c := by
    rw [← h1, ← node_quarter hφ H4]
    exact hφ.lt (by decide) (by decide) (by decide) (by decide)
  rw [h1]
  refine eq_of_sq_eq hpos (half_pos hh) (mul_cancel (ne_of_gt (two_pos (K := K))) ?_)
  exact lc2 [c, h] (-1) h2 (-(h + 1)) hh

/-- `S({4}) = {1, 0, -1}`. -/
theorem screen_4_iff {φ : Rat → K} (hφ : CosMap φ) {c4 : K} (H4 : ScreenPeriod φ 4 c4)
    (f : K → K) : Passes φ 4 f ↔ ∀ x, x ∈ [(1 : K), 0, -1] → 0 ≤ f x := by
  have n4 := node_quarter hφ H4
  have n2 : φ (ratAngle 2 4) = -1 := by
    rw [ratAngle_eq (r' := 1) (m' := 2) (by decide) (by decide) (by decide)]; exact hφ.half
  constructor
  · intro H
    refine forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ forall_mem_nil))
    · rw [← hφ.zero' (m := 4) (by decide)]; exact H 0 (by decide)
    · have k := H 1 (by decide)
      rw [n4] at k; exact k
    · rw [← n2]; exact H 2 (by decide)
  · intro H r hr
    have hr : r ≤ 2 := hr
    match r, hr with
    | 0, _ => rw [hφ.zero' (by decide)]; exact H _ (.head _)
    | 1, _ => rw [n4]; exact H _ (.tail _ (.head _))
    | 2, _ => rw [n2]; exact H _ (.tail _ (.tail _ (.head _)))
    | r + 3, h => exact absurd h (by omega)

/-- `S({1, 2, 3, 4}) = {1, 0, -1, -1/2}`. -/
theorem screen_1_to_4_iff {φ : Rat → K} (hφ : CosMap φ) {c3 c4 h : K} (hh : 2 * h = 1)
    (H3 : ScreenPeriod φ 3 c3) (H4 : ScreenPeriod φ 4 c4) (f : K → K) :
    (∀ m, 1 ≤ m ∧ m ≤ 4 → Passes φ m f) ↔ ∀ x, x ∈ [1, 0, -1, -h] → 0 ≤ f x := by
  have n3 := node_third hφ hh H3
  constructor
  · intro H
    have h4 := (screen_4_iff hφ H4 f).1 (H 4 (by decide))
    refine forall_mem_cons (h4 _ (.head _)) (forall_mem_cons (h4 _ (.tail _ (.head _)))
      (forall_mem_cons (h4 _ (.tail _ (.tail _ (.head _)))) (forall_mem_cons ?_ forall_mem_nil)))
    rw [← n3]; exact H 3 (by decide) 1 (by decide)
  · intro H m hm r hr
    have h4 := (screen_4_iff hφ H4 f).2 (forall_mem_cons (H _ (.head _)) (forall_mem_cons
      (H _ (.tail _ (.head _))) (forall_mem_cons (H _ (.tail _ (.tail _ (.head _)))) forall_mem_nil)))
    by_cases e0 : r = 0
    · subst e0; rw [hφ.zero' hm.1]; exact H _ (.head _)
    · by_cases e4 : m = 4
      · subst e4; exact h4 r hr
      · have e1 : r = 1 := by omega
        by_cases e2 : m = 2
        · subst e1 e2
          rw [hφ.half]; exact H _ (.tail _ (.tail _ (.head _)))
        · have e3 : m = 3 := by omega
          subst e1 e3
          rw [n3]; exact H _ (.tail _ (.tail _ (.tail _ (.head _))))

/-- `S({5}) = {1, 1/(2 phi), -phi/2}` with `phi = 2 cos (2 pi / 5) + 1`. -/
theorem screen_5_iff {φ : Rat → K} (hφ : CosMap φ) {c4 c5 h : K} (hh : 2 * h = 1)
    (H4 : ScreenPeriod φ 4 c4) (H5 : ScreenPeriod φ 5 c5) (f : K → K) :
    Passes φ 5 f ↔
      0 ≤ f 1 ∧ 0 ≤ f (((2 * c5 + 1) - 1) * h) ∧ 0 ≤ f (-((2 * c5 + 1) * h)) := by
  obtain ⟨_, _, n1, n2⟩ := node_fifths hφ hh H4 H5
  constructor
  · intro H
    refine ⟨?_, ?_, ?_⟩
    · rw [← hφ.zero' (m := 5) (by decide)]; exact H 0 (by decide)
    · rw [← n1]; exact H 1 (by decide)
    · rw [← n2]; exact H 2 (by decide)
  · intro H r hr
    have hr : r ≤ 2 := hr
    match r, hr with
    | 0, _ => rw [hφ.zero' (by decide)]; exact H.1
    | 1, _ => rw [n1]; exact H.2.1
    | 2, _ => rw [n2]; exact H.2.2
    | r + 3, h => exact absurd h (by omega)

/-- `S({1, ..., 5})` is the six-node list of the exact-depth theorems. -/
theorem screen_1_to_5_iff {φ : Rat → K} (hφ : CosMap φ) {c3 c4 c5 h : K} (hh : 2 * h = 1)
    (H3 : ScreenPeriod φ 3 c3) (H4 : ScreenPeriod φ 4 c4) (H5 : ScreenPeriod φ 5 c5) (f : K → K) :
    (∀ m, 1 ≤ m ∧ m ≤ 5 → Passes φ m f) ↔
      ∀ x, x ∈ [1, 0, -1, -h, ((2 * c5 + 1) - 1) * h, -((2 * c5 + 1) * h)] → 0 ≤ f x := by
  constructor
  · intro H
    have a := (screen_1_to_4_iff hφ hh H3 H4 f).1 (fun m hm => H m ⟨hm.1, by omega⟩)
    have b := (screen_5_iff hφ hh H4 H5 f).1 (H 5 (by decide))
    exact forall_mem_cons (a _ (.head _)) (forall_mem_cons (a _ (.tail _ (.head _)))
      (forall_mem_cons (a _ (.tail _ (.tail _ (.head _))))
      (forall_mem_cons (a _ (.tail _ (.tail _ (.tail _ (.head _)))))
      (forall_mem_cons b.2.1 (forall_mem_cons b.2.2 forall_mem_nil)))))
  · intro H m hm
    by_cases h5 : m = 5
    · subst h5
      exact (screen_5_iff hφ hh H4 H5 f).2 ⟨H _ (.head _),
        H _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
        H _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩
    · refine (screen_1_to_4_iff hφ hh H3 H4 f).2 (fun x hx => H x ?_) m ⟨hm.1, by omega⟩
      exact mem_append_left' [((2 * c5 + 1) - 1) * h, -((2 * c5 + 1) * h)] hx

/-- `S({4, 5})` is the five-node list of the exact-depth theorems. -/
theorem screen_4_5_iff {φ : Rat → K} (hφ : CosMap φ) {c4 c5 h : K} (hh : 2 * h = 1)
    (H4 : ScreenPeriod φ 4 c4) (H5 : ScreenPeriod φ 5 c5) (f : K → K) :
    (∀ m, m = 4 ∨ m = 5 → Passes φ m f) ↔
      ∀ x, x ∈ [1, 0, -1, ((2 * c5 + 1) - 1) * h, -((2 * c5 + 1) * h)] → 0 ≤ f x := by
  constructor
  · intro H
    have a := (screen_4_iff hφ H4 f).1 (H 4 (.inl rfl))
    have b := (screen_5_iff hφ hh H4 H5 f).1 (H 5 (.inr rfl))
    exact forall_mem_cons (a _ (.head _)) (forall_mem_cons (a _ (.tail _ (.head _)))
      (forall_mem_cons (a _ (.tail _ (.tail _ (.head _))))
      (forall_mem_cons b.2.1 (forall_mem_cons b.2.2 forall_mem_nil))))
  · intro H m hm
    cases hm with
    | inl e =>
      subst e
      refine (screen_4_iff hφ H4 f).2 (fun x hx => H x ?_)
      exact mem_append_left' [((2 * c5 + 1) - 1) * h, -((2 * c5 + 1) * h)] hx
    | inr e =>
      subst e
      exact (screen_5_iff hφ hh H4 H5 f).2 ⟨H _ (.head _),
        H _ (.tail _ (.tail _ (.tail _ (.head _)))),
        H _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩

/-- `S({1, ..., 6})` adds the single node `1/2`. -/
theorem screen_1_to_6_iff {φ : Rat → K} (hφ : CosMap φ) {c3 c4 c5 c6 h : K} (hh : 2 * h = 1)
    (H3 : ScreenPeriod φ 3 c3) (H4 : ScreenPeriod φ 4 c4) (H5 : ScreenPeriod φ 5 c5)
    (H6 : ScreenPeriod φ 6 c6) (f : K → K) :
    (∀ m, 1 ≤ m ∧ m ≤ 6 → Passes φ m f) ↔
      ∀ x, x ∈ [1, 0, -1, -h, h, ((2 * c5 + 1) - 1) * h, -((2 * c5 + 1) * h)] → 0 ≤ f x := by
  have n1 := node_sixth hφ hh H3 H4 H6
  have n2 : φ (ratAngle 2 6) = -h := by
    rw [ratAngle_eq (r' := 1) (m' := 3) (by decide) (by decide) (by decide)]
    exact node_third hφ hh H3
  have n3 : φ (ratAngle 3 6) = -1 := by
    rw [ratAngle_eq (r' := 1) (m' := 2) (by decide) (by decide) (by decide)]; exact hφ.half
  constructor
  · intro H
    have a := (screen_1_to_5_iff hφ hh H3 H4 H5 f).1 (fun m hm => H m ⟨hm.1, by omega⟩)
    have b : 0 ≤ f h := by rw [← n1]; exact H 6 (by decide) 1 (by decide)
    exact forall_mem_cons (a _ (.head _)) (forall_mem_cons (a _ (.tail _ (.head _)))
      (forall_mem_cons (a _ (.tail _ (.tail _ (.head _))))
      (forall_mem_cons (a _ (.tail _ (.tail _ (.tail _ (.head _)))))
      (forall_mem_cons b
      (forall_mem_cons (a _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      (forall_mem_cons (a _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        forall_mem_nil))))))
  · intro H m hm
    by_cases h6 : m = 6
    · subst h6
      intro r hr
      have hr : r ≤ 3 := hr
      match r, hr with
      | 0, _ => rw [hφ.zero' (by decide)]; exact H _ (.head _)
      | 1, _ => rw [n1]; exact H _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      | 2, _ => rw [n2]; exact H _ (.tail _ (.tail _ (.tail _ (.head _))))
      | 3, _ => rw [n3]; exact H _ (.tail _ (.tail _ (.head _)))
      | r + 4, h => exact absurd h (by omega)
    · refine (screen_1_to_5_iff hφ hh H3 H4 H5 f).2 (forall_mem_cons (H _ (.head _))
        (forall_mem_cons (H _ (.tail _ (.head _)))
        (forall_mem_cons (H _ (.tail _ (.tail _ (.head _))))
        (forall_mem_cons (H _ (.tail _ (.tail _ (.tail _ (.head _)))))
        (forall_mem_cons (H _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        (forall_mem_cons (H _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
          forall_mem_nil)))))) m ⟨hm.1, by omega⟩

/-- Exact worst depth `Delta(d, {m : S m}) = D` of a period screen under a cosine map. -/
def IsScreenDepth (φ : Rat → K) (S : Nat → Prop) (d : Nat) (D : K) : Prop :=
  (∀ c : List K, c.length ≤ d → (∀ m, S m → Passes φ m (cosPolyEval c)) →
    ∀ t, -1 ≤ t → t ≤ 1 → -D ≤ cosPolyEval c t) ∧
  ∃ (c : List K) (t : K), c.length ≤ d ∧ (∀ m, S m → Passes φ m (cosPolyEval c)) ∧
    -1 ≤ t ∧ t ≤ 1 ∧ cosPolyEval c t = -D

theorem IsWorstDepth.toScreen {φ : Rat → K} {S : Nat → Prop} {L : List K} {d : Nat} {D : K}
    (H : IsWorstDepth d L D)
    (e : ∀ f : K → K, (∀ m, S m → Passes φ m f) ↔ ∀ x, x ∈ L → 0 ≤ f x) :
    IsScreenDepth φ S d D := by
  obtain ⟨h1, c, t, h2, h3, h4, h5, h6⟩ := H
  exact ⟨fun c hc hS => h1 c hc ((e _).1 hS), c, t, h2, (e _).2 h3, h4, h5, h6⟩

/-- Degree-2 depth law on genuine cosine screens. With `g = 2 cos (2 pi / 5) + 1`:
`Delta(2, {1..4}) = 1/2`, `Delta(2, {1..5}) = 5 (2 g - 3) / 8`, `Delta(2, {4, 5}) = g^2 / 8`,
`Delta(2, {1..6}) = 1/8`. -/
theorem deg2_screen_depths {φ : Rat → K} (hφ : CosMap φ) {c3 c4 c5 c6 h : K} (hh : 2 * h = 1)
    (H3 : ScreenPeriod φ 3 c3) (H4 : ScreenPeriod φ 4 c4) (H5 : ScreenPeriod φ 5 c5)
    (H6 : ScreenPeriod φ 6 c6) :
    IsScreenDepth φ (fun m => 1 ≤ m ∧ m ≤ 4) 2 h ∧
    IsScreenDepth φ (fun m => 1 ≤ m ∧ m ≤ 5) 2 (5 * (2 * (2 * c5 + 1) - 3) * h ^ 3) ∧
    IsScreenDepth φ (fun m => m = 4 ∨ m = 5) 2 ((2 * c5 + 1) ^ 2 * h ^ 3) ∧
    IsScreenDepth φ (fun m => 1 ≤ m ∧ m ≤ 6) 2 (h ^ 3) := by
  obtain ⟨hg, h0, _, _⟩ := node_fifths hφ hh H4 H5
  exact ⟨(deg2_P4_depth hh).1.toScreen (screen_1_to_4_iff hφ hh H3 H4),
    (deg2_P5_cum_depth hg h0 hh).toScreen (screen_1_to_5_iff hφ hh H3 H4 H5),
    (deg2_P5_adj_depth hg h0 hh).toScreen (screen_4_5_iff hφ hh H4 H5),
    (deg2_P6_depth hg h0 hh).toScreen (screen_1_to_6_iff hφ hh H3 H4 H5 H6)⟩

/-- Exact cubic critical depths on genuine cosine screens, with their strict separation. -/
theorem deg3_screen_depths {φ : Rat → K} (hφ : CosMap φ) {c3 c4 c5 h r1 t1 r2 t2 : K}
    (hh : 2 * h = 1) (H3 : ScreenPeriod φ 3 c3) (H4 : ScreenPeriod φ 4 c4)
    (H5 : ScreenPeriod φ 5 c5) (hr1 : 0 < r1) (e1 : r1 ^ 2 = 1 + 12 * (2 * c5 + 1) ^ 2)
    (k1 : 6 * (2 * c5 + 1) * t1 = 1 + r1) (hr2 : 0 < r2) (e2 : r2 ^ 2 = 1 + 6 * (2 * c5 + 1) ^ 5)
    (k2 : 6 * (2 * c5 + 1) ^ 2 * t2 = 1 - r2) :
    IsScreenDepth φ (fun m => 1 ≤ m ∧ m ≤ 5) 3 (-(p_star_15 (2 * c5 + 1) t1)) ∧
    IsScreenDepth φ (fun m => m = 4 ∨ m = 5) 3 (-(p_star_45 (2 * c5 + 1) t2)) ∧
    10 * -(p_star_15 (2 * c5 + 1) t1) < 13 ∧ 24 < 10 * -(p_star_45 (2 * c5 + 1) t2) := by
  obtain ⟨hg, h0, _, _⟩ := node_fifths hφ hh H4 H5
  obtain ⟨a, b, c, d⟩ := deg3_P5_separation hg h0 hh hr1 e1 k1 hr2 e2 k2
  exact ⟨a.toScreen (screen_1_to_5_iff hφ hh H3 H4 H5), b.toScreen (screen_4_5_iff hφ hh H4 H5),
    c, d⟩
end Nodes

/-! ### An explicit rational cosine map -/

section Quintic
variable {K : Type u} [OField K]

/-- `(101 z - 46 z^3 + 9 z^5) / 64` at `z = 1 - 4 x`: it interpolates `cos (2 pi x)` at every
folded node of the periods `1, 2, 3, 4, 6`. -/
def quinticCos (x : K) : K :=
  64⁻¹ * (101 * (1 - 4 * x) - 46 * (1 - 4 * x) ^ 3 + 9 * (1 - 4 * x) ^ 5)

/-- The quintic is strictly decreasing on `[0, 1/2]`. -/
theorem quinticCos_anti {x y : K} (h1 : 0 ≤ x) (h2 : x < y) (h3 : 2 * y ≤ 1) :
    quinticCos y < quinticCos x := by
  have h64 : (64 : K) * 64⁻¹ = 1 := lit_inv 63
  have hw : (0 : K) < 64⁻¹ := pos_of_mul (nat_pos 63) (by
    show (0 : K) < 64 * 64⁻¹
    rw [h64]; exact zero_lt_one)
  unfold quinticCos
  generalize (64 : K)⁻¹ = w at *
  generalize hz : 1 - 4 * x = z
  generalize hv : 1 - 4 * y = v
  have hx : x ≤ y := le_of_lt h2
  have z1 : 0 ≤ 1 - z := by
    rw [← hz]; exact le_shift [x] (mul_nonneg (nat_nonneg 4) h1)
  have v2 : 0 ≤ 1 + v := by
    rw [← hv]; exact le_shift [y] (mul_nonneg (nat_nonneg 2) (sub_nonneg h3))
  have d : 0 < z - v := by
    rw [← hz, ← hv]; exact lt_shift [x, y] (mul_pos (nat_pos 3) (sub_pos h2))
  have z2 : 0 ≤ 1 + z := le_shift [z, v] (add_nonneg v2 (le_of_lt d))
  have v1 : 0 ≤ 1 - v := le_shift [z, v] (add_nonneg z1 (le_of_lt d))
  have s3 : 0 ≤ 3 - (z * z + z * v + v * v) := by
    refine nonneg_of_mul two_pos ?_
    exact le_shift [z, v] (add_nonneg (add_nonneg (mul_nonneg (le_of_lt two_pos) (mul_nonneg z1 z2))
      (add_nonneg (mul_nonneg z1 v2) (mul_nonneg z2 v1)))
      (mul_nonneg (le_of_lt two_pos) (mul_nonneg v1 v2)))
  have s0 : 0 ≤ z * z + z * v + v * v := by
    refine nonneg_of_mul two_pos ?_
    exact le_shift [z, v] (add_nonneg (add_nonneg (sq_nonneg z) (sq_nonneg v)) (sq_nonneg (z + v)))
  have q1 := mul_nonneg s3 (add_nonneg (mul_nonneg (nat_nonneg 5) s3) (nat_nonneg 16))
  have q2 := mul_nonneg (sq_nonneg (z - v))
    (add_nonneg s0 (mul_nonneg (nat_nonneg 3) (sq_nonneg (z + v))))
  have q := mul_pos hw (mul_pos d (add_pos' (add_nonneg q1 q2) (nat_pos 7)))
  exact lt_shift [w, z, v] q
end Quintic

/-- The rational quintic is a cosine map on `Rat` carrying the periods `1, 2, 3, 4, 6`. -/
theorem rat_cosine_model : CosMap (quinticCos : Rat → Rat) ∧
    ScreenPeriod (quinticCos : Rat → Rat) 1 (ratAngle 1 1) ∧
    ScreenPeriod (quinticCos : Rat → Rat) 2 (Rat.neg (ratAngle 1 1)) ∧
    ScreenPeriod (quinticCos : Rat → Rat) 3 (Rat.neg (ratAngle 1 2)) ∧
    ScreenPeriod (quinticCos : Rat → Rat) 4 (ratAngle 0 1) ∧
    ScreenPeriod (quinticCos : Rat → Rat) 6 (ratAngle 1 2) := by
  refine ⟨⟨fun x y h1 h2 h3 => quinticCos_anti h1 h2 ?_, by decide +kernel, by decide +kernel⟩,
    ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩,
    ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩,
    ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩,
    ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩,
    ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩⟩
  have e : ratMul (ratNat 2) (ratAngle 1 2) = ratNat 1 := by decide +kernel
  have h4 := mul_le_mul_left (K := Rat) (nat_nonneg 2) h3
  exact le_trans h4 (le_of_eq e)

/-- End-to-end instance over `Rat`: degree `2`, adjacent pair `{3, 4}`, `P = 4 = d + 2`. -/
theorem rat_adjacent_34_no_ray {h : List Rat} (hh : h.length ≤ 2)
    (p3 : Passes quinticCos 3 (meanZeroEval h)) (p4 : Passes quinticCos 4 (meanZeroEval h))
    (t : Rat) : meanZeroEval h t = nat 0 := by
  obtain ⟨m, _, _, h3, h4, _⟩ := rat_cosine_model
  exact adjacent_supercritical_no_ray m (d := 2) (P := 4) h3 h4 (by decide) hh p3 p4 t

/-- A closed cosine-sine orbit with positive sine exists already over `Int`: the quarter turn. -/
theorem int_quarter_orbit : CosSinOrbit 4 (0 : Int) 1 ∧ (0 : Int) < 1 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide⟩

/-! ### Golden benchmarks in `Q(sqrt 5)` -/

/-- One half in `Q(sqrt 5)`. -/
def halfQ5 : QSqrt5 := (2 : QSqrt5)⁻¹

theorem halfQ5_spec : 2 * halfQ5 = 1 := lit_inv 1

/-- The golden ratio in `Q(sqrt 5)`. -/
def phiQ5 : QSqrt5 := PhiExt.phi

theorem phiQ5_spec : phiQ5 * phiQ5 = phiQ5 + 1 ∧ 0 < phiQ5 := ⟨PhiExt.phi_sq, PhiExt.phi_pos⟩

/-- `cos (2 pi / 5) = (phi - 1) / 2` generates a closed orbit of period `5`. -/
theorem golden_orbit5 {K : Type u} [ORing K] {g h : K} (hg : g * g = g + 1) (hh : 2 * h = 1) :
    ChebOrbit 5 ((g - 1) * h) := by
  have hc : 4 * (((g - 1) * h) * ((g - 1) * h)) + 2 * ((g - 1) * h) - 1 = 0 :=
    lc2 [g, h] 1 hg ((2 * h + 1) * ((g - 1) * (g - 1)) + (g - 1)) hh
  generalize (g - 1) * h = c at *
  constructor
  · show 2 * c * (2 * c * (2 * c * (2 * c * c - 1) - c) - (2 * c * c - 1))
      - (2 * c * (2 * c * c - 1) - c) = 1
    exact lc1 [c] (4 * c * c * c - 2 * c * c - 3 * c + 1) hc
  · have h4 : chebT 4 c = c := by
      show 2 * c * (2 * c * (2 * c * c - 1) - c) - (2 * c * c - 1) = c
      exact lc1 [c] (2 * c * c - c - 1) hc
    have h5 : chebT 5 c = 1 := by
      show 2 * c * (2 * c * (2 * c * (2 * c * c - 1) - c) - (2 * c * c - 1))
        - (2 * c * (2 * c * c - 1) - c) = 1
      exact lc1 [c] (4 * c * c * c - 2 * c * c - 3 * c + 1) hc
    show chebT 6 c = c
    rw [chebT_succ_succ, h5, h4]; exact ring_eq [c]

/-- The degree-2 golden depths and the root-free cubic separation hold in `Q(sqrt 5)`. -/
theorem qsqrt5_benchmarks :
    IsWorstDepth 2 [1, 0, -1, -halfQ5, (phiQ5 - 1) * halfQ5, -(phiQ5 * halfQ5)]
      (5 * (2 * phiQ5 - 3) * halfQ5 ^ 3) ∧
    IsWorstDepth 2 [1, 0, -1, (phiQ5 - 1) * halfQ5, -(phiQ5 * halfQ5)]
      (phiQ5 ^ 2 * halfQ5 ^ 3) ∧
    5 * (2 * phiQ5 - 3) * halfQ5 ^ 3 < phiQ5 ^ 2 * halfQ5 ^ 3 ∧
    ∃ c : List QSqrt5, c.length ≤ 3 ∧
      (∀ x, x ∈ [1, 0, -1, (phiQ5 - 1) * halfQ5, -(phiQ5 * halfQ5)] →
        0 ≤ cosPolyEval c x) ∧ 10 * cosPolyEval c (-halfQ5) < -24 :=
  ⟨deg2_P5_cum_depth phiQ5_spec.1 phiQ5_spec.2 halfQ5_spec,
    deg2_P5_adj_depth phiQ5_spec.1 phiQ5_spec.2 halfQ5_spec,
    deg2_P5_separation phiQ5_spec.1 phiQ5_spec.2 halfQ5_spec,
    (deg3_P5_separation_rootfree phiQ5_spec.1 phiQ5_spec.2 halfQ5_spec).2⟩

end BlochSupercell
