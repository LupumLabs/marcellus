import Max.Remeshing.RemeshingProjectionCycle
import Mathlib.Data.Fintype.Powerset

/-! # First complete prefixes in a certified projection catalog

The intersection and gap for each appearing subset are supplied certificate
data. The recurrence is checked for each possible last newly appearing target.
This is the termwise form of the report's maximum-over-deletions recurrence.
-/

namespace Max.RemeshingProjectionCatalog

open Max.RemeshingProjectionCycle Finset

set_option autoImplicit false

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [DecidableEq ι]

structure Certificate (p : ι → Projection H) where
  intersection : Finset ι → Projection H
  fixed_iff : ∀ s x, intersection s x = x ↔ ∀ i ∈ s, p i x = x
  gap : Finset ι → ℝ
  gap_pos : ∀ s : Finset ι, s.Nonempty → 0 < gap s
  gap_bound : ∀ s : Finset ι, s.Nonempty → ∀ x,
    gap s * ‖x - intersection s x‖ ^ 2 ≤ ∑ i ∈ s, ‖x - p i x‖ ^ 2
  bound : Finset ι → ℝ
  bound_pos : ∀ s, 0 < bound s
  singleton : ∀ i, 1 ≤ bound {i}
  recurrence : ∀ (s : Finset ι) (k : ι), k ∈ s → (s.erase k).Nonempty →
    (((s.card : ℝ) + 3) * bound (s.erase k) + 1) ≤ gap s * bound s

omit [DecidableEq ι] in
private theorem attach_nonempty (s : Finset ι) (large : 1 < s.card) : s.attach.Nonempty := by
  apply Finset.card_pos.mp
  simpa only [Finset.card_attach] using (by omega : 0 < s.card)

/-- The recurrence in the report, with value one also on the empty subset. -/
noncomputable def computedBound (gap : Finset ι → ℝ) (s : Finset ι) : ℝ :=
  if large : 1 < s.card then
    (((s.card : ℝ) + 3) * s.attach.sup' (attach_nonempty s large)
      (fun k => computedBound gap (s.erase k.val)) + 1) / gap s
  else 1
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem k.property

private theorem computedBound_pos (gap : Finset ι → ℝ)
    (positive : ∀ s : Finset ι, s.Nonempty → 0 < gap s) (s : Finset ι) :
    0 < computedBound gap s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [computedBound]
    split
    next large =>
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
      let k : {i // i ∈ s} := ⟨i, hi⟩
      have smaller := ih (s.erase i) (Finset.erase_ssubset hi)
      have leMax := Finset.le_sup' (fun k : {i // i ∈ s} => computedBound gap (s.erase k.val))
        (Finset.mem_attach s k)
      have maxPos : 0 < s.attach.sup' (attach_nonempty s large)
          (fun k => computedBound gap (s.erase k.val)) := smaller.trans_le leMax
      exact div_pos (add_pos (mul_pos (by positivity) maxPos) (by norm_num)) (positive s ⟨i, hi⟩)
    · norm_num

private theorem computedBound_recurrence (gap : Finset ι → ℝ)
    (positive : ∀ s : Finset ι, s.Nonempty → 0 < gap s)
    (s : Finset ι) (i : ι) (hi : i ∈ s) (others : (s.erase i).Nonempty) :
    (((s.card : ℝ) + 3) * computedBound gap (s.erase i) + 1) ≤ gap s * computedBound gap s := by
  have large : 1 < s.card := by
    have count := Finset.card_erase_add_one hi
    have left := Finset.card_pos.mpr others
    omega
  let k : {i // i ∈ s} := ⟨i, hi⟩
  let A := s.attach.sup' (attach_nonempty s large) (fun k => computedBound gap (s.erase k.val))
  have leMax : computedBound gap (s.erase i) ≤ A :=
    Finset.le_sup' (fun k : {i // i ∈ s} => computedBound gap (s.erase k.val)) (Finset.mem_attach s k)
  have expand : computedBound gap s = (((s.card : ℝ) + 3) * A + 1) / gap s := by
    rw [computedBound, dif_pos large]
  have nonnegative : 0 ≤ (s.card : ℝ) + 3 := by positivity
  calc
    _ ≤ ((s.card : ℝ) + 3) * A + 1 :=
      add_le_add (mul_le_mul_of_nonneg_left leMax nonnegative) le_rfl
    _ = _ := by rw [expand]; field_simp [(positive s ⟨i, hi⟩).ne']

/-- Construct the recurrence from the intersection and subset gap certificates. -/
noncomputable def Certificate.ofGaps {p : ι → Projection H}
    (intersection : Finset ι → Projection H)
    (fixed_iff : ∀ s x, intersection s x = x ↔ ∀ i ∈ s, p i x = x)
    (gap : Finset ι → ℝ)
    (positive : ∀ s : Finset ι, s.Nonempty → 0 < gap s)
    (gap_bound : ∀ s : Finset ι, s.Nonempty → ∀ x,
      gap s * ‖x - intersection s x‖ ^ 2 ≤ ∑ i ∈ s, ‖x - p i x‖ ^ 2) : Certificate p where
  intersection := intersection
  fixed_iff := fixed_iff
  gap := gap
  gap_pos := positive
  gap_bound := gap_bound
  bound := computedBound gap
  bound_pos := computedBound_pos gap positive
  singleton := fun i => by rw [computedBound]; simp
  recurrence := computedBound_recurrence gap positive

/-- The first complete prefix ends in one index absent from every earlier prefix.
The remaining word is unconstrained. -/
theorem first_complete_prefix (w : List ι) (nonempty : w ≠ []) :
    ∃ (u : List ι) (k : ι) (v : List ι),
      w = u ++ k :: v ∧ k ∈ w.toFinset ∧ u.toFinset = w.toFinset.erase k := by
  induction w using List.reverseRecOn with
  | nil => exact (nonempty rfl).elim
  | append_singleton w a ih =>
    by_cases seen : a ∈ w.toFinset
    · have prior : w ≠ [] := by
        intro eq
        subst w
        simp at seen
      obtain ⟨u, k, v, split, last, earlier⟩ := ih prior
      have support : (w ++ [a]).toFinset = w.toFinset := by
        ext i
        simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
        exact ⟨fun h => h.elim id (fun eq => eq ▸ List.mem_toFinset.mp seen), Or.inl⟩
      exact ⟨u, k, v ++ [a], by rw [split]; simp [List.append_assoc],
        by rwa [support], by rwa [support]⟩
    · have support : (w ++ [a]).toFinset = insert a w.toFinset := by
        ext i
        simp
      exact ⟨w, a, [], rfl, by rw [support]; exact mem_insert_self _ _,
        by rw [support, Finset.erase_insert seen]⟩

private theorem fixes_intersection {p : ι → Projection H} (c : Certificate p)
    (s : Finset ι) (x : H) (i : ι) (inside : i ∈ s) :
    p i (c.intersection s x) = c.intersection s x :=
  (c.fixed_iff s _).mp ((c.intersection s).idempotent x) i inside

/-- A word can move its input by at most twice its distance from the fixed
intersection of all its appearing projections. -/
theorem distance_controls_displacement {p : ι → Projection H} (c : Certificate p)
    (w : List ι) (x : H) :
    ‖wordMap (w.map p) x - x‖ ≤ 2 * ‖x - c.intersection w.toFinset x‖ := by
  let y := c.intersection w.toFinset x
  have fixed : wordMap (w.map p) y = y := by
    apply wordMap_fixes
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact fixes_intersection c w.toFinset x i (List.mem_toFinset.mpr hi)
  have difference : wordMap (w.map p) (x - y) - (x - y) = wordMap (w.map p) x - x := by
    rw [map_sub, fixed, sub_sub_sub_cancel_right]
  rw [← difference]
  exact (norm_sub_le _ _).trans (by linarith [wordMap_contraction (w.map p) (x - y)])

private theorem weighted_square (a b u k : ℝ) (hk : 0 < k)
    (ha : a ^ 2 ≤ k * u) : (a + b) ^ 2 ≤ (k + 1) * (u + b ^ 2) := by
  apply (mul_le_mul_iff_right₀ hk).mp
  apply sub_nonneg.mp
  have nonnegative := add_nonneg
    (mul_nonneg (show 0 ≤ k + 1 by linarith) (sub_nonneg.mpr ha)) (sq_nonneg (a - k * b))
  convert nonnegative using 1
  ring

private theorem singleton_distance {p : ι → Projection H} (c : Certificate p)
    (k : ι) (w : List ι) (x : H) (support : w.toFinset = {k}) :
    ‖x - c.intersection {k} x‖ ^ 2 ≤
      c.bound {k} * (‖x‖ ^ 2 - ‖wordMap (w.map p) x‖ ^ 2) := by
  have unique (i : ι) (hi : i ∈ w) : i = k :=
    mem_singleton.mp (support ▸ List.mem_toFinset.mpr hi)
  have endpoint : wordMap (w.map p) x = p k x := by
    cases w with
    | nil => simp at support
    | cons j rest =>
      have hj := unique j (List.mem_cons_self ..)
      simp only [List.map_cons, wordMap_cons, hj]
      apply wordMap_fixes
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      rw [unique i (List.mem_cons_of_mem _ hi)]
      exact (p k).idempotent x
  have fixed : c.intersection {k} (p k x) = p k x := by
    apply (c.fixed_iff _ _).mpr
    intro j hj
    rw [mem_singleton.mp hj]
    exact (p k).idempotent x
  have distance := (c.intersection {k}).residual_le_of_fixed x (p k x) fixed
  have square := pow_le_pow_left₀ (norm_nonneg _) distance 2
  have energy : ‖x‖ ^ 2 - ‖wordMap (w.map p) x‖ ^ 2 = ‖x - p k x‖ ^ 2 := by
    rw [endpoint]
    linarith [(p k).pythagoras x]
  rw [energy]
  exact square.trans (by simpa using mul_le_mul_of_nonneg_right (c.singleton k) (sq_nonneg ‖x - p k x‖))

/-- A finite word needs only the certificates of its appearing subsets. The
induction stops at the first prefix containing all current indices. -/
theorem subset_distance_sq {p : ι → Projection H} (c : Certificate p) (s : Finset ι) :
    ∀ (w : List ι) (x : H), w.toFinset = s → s.Nonempty →
      ‖x - c.intersection s x‖ ^ 2 ≤
        c.bound s * (‖x‖ ^ 2 - ‖wordMap (w.map p) x‖ ^ 2) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro w x support nonempty
    have wordNonempty : w ≠ [] := by
      intro eq
      subst w
      simp at support
      subst s
      exact Finset.not_nonempty_empty nonempty
    obtain ⟨u, k, v, split, last, earlier⟩ := first_complete_prefix w wordNonempty
    rw [support] at last earlier
    by_cases oldNonempty : (s.erase k).Nonempty
    · let t := s.erase k
      let z := wordMap (u.map p) x
      let y := p k z
      let D₀ := ‖x‖ ^ 2 - ‖z‖ ^ 2
      let D := ‖x‖ ^ 2 - ‖wordMap (w.map p) x‖ ^ 2
      let B := c.bound t
      have Dnonneg : 0 ≤ D := sub_nonneg.mpr (wordMap_sq_contraction _ _)
      have decomposed : wordMap (w.map p) x = wordMap (v.map p) y := by
        rw [split, List.map_append, wordMap_append]
        rfl
      have prefixLoss : D₀ + ‖z - y‖ ^ 2 ≤ D := by
        have energy := (p k).pythagoras z
        have remaining := wordMap_sq_contraction (v.map p) y
        dsimp only [D₀, D, y] at remaining ⊢
        rw [decomposed]
        linarith
      have D₀le : D₀ ≤ D := (le_add_of_nonneg_right (sq_nonneg ‖z - y‖)).trans prefixLoss
      have oldDistance : ‖x - c.intersection t x‖ ^ 2 ≤ B * D₀ :=
        ih t (Finset.erase_ssubset last) u x earlier oldNonempty
      have oldEach (i : ι) (hi : i ∈ t) : ‖x - p i x‖ ^ 2 ≤ B * D := by
        have comparable :=
          (p i).residual_le_of_fixed x _ (fixes_intersection c t x i hi)
        exact ((pow_le_pow_left₀ (norm_nonneg _) comparable 2).trans oldDistance).trans
          (mul_le_mul_of_nonneg_left D₀le (c.bound_pos t).le)
      have movement := distance_controls_displacement c u x
      rw [earlier, norm_sub_rev] at movement
      have motionSq : ‖x - z‖ ^ 2 ≤ (4 * B) * D₀ := by
        have square := pow_le_pow_left₀ (norm_nonneg _) movement 2
        change ‖x - z‖ ^ 2 ≤ (2 * ‖x - c.intersection t x‖) ^ 2 at square
        nlinarith only [square, oldDistance]
      have newEach : ‖x - p k x‖ ^ 2 ≤ (4 * B + 1) * D := by
        have close := (p k).residual_le_of_fixed x y ((p k).idempotent z)
        have triangle : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
          rw [show x - y = (x - z) + (z - y) by abel]
          exact norm_add_le _ _
        have attempt := pow_le_pow_left₀ (norm_nonneg _) (close.trans triangle) 2
        have positive : 0 < 4 * B := mul_pos (by norm_num) (c.bound_pos t)
        exact (attempt.trans (weighted_square _ _ _ _ positive motionSq)).trans
          (mul_le_mul_of_nonneg_left prefixLoss (by linarith))
      have oldSum : (∑ i ∈ t, ‖x - p i x‖ ^ 2) ≤ (t.card : ℝ) * (B * D) := by
        calc
          _ ≤ ∑ _i ∈ t, B * D := Finset.sum_le_sum oldEach
          _ = _ := by simp [nsmul_eq_mul]
      have count : (t.card : ℝ) + 1 = (s.card : ℝ) := by
        exact_mod_cast Finset.card_erase_add_one last
      have sums : (∑ i ∈ s, ‖x - p i x‖ ^ 2) ≤ (((s.card : ℝ) + 3) * B + 1) * D := by
        calc
          _ = (∑ i ∈ t, ‖x - p i x‖ ^ 2) + ‖x - p k x‖ ^ 2 :=
            (Finset.sum_erase_add _ _ last).symm
          _ ≤ (t.card : ℝ) * (B * D) + (4 * B + 1) * D := add_le_add oldSum newEach
          _ = _ := by rw [← count]; ring
      apply (mul_le_mul_iff_right₀ (c.gap_pos s nonempty)).mp
      calc
        _ ≤ ∑ i ∈ s, ‖x - p i x‖ ^ 2 := c.gap_bound s nonempty x
        _ ≤ (((s.card : ℝ) + 3) * B + 1) * D := sums
        _ ≤ (c.gap s * c.bound s) * D :=
          mul_le_mul_of_nonneg_right (c.recurrence s k last oldNonempty) Dnonneg
        _ = _ := mul_assoc _ _ _
    · have single : s = {k} := by
        have empty : s.erase k = ∅ := Finset.not_nonempty_iff_eq_empty.mp oldNonempty
        calc
          s = insert k (s.erase k) := (Finset.insert_erase last).symm
          _ = {k} := by simp [empty]
      rw [single]
      exact singleton_distance c k w x (support.trans single)

/-- This endpoint estimate includes the empty word. A finite word requires no scheduling premise. -/
theorem catalog_endpoint_sq {p : ι → Projection H} (c : Certificate p) (w : List ι) (x : H) :
    ‖wordMap (w.map p) x - x‖ ^ 2 ≤ 8 * c.bound w.toFinset * loss (w.map p) x := by
  cases w with
  | nil => simp [loss]
  | cons i w =>
    have hasIndex : (i :: w).toFinset.Nonempty :=
      ⟨i, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
    have distance := subset_distance_sq c _ (i :: w) x rfl hasIndex
    rw [← word_loss] at distance
    have bound := distance_controls_displacement c (i :: w) x
    have square := pow_le_pow_left₀ (norm_nonneg _) bound 2
    nlinarith only [distance, square]

/-- One constant works for all finite words over a fixed finite catalog. -/
theorem finite_catalog_endpoint_sq [Fintype ι] {p : ι → Projection H} (c : Certificate p) :
    ∃ A : ℝ, 0 < A ∧ ∀ (w : List ι) (x : H),
      ‖wordMap (w.map p) x - x‖ ^ 2 ≤ 8 * A * loss (w.map p) x := by
  let A := (Finset.univ : Finset (Finset ι)).sup' ⟨∅, Finset.mem_univ _⟩ c.bound
  have major (s : Finset ι) : c.bound s ≤ A := Finset.le_sup' _ (Finset.mem_univ s)
  refine ⟨A, (c.bound_pos ∅).trans_le (major ∅), ?_⟩
  intro w x
  exact (catalog_endpoint_sq c w x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (major w.toFinset) (by norm_num))
      (loss_nonnegative (w.map p) x))

section RecurrenceControls

/-- The rational gaps reported for the rectangle catalog, indexed by A, B, S.
The matrix gap inequalities are a separate input to the catalog theorem. -/
def rectangleGap (s : Finset (Fin 3)) : ℚ := if 0 ∈ s ∧ 1 ∈ s then 4 / 5 else 1

def rectangleBound (s : Finset (Fin 3)) : ℚ :=
  if s.card ≤ 1 then 1 else if s.card = 2 then 6 / rectangleGap s else 115 / 2

/-- Kernel checks for the termwise recurrence and its attained maximum. -/
theorem rectangle_recurrence :
    rectangleBound ∅ = 1 ∧ (∀ i, rectangleBound {i} = 1) ∧
    (∀ s, 0 < rectangleGap s ∧ 0 < rectangleBound s ∧ rectangleBound s ≤ 115 / 2) ∧
    (∀ (s : Finset (Fin 3)) (k : Fin 3), k ∈ s → (s.erase k).Nonempty →
      (((s.card : ℚ) + 3) * rectangleBound (s.erase k) + 1) ≤ rectangleGap s * rectangleBound s) ∧
    rectangleBound Finset.univ = 115 / 2 := by
  decide +kernel

/-- Repeats and disorder leave the first complete prefix at the last first occurrence. -/
theorem first_complete_controls :
    ([] : List (Fin 3)).toFinset = ∅ ∧
    ([1, 1, 1] : List (Fin 3)).toFinset = {1} ∧
    ([0, 2, 0, 2] : List (Fin 3)).toFinset =
      ([0, 2, 0, 2, 1, 0, 1] : List (Fin 3)).toFinset.erase 1 ∧
    ([2, 1, 2, 1] : List (Fin 3)).toFinset =
      ([2, 1, 2, 1, 0, 2] : List (Fin 3)).toFinset.erase 0 := by
  decide +kernel

end RecurrenceControls

end Max.RemeshingProjectionCatalog
