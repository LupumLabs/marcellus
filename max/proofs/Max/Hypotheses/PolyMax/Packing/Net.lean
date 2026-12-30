import Max.Hypotheses.PolyMax.Packing.Net.Weighted

/-! # Packing across gaps in a finite metric space

For nested dyadic nets of a nonempty set, sum the scale divided by
the distance to the first point strictly outside the scale ball,
skipping empty searches.
The sum over any finite set of scales is at most `20 * (|P| - 1)`.
The nets exist simultaneously at all integer scales by `exists_net`.
-/

namespace Max.Hypotheses.PolyMax.Packing

open Finset

set_option autoImplicit false
noncomputable section

variable {X : Type*} [MetricSpace X] {P : Finset X} {S : ℤ → Finset X}

/-- The distance estimate for any finite collection of marked net centers,
given a minimizing witness for each mark. -/
theorem Net.sum_div_le (h : Net P S) (ne : P.Nonempty)
    (A : Finset (ℤ × X)) (L : ℤ × X → ℝ)
    (center : ∀ a ∈ A, a.2 ∈ S a.1)
    (realized : ∀ a ∈ A, ∃ y ∈ P, scale a.1 < dist a.2 y ∧ dist a.2 y = L a)
    (minimal : ∀ a ∈ A, ∀ y ∈ P, scale a.1 < dist a.2 y → L a ≤ dist a.2 y) :
    (∑ a ∈ A, scale a.1 / L a) ≤ 20 * ((P.card : ℝ) - 1) := by
  have large (a) (ha : a ∈ A) : scale a.1 < L a := by
    obtain ⟨y, _, lt, eq⟩ := realized a ha
    exact lt.trans_eq eq
  have dyadic (a) (ha : a ∈ A) : ∃ l : ℤ, scale l ≤ L a ∧ L a < scale (l+1) :=
    exists_mem_Ico_zpow ((scale_pos _).trans (large a ha)) (by norm_num : (1:ℝ) < 2)
  classical
  let level (a : ℤ × X) := if e : a ∈ A then (dyadic a e).choose else 0
  have bounds (a) (ha : a ∈ A) : scale (level a) ≤ L a ∧ L a < scale (level a+1) := by
    simp only [level, dif_pos ha]
    exact (dyadic a ha).choose_spec
  refine h.weighted ne A level _ center ?_ ?_ ?_ ?_
  · intro a ha
    have := scale_mono.lt_iff_lt.mp ((large a ha).trans (bounds a ha).2)
    omega
  · intro a ha
    rw [show scale (a.1 - level a) = scale a.1 / scale (level a) from
      zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0) _ _]
    exact div_le_div_of_nonneg_left (scale_pos _).le (scale_pos _) (bounds a ha).1
  · intro a ha
    obtain ⟨y, hy, _, eq⟩ := realized a ha
    exact ⟨y, hy, by rw [eq, ← scale_succ]; exact bounds a ha⟩
  · intro a ha y hy
    exact or_iff_not_imp_left.mpr fun gt =>
      (bounds a ha).1.trans (minimal a ha y hy (lt_of_not_ge gt))

private def eligible (P : Finset X) (k : ℤ) (x : X) : Finset X :=
  P.filter fun y => scale k < dist x y

open scoped Classical in
/-- Distance from x to the nearest site strictly outside the closed scale ball,
or zero if no such site exists. Division by zero skips exactly these marks. -/
def nearest (P : Finset X) (k : ℤ) (x : X) : ℝ :=
  if e : (eligible P k x).Nonempty then
    dist x (((eligible P k x).exists_min_image (dist x) e).choose)
  else 0

theorem nearest_spec {k : ℤ} {x : X} (e : ∃ y ∈ P, scale k < dist x y) :
    (∃ y ∈ P, scale k < dist x y ∧ dist x y = nearest P k x) ∧
      ∀ y ∈ P, scale k < dist x y → nearest P k x ≤ dist x y := by
  have ne : (eligible P k x).Nonempty := by simpa [eligible, filter_nonempty_iff] using e
  rw [nearest, dif_pos ne]
  obtain ⟨m, best⟩ := ((eligible P k x).exists_min_image (dist x) ne).choose_spec
  exact ⟨⟨_, (mem_filter.mp m).1, (mem_filter.mp m).2, rfl⟩,
    fun y hy gt => best y (mem_filter.mpr ⟨hy, gt⟩)⟩

theorem nearest_eq_zero {k : ℤ} {x : X} (e : ¬ ∃ y ∈ P, scale k < dist x y) :
    nearest P k x = 0 := by
  have hn : ¬ (eligible P k x).Nonempty := by simpa [eligible, filter_nonempty_iff] using e
  rw [nearest, dif_neg hn]

/-- Nearest-distance bound on any finite set of marked net centers. -/
theorem Net.sum_le (h : Net P S) (ne : P.Nonempty) (A : Finset (ℤ × X))
    (center : ∀ a ∈ A, a.2 ∈ S a.1) :
    (∑ a ∈ A, scale a.1 / nearest P a.1 a.2) ≤ 20 * ((P.card : ℝ) - 1) := by
  classical
  let B := A.filter fun a => ∃ y ∈ P, scale a.1 < dist a.2 y
  have sub : B ⊆ A := filter_subset _ _
  rw [← sum_subset sub (fun a ha hB => ?_)]
  · exact h.sum_div_le ne B (fun a => nearest P a.1 a.2)
      (fun a ha => center a (sub ha))
      (fun _ ha => (nearest_spec (mem_filter.mp ha).2).1)
      (fun _ ha => (nearest_spec (mem_filter.mp ha).2).2)
  · rw [nearest_eq_zero (fun e => hB (mem_filter.mpr ⟨ha, e⟩)), div_zero]

/-- Across any finite set of scales the sum of the ratios of scale to
nearest eligible distance is at most `20 * (|P| - 1)`. -/
theorem Net.sum_scales_le (h : Net P S) (ne : P.Nonempty) (I : Finset ℤ) :
    (∑ k ∈ I, ∑ x ∈ S k, scale k / nearest P k x) ≤ 20 * ((P.card : ℝ) - 1) := by
  classical
  let layer (k : ℤ) := (S k).image (Prod.mk k)
  have disj : (I : Set ℤ).PairwiseDisjoint layer := by
    intro i _ j _ ne
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, e⟩ := mem_image.mp hb
    exact ne (congrArg Prod.fst e.symm)
  have center (a) (ha : a ∈ I.biUnion layer) : a.2 ∈ S a.1 := by
    obtain ⟨k, _, m⟩ := mem_biUnion.mp ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp m
    exact hx
  have bound := h.sum_le ne _ center
  rw [sum_biUnion disj] at bound
  refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) bound
  exact (sum_image (f := fun a : ℤ × X => scale a.1 / nearest P a.1 a.2)
    (s := S k) (g := Prod.mk k) (fun _ _ _ _ e => congrArg Prod.snd e)).symm

end
end Max.Hypotheses.PolyMax.Packing
