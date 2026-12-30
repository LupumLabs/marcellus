import Max.Hypotheses.PolyMax.Packing.Incidence.Grid

/-! # A line count controls the sum of squared shell widths

Count pairs of a shell and a lattice line containing a zero in that
shell. Disjointness makes the chosen zeros distinct on each fixed line.
-/

namespace Max.Hypotheses.PolyMax.Packing.Incidence

open Metric Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {n L : ℕ} {p : Fin n → Space} {u : Space → ℝ}

open scoped Classical in
private theorem Lines.upper (lines : Lines p u L) (A : Finset ι) (E : ι → Set Space)
    (disj : (A : Set ι).PairwiseDisjoint E)
    (off : ∀ a ∈ A, ∀ y ∈ E a, ∀ j, y ≠ p j) (c : Space) (h : ℝ) (l : Axis) :
    (A.filter fun a => Hits c h u (E a) l).card ≤ L := by
  classical
  let B := A.filter fun a => Hits c h u (E a) l
  have sub : B ⊆ A := filter_subset _ _
  have hit (a) (ha : a ∈ B) : Hits c h u (E a) l := (mem_filter.mp ha).2
  let f (a : ι) := if e : a ∈ B then (hit a e).choose else 0
  have hf (a) (ha : a ∈ B) : f a ∈ E a ∧ u (f a) = 0 ∧
      f a (l.1+1) = c (l.1+1) + h * l.2.1 ∧ f a (l.1+2) = c (l.1+2) + h * l.2.2 := by
    rw [show f a = _ from dif_pos ha]
    exact (hit a ha).choose_spec
  have inj : Set.InjOn f (B : Set ι) := by
    intro a ha b hb e
    by_contra ne
    exact Set.disjoint_left.mp (disj (sub ha) (sub hb) ne) (hf a ha).1 (e.symm ▸ (hf b hb).1)
  let base : Space := WithLp.toLp 2 fun i => c i + h * if i = l.1+1 then l.2.1 else l.2.2
  change B.card ≤ L
  rw [← card_image_of_injOn inj]
  refine lines l.1 base _ ?_
  intro y hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  obtain ⟨m, z, e, d⟩ := hf a ha
  refine ⟨off a (sub ha) _ m, z, fun k ne => ?_⟩
  have cyclic : ∀ i j : Fin 3, j ≠ i → j = i+1 ∨ j = i+2 := by decide
  rcases cyclic l.1 k ne with rfl|rfl
  · simpa [base] using e
  have diff : ∀ i : Fin 3, i+2 ≠ i+1 := by decide
  simpa [base, diff] using d

private theorem spacing (A : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ A, 0 < w i)
    {R : ℝ} (hr : 0 < R) : ∃ h, 0 < h ∧ h ≤ R ∧ ∀ i ∈ A, h ≤ w i / 32 := by
  let I := insert R (A.image fun i => w i / 32)
  let h := I.min' (insert_nonempty _ _)
  have pos : 0 < h := by
    have m : h ∈ I := min'_mem _ _
    rcases mem_insert.mp m with e|e
    · exact e.symm ▸ hr
    obtain ⟨i, hi, e⟩ := mem_image.mp e
    exact e ▸ div_pos (hw i hi) (by norm_num)
  exact ⟨h, pos, min'_le _ _ (mem_insert_self _ _), fun i hi =>
    min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ hi))⟩

/-- For arbitrary disjoint cubical shells, translated sign witnesses and a
coordinate-line zero bound control the sum of squared widths. Empty
families and nonisolated zeros along other directions are allowed. -/
theorem sum_widths (lines : Lines p u L)
    (cont : ∀ y, (∀ i, y ≠ p i) → ContinuousAt u y)
    (A : Finset ι) (x : ι → Space) (s w : ι → ℝ)
    (hw : ∀ a ∈ A, 0 < w a) (signs : ∀ a ∈ A, Signs u (x a) (s a) (w a))
    (disj : (A : Set ι).PairwiseDisjoint fun a => shell (x a) (s a) (w a))
    (off : ∀ a ∈ A, ∀ y ∈ shell (x a) (s a) (w a), ∀ i, y ≠ p i)
    (c : Space) {R : ℝ} (hr : 0 < R)
    (inside : ∀ a ∈ A, shell (x a) (s a) (w a) ⊆ ball c R) :
    ∑ a ∈ A, w a ^ 2 ≤ 995328 * L * R ^ 2 := by
  classical
  obtain ⟨h, hh, small, fine⟩ := spacing A w hw hr
  let E (a : ι) := shell (x a) (s a) (w a)
  have pairs :
      (∑ a ∈ A, (((grid R h).filter (Hits c h u (E a))).card : ℝ)) ≤
        ((grid R h).card : ℝ) * L := by
    simp_rw [← sum_boole]
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun l _ => ?_
    rw [sum_boole]
    exact_mod_cast lines.upper A E disj off c h l
  have low :
      (∑ a ∈ A, (w a / (64*h))^2) ≤
        9 * ∑ a ∈ A, (((grid R h).filter (Hits c h u (E a))).card : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => (signs i hi).lower hh (fine i hi) (inside i hi)
      (fun y hy => cont y (off i hi y hy))
  simp_rw [div_pow, ← sum_div] at low
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < (64*h)^2)).mp
  calc
    _ ≤ 9 * (27 * (R/h)^2 * L) := low.trans (mul_le_mul_of_nonneg_left
      (pairs.trans (mul_le_mul_of_nonneg_right (grid_card hh small) (Nat.cast_nonneg _)))
      (by norm_num))
    _ = _ := by field_simp; ring

end
end Max.Hypotheses.PolyMax.Packing.Incidence
