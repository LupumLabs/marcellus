import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ConverseCone

/-! # Conic Carathéodory with the labels retained

A finite nonnegative combination can be reduced to a positive combination
of linearly independent generators. The number of labels is at most the
dimension, with no extra one. In particular the indices remain positions
of actual sources, even if two generators coincide.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ConverseSparse

open Module Finset ConverseCone

set_option autoImplicit false
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : ι → E} {z : E} {s : Finset ι} {w : ι → ℝ}

private theorem relation (h : ¬LinearIndepOn ℝ g s) :
    ∃ f : ι → ℝ, ∑ i ∈ s, f i • g i = 0 ∧ ∃ i ∈ s, 0 < f i := by
  obtain ⟨f, hf, i, hi, ne⟩ := not_linearIndepOn_finset_iff.mp h
  rcases ne.lt_or_gt with lt | gt
  · refine ⟨fun j => -f j, ?_, i, hi, neg_pos.mpr lt⟩
    simp only [neg_smul, sum_neg_distrib, hf, neg_zero]
  · exact ⟨f, hf, i, hi, gt⟩

private theorem shorter [DecidableEq ι] (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ¬LinearIndepOn ℝ g s) : ∃ i ∈ s, ∃ a : ι → ℝ, (∀ j ∈ s.erase i, 0 ≤ a j) ∧
      ∑ j ∈ s.erase i, a j • g j = ∑ j ∈ s, w j • g j := by
  obtain ⟨f, rel, k, hk, pos⟩ := relation h
  let t := s.filter (fun i => 0 < f i)
  obtain ⟨i, hi, low⟩ := t.exists_min_image (fun j => w j / f j)
    ⟨k, mem_filter.mpr ⟨hk, pos⟩⟩
  obtain ⟨mem, hp⟩ := mem_filter.mp hi
  let r := w i / f i
  have hn : 0 ≤ r := div_nonneg (hw i mem) hp.le
  let a (j : ι) := w j - r * f j
  have zero : a i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hp.ne').symm
  refine ⟨i, mem, a, ?_, ?_⟩
  · intro j hj
    have hjs := mem_of_mem_erase hj
    apply sub_nonneg.mpr
    rcases lt_or_ge 0 (f j) with p | p
    · exact (le_div_iff₀ p).mp (low _ (mem_filter.mpr ⟨hjs, p⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos hn p).trans (hw j hjs)
  · rw [sum_erase _ (by rw [zero, zero_smul])]
    simp only [a, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, rel, smul_zero, sub_zero]

/-- Shrink the support until the generators are independent, dropping any zero weights. -/
theorem independent (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∑ i ∈ s, w i • g i = z) :
    ∃ (t : Finset ι) (a : ι → ℝ), LinearIndepOn ℝ g t ∧
      (∀ i ∈ t, 0 < a i) ∧ ∑ i ∈ t, a i • g i = z := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases ok : LinearIndepOn ℝ g s
    · refine ⟨s.filter (fun i => 0 < w i), w, ok.mono (filter_subset _ _),
        fun i hi => (mem_filter.mp hi).2, ?_⟩
      rw [sum_filter_of_ne, hz]
      intro i hi ne
      exact lt_of_le_of_ne (hw i hi) fun eq => ne (by rw [← eq, zero_smul])
    obtain ⟨i, hi, a, ha, he⟩ := shorter hw ok
    exact ih _ (erase_ssubset hi) ha (he.trans hz)

/-- Exact positive representation on at most finrank original generators. -/
theorem sparse [FiniteDimensional ℝ E] (hz : z ∈ hull g) :
    ∃ (t : Finset ι) (a : ι → ℝ), t.card ≤ finrank ℝ E ∧ LinearIndepOn ℝ g t ∧
      (∀ i ∈ t, 0 < a i) ∧ ∑ i ∈ t, a i • g i = z := by
  obtain ⟨s, w, hw, he⟩ := hz
  obtain ⟨t, a, ht, ha, eq⟩ := independent hw he
  refine ⟨t, a, ?_, ht, ha, eq⟩
  have h : LinearIndependent ℝ (fun i : t => g i) := ht
  simpa using h.fintype_card_le_finrank

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ConverseSparse
