import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeExact

/-! # Completing the support to a pair of independent sources

On failure every direction in the two-dimensional quotient is attainable.
A nonnegative conic representation of the target can therefore be taken
on exactly two independent source columns. One or both weights may be zero.
The completion uses actual sources in the same prescribed set.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeBasis

open ConverseCone ConverseSparse Finset Module

set_option autoImplicit false
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {g : ι → E}

/-- Enlarge the support to a basis using only columns of the original family. -/
theorem basis (h : ∀ x, x ∈ hull g) {s : Finset ι} (hs : LinearIndepOn ℝ g s) :
    ∃ t : Finset ι, s ⊆ t ∧ LinearIndepOn ℝ g t ∧ t.card = finrank ℝ E := by
  classical
  obtain ⟨b,_,sub,span,ind⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  have full : Submodule.span ℝ (g '' b) = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨t,w,_,rfl⟩ := h z
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (span (Set.mem_image_of_mem g (Set.mem_univ i)))
  have hfin : b.Finite := ind.finite
  letI := hfin.fintype
  have li : LinearIndependent ℝ (fun i : b => g i.val) := ind
  have eq := finrank_span_eq_card li
  rw [show Set.range (fun i : b => g i.val) = g '' b from (Set.image_eq_range g b).symm,
    full, finrank_top] at eq
  refine ⟨hfin.toFinset, fun i hi => hfin.mem_toFinset.mpr (sub hi),?_,?_⟩
  · rwa [Set.Finite.coe_toFinset]
  simpa using eq.symm

/-- In dimension two the completed support has two elements. Nonnegative
coefficients allow exact completion of a singleton or the empty set. -/
theorem pair (dim : finrank ℝ E = 2) (h : ∀ x, x ∈ hull g) (z : E) :
    ∃ (p : Fin 2 → ι) (w : Fin 2 → ℝ), LinearIndependent ℝ (g ∘ p) ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i • g (p i) = z := by
  classical
  obtain ⟨s,v,_,ind,pos,eq⟩ := sparse (h z)
  obtain ⟨t,sub,li,card⟩ := basis h ind
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (↥t) = 2 by simpa [dim] using card)).symm
  let w (i : ι) := if i ∈ s then v i else 0
  refine ⟨fun i => (e i).val,fun i => w (e i).val,?_,?_,?_⟩
  · exact (show LinearIndependent ℝ (fun i : t => g i.val) from li).comp e e.injective
  · intro i
    dsimp only [w]
    split
    · exact (pos _ ‹_›).le
    exact le_rfl
  calc
    _ = ∑ i : t, w i.val • g i.val := e.sum_comp (fun i => w i.val • g i.val)
    _ = ∑ i ∈ t, w i • g i := sum_coe_sort t (fun i => w i • g i)
    _ = z := by
      simp only [w,ite_smul,zero_smul,sum_ite_mem,inter_eq_right.mpr sub,eq]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeBasis
