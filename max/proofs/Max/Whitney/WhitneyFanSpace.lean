import Max.Whitney.WhitneyFanSpaceFields
import Max.Whitney.WhitneyFanSpaceChecks

/-!
# Whitney spaces of the square fans

`whitneySpace i` is the span in `Plane box` of the 36 Whitney edge fields of fan `i`.
`whitneyClass_eq` expands each edge class in the common fields and the five representatives.
`whitneySpace_eq` identifies this span with the sum of the common and active spaces.
`fan1_edge_not_mem` separates the Whitney field of edge `01` of fan `1` from the space of fan `0`.
-/

namespace Max.WhitneyFanSpace

open PlanarL2 WhitneyFanGeometry WhitneyFanGeometryData WhitneyFanSpaceData
open FanConstantOne (block)
open FanConstantOneData (middleGram)
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

/-- The span of the Whitney edge classes of fan `i`. -/
def whitneySpace (i : Fin 4) : Submodule ℝ (Plane box) :=
  Submodule.span ℝ (Set.range (edgeClass i))

/-- The common fields and representatives reconstruct every Whitney edge class. -/
theorem whitneyClass_eq (i : Fin 4) (e : Fin 36) :
    edgeClass i e = (∑ a, (commonCoef i e a : ℝ) • common a) +
      ∑ k, (repCoef i e k : ℝ) • representative i k := by
  have coefficients (r : Fin 36) :
      (∑ a, (commonCoef i e a : ℝ) * (commonDof i a r : ℝ)) +
        (∑ k, (repCoef i e k : ℝ) * (if repEdge k = r then 1 else 0)) =
          (if e = r then 1 else 0) := by
    simpa only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, apply_ite, Rat.cast_one, Rat.cast_zero]
      using congrArg (fun q : ℚ => (q : ℝ)) (space_coefficients i e r)
  symm
  calc
    (∑ a, (commonCoef i e a : ℝ) • common a) +
        (∑ k, (repCoef i e k : ℝ) • representative i k) =
        (∑ r, (∑ a, (commonCoef i e a : ℝ) * (commonDof i a r : ℝ)) • edgeClass i r) +
          (∑ r, (∑ k, (repCoef i e k : ℝ) * (if repEdge k = r then 1 else 0)) •
            edgeClass i r) := by
      apply congrArg₂ (· + ·)
      · simp_rw [common_eq_edge_sum i, Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
      · simp_rw [Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [representative_eq_edgeClass]
        simp [mul_ite, ite_smul]
    _ = edgeClass i e := by
      rw [← Finset.sum_add_distrib]
      simp_rw [← add_smul, coefficients, ite_smul, one_smul, zero_smul]
      simp

private theorem edgeClass_mem (i : Fin 4) (e : Fin 36) : edgeClass i e ∈ whitneySpace i :=
  Submodule.subset_span ⟨e, rfl⟩

private theorem common_mem (a : Fin 31) : common a ∈ commonSpace :=
  Submodule.subset_span ⟨a, rfl⟩

private theorem common_combination_mem (i : Fin 4) (k : Fin 5) :
    (∑ a, (coef i k a : ℝ) • common a) ∈ commonSpace :=
  Submodule.sum_smul_mem _ _ fun a _ => common_mem a

private theorem representative_eq_active_add_common (i : Fin 4) (k : Fin 5) :
    representative i k = activeField i k + ∑ a, (coef i k a : ℝ) • common a := by
  rw [activeField, sub_add_cancel]

/-- The common and active spaces span the Whitney space of every fan. -/
theorem whitneySpace_eq (i : Fin 4) :
    commonSpace ⊔ Submodule.span ℝ (Set.range (activeField i)) = whitneySpace i := by
  have common_le : commonSpace ≤ whitneySpace i := by
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => ?_)
    rw [common_eq_edge_sum i a]
    exact Submodule.sum_smul_mem _ _ fun e _ => edgeClass_mem i e
  refine le_antisymm (sup_le common_le ?_) ?_
  · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun k => ?_)
    rw [activeField, representative_eq_edgeClass]
    exact Submodule.sub_mem _ (edgeClass_mem i _) (common_le (common_combination_mem i k))
  · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun e => ?_)
    rw [whitneyClass_eq]
    refine Submodule.add_mem _ (Submodule.sum_smul_mem _ _ fun a _ =>
      Submodule.mem_sup_left (common_mem a)) (Submodule.sum_smul_mem _ _ fun k _ => ?_)
    rw [representative_eq_active_add_common]
    exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨k, rfl⟩))
      (Submodule.mem_sup_left (common_combination_mem i k))

/-- The Whitney field of edge `01` on fan `1` does not lie in the Whitney space of fan `0`. -/
theorem fan1_edge_not_mem : edgeClass 1 (repEdge 0) ∉ whitneySpace 0 := by
  let z : Plane box := activeField 1 0 - ∑ m, (separatorCoef m : ℝ) • activeField 0 m
  have cross (l : Fin 5) :
      ⟪activeField 1 0, activeField 0 l⟫_ℝ = (block middleGram 1 0 0 l : ℝ) := by
    simpa only [zero_add] using tables.cross 0 0 l
  have common_orthogonal : z ∈ commonSpaceᗮ :=
    Submodule.sub_mem _ (activeField_orthogonal 1 0)
      (Submodule.sum_smul_mem _ _ fun m _ => activeField_orthogonal 0 m)
  have active_orthogonal :
      Submodule.span ℝ (Set.range (activeField 0)) ≤ (Submodule.span ℝ {z}).orthogonal := by
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun l => ?_)
    apply (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ) (u := z)).mpr
    simp only [z, inner_sub_left, sum_inner, real_inner_smul_left, cross, tables.gram]
    exact sub_eq_zero.mpr (by exact_mod_cast (separator_table l).symm)
  have fan0_orthogonal : z ∈ (whitneySpace 0)ᗮ := by
    rw [← whitneySpace_eq, ← Submodule.inf_orthogonal]
    exact ⟨common_orthogonal, (Submodule.mem_orthogonal' _ _).mpr fun x hx =>
      Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self z)
        (active_orthogonal hx)⟩
  have value : ⟪z, activeField 1 0⟫_ℝ = (separatorValue : ℝ) := by
    have reverse (m : Fin 5) :
        ⟪activeField 0 m, activeField 1 0⟫_ℝ = (block middleGram 1 0 0 m : ℝ) :=
      (real_inner_comm _ _).trans (cross m)
    simp only [z, inner_sub_left, sum_inner, real_inner_smul_left, reverse, tables.gram]
    exact_mod_cast separator_value
  intro he
  have zero := Submodule.inner_left_of_mem_orthogonal he fan0_orthogonal
  rw [← representative_eq_edgeClass, representative_eq_active_add_common, inner_add_right,
    Submodule.inner_left_of_mem_orthogonal (common_combination_mem 1 0) common_orthogonal,
    add_zero, value] at zero
  exact (Rat.cast_ne_zero.mpr separator_value_ne_zero) zero

end

end Max.WhitneyFanSpace

/-- info: 'Max.WhitneyFanSpace.whitneySpace_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFanSpace.whitneySpace_eq

/-- info: 'Max.WhitneyFanSpace.fan1_edge_not_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFanSpace.fan1_edge_not_mem
