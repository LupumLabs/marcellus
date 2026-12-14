import Navier.RegisteredSchur.ProjectionResidual

/-! A finite control for restricting the pairing check to the interior bubbles. -/

namespace Navier.RegisteredFluxResidual.FluxResidualControls

open Navier.RegisteredSchur
open PhysicalSchur ProjectionResidual RectangularField RegisteredTrace TraceSchur

set_option autoImplicit false
set_option warningAsError true

/-- At degree four the zero reconstruction agrees with this physical load on
the full bubble span. The coherent edge column detects the missing load. -/
theorem bubbleOnly_control :
    let e := boundaryCurl 4 (.inl (11, false))
    (∀ w ∈ Submodule.span ℝ (Set.range (bubbleField 4)),
      inner ℝ w e = inner ℝ w (0 : PatchField)) ∧
      (∃ w ∈ registeredGradientSpan 4, inner ℝ w e = 891 / 7072) ∧
      0 < ‖(registeredGradientSpan 4).starProjection e‖ ^ 2 := by
  let row : RowIndex := .inl (11, false)
  let e := boundaryCurl 4 row
  let a : EdgeData := ⟨fun _ => 0, (1, 0), 0⟩
  let w := edgeFieldMap 4 a.value
  have hw : w ∈ registeredGradientSpan 4 := by
    have basis : (∑ i, a.value i • Pi.single i (1 : ℝ)) = a.value := by
      simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using Finset.univ_sum_single a.value
    have expand : w = ∑ i, a.value i • edgeField 4 i := by
      calc
        w = edgeFieldMap 4 (∑ i, a.value i • Pi.single i (1 : ℝ)) :=
          congrArg (edgeFieldMap 4) basis.symm
        _ = _ := by simp only [map_sum, map_smul, edgeField]
    rw [expand]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr i, rfl⟩)
  have paired : inner ℝ w e = 891 / 7072 := by
    have read := edgeField_row (p := 4) (by decide) a row
    change inner ℝ w e = ((registeredRead 4 a).ordinary 11).1 at read
    exact read.trans horizontal_midpoint_witness.1
  have bubbles : Submodule.span ℝ (Set.range (bubbleField 4)) ≤ (ℝ ∙ e)ᗮ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (bubbleField_row_zero (by decide) i row)
  refine ⟨?_, ⟨w, hw, paired⟩, ?_⟩
  · intro v hv
    rw [inner_zero_right]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bubbles hv)
  · refine pow_pos (norm_pos_iff.mpr ?_) 2
    intro zero
    have orthogonal := (registeredGradientSpan 4).starProjection_apply_eq_zero_iff.mp zero
    have equality := orthogonal w hw
    change inner ℝ w e = 0 at equality
    rw [paired] at equality
    norm_num at equality

end Navier.RegisteredFluxResidual.FluxResidualControls

/-- info: 'Navier.RegisteredFluxResidual.FluxResidualControls.bubbleOnly_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredFluxResidual.FluxResidualControls.bubbleOnly_control
