import Max.Arithmetic.HeightDependentMidpoint

/-! The fixed midpoint inverse substitution and its physical work violation. -/

namespace Max.HeightDependentMidpointRegressions

open Max.NearTangentSlabGeometry (delta currentChart fieldChart fieldChart_symm_apply
  fieldHeight current currentDomain fieldDomain intersection retainedLeft stripLower)
open Max.IndependentSlabGeometry (Point referenceCell currentHeight currentChart_symm_apply)
open Max.NearTangentSlabMidpoint (midpointCut)
open Max.NearTangentSlabBounds (currentMetric)
open Max.IndependentSlabMetrics (current_metric_eq)
open Max.HeightDependentMidpointGeometry (field fieldUsingCurrentInverse pairing_density
  pairing_using_current_inverse_density fullWork wrongSplitWork)
open Max.HeightDependentMidpointMetrics (volumeMetric volume_metric_eq)
open Max.HeightDependentMidpoint Max.MixedPairing Matrix Set
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

def inverseProbe : Point := (-1 / 2, 1 / 2, 1 / 2)

/-- Both inverse images of the physical probe are admitted, with different
reference heights in the two charts. Both field evaluations use the field derivative. -/
theorem inverse_evaluation_probe :
    inverseProbe ∈ retainedLeft ∧
    fieldChart.symm inverseProbe = (-1 / 2, 1 / 2, 5 / 16 + delta) ∧
    currentChart.symm inverseProbe = (-1 / 2, 1 / 2, 1 / 4) ∧
    fieldChart.symm inverseProbe ∈ referenceCell ∧ currentChart.symm inverseProbe ∈ referenceCell ∧
    ⟪current ![1] inverseProbe, field ![0, 1] inverseProbe⟫_ℝ = -15 / 128 - 3 * delta / 8 ∧
    ⟪current ![1] inverseProbe, fieldUsingCurrentInverse ![0, 1] inverseProbe⟫_ℝ = -3 / 32 := by
  have field_inverse : fieldChart.symm inverseProbe = (-1 / 2, 1 / 2, 5 / 16 + delta) := by
    norm_num [fieldChart_symm_apply, inverseProbe, fieldHeight, Max.IndependentSlabGeometry.fieldHeight, delta]
  have current_inverse : currentChart.symm inverseProbe = (-1 / 2, 1 / 2, 1 / 4) := by
    norm_num [currentChart_symm_apply, inverseProbe, currentHeight]
  have field_inside : fieldChart.symm inverseProbe ∈ referenceCell := by
    rw [field_inverse]
    norm_num [referenceCell, mem_prod, mem_Ioc, delta]
  have current_inside : currentChart.symm inverseProbe ∈ referenceCell := by
    rw [current_inverse]
    norm_num [referenceCell, mem_prod, mem_Ioc]
  have in_current : inverseProbe ∈ currentDomain :=
    ⟨currentChart.symm inverseProbe, current_inside, currentChart.apply_symm_apply _⟩
  have in_field : inverseProbe ∈ fieldDomain :=
    ⟨fieldChart.symm inverseProbe, field_inside, fieldChart.apply_symm_apply _⟩
  refine ⟨?_, field_inverse, current_inverse, field_inside, current_inside, ?_, ?_⟩
  · change inverseProbe ∈ intersection ∧ inverseProbe.1 ∈ Ioc (-1) stripLower
    exact ⟨⟨in_current, in_field⟩, by norm_num [inverseProbe, stripLower, mem_Ioc]⟩
  · rw [pairing_density]
    norm_num [inverseProbe, fieldHeight, Max.IndependentSlabGeometry.fieldHeight, delta]
  · rw [pairing_using_current_inverse_density]
    norm_num [inverseProbe, currentHeight]

/-- The inverse-only substitution at the emitted cut changes the decoded
second-column action by a strictly positive rational amount. -/
theorem inverse_only_changes_midpoint :
    let difference := wrongSplitWork ![1] ![0, 1] midpointCut - mixed midpointRow ![1] ![0, 1]
    difference = 81064793291759803 / 56668397794435742564352 ∧ (1 / 2^20 : ℝ) < difference := by
  have exact_difference : wrongSplitWork ![1] ![0, 1] midpointCut - mixed midpointRow ![1] ![0, 1] =
      81064793291759803 / 56668397794435742564352 := by
    rw [midpoint_row_action, inverse_split_difference]
    norm_num [delta, midpointCut]
  exact ⟨exact_difference, by rw [exact_difference]; norm_num⟩

/-- The same-coefficient inverse substitution violates the certified budget
against the actual full physical work. -/
theorem wrong_inverse_budget_rejected :
    (1 / 2^26 : ℝ)^2 * energy currentMetric ![1] * energy volumeMetric ![0, 1] <
      (wrongSplitWork ![1] ![0, 1] midpointCut - fullWork ![1] ![0, 1])^2 := by
  have correctBound := midpoint_residual_abs_le ![1] ![0, 1]
  norm_num at correctBound
  have correctLower := (abs_le.mp correctBound).1
  have inverseExceeds := inverse_only_changes_midpoint.2
  have residualExceeds : (1 / 2^21 : ℝ) < wrongSplitWork ![1] ![0, 1] midpointCut - fullWork ![1] ![0, 1] := by
    linarith only [correctLower, inverseExceeds]
  have lowerNonneg : (0 : ℝ) ≤ 1 / 2^21 := by norm_num
  have residualNonneg := lowerNonneg.trans residualExceeds.le
  refine lt_trans ?_ ((sq_lt_sq₀ lowerNonneg residualNonneg).mpr residualExceeds)
  norm_num [current_metric_eq, volume_metric_eq]

end

end Max.HeightDependentMidpointRegressions

/-- info: 'Max.HeightDependentMidpointRegressions.inverse_evaluation_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentMidpointRegressions.inverse_evaluation_probe

/-- info: 'Max.HeightDependentMidpointRegressions.inverse_only_changes_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentMidpointRegressions.inverse_only_changes_midpoint

/-- info: 'Max.HeightDependentMidpointRegressions.wrong_inverse_budget_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentMidpointRegressions.wrong_inverse_budget_rejected
