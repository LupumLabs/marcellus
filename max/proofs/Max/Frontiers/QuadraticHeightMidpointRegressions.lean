import Max.Frontiers.QuadraticHeightMidpoint

/-! Midpoint sampling of the quadratic field changes signed work even on an
exactly ordered fiber and violates the physical work budget at the fixed cut. -/

namespace Max.QuadraticHeightMidpointRegressions

open Max.NearTangentSlabGeometry (gap delta height_gap fieldHeight overlapLower overlapUpper)
open Max.IndependentSlabGeometry (currentHeight)
open Max.NearTangentSlabMidpoint (midpointCut)
open Max.NearTangentSlabBounds (currentMetric)
open Max.IndependentSlabMetrics (current_metric_eq)
open Max.QuadraticHeightMidpointGeometry (fullWork sampledSplitWork rightFiber sampledRightFiber
  sampled_right_fiber_defect)
open Max.QuadraticHeightMidpointMetrics (volumeMetric volume_metric_eq)
open Max.QuadraticHeightMidpoint Max.MixedPairing Matrix Set

set_option autoImplicit false

noncomputable section

/-- At `x = 1/2`, the true overlap uses the right branch, and sampling at the
physical height midpoint produces strictly more signed work than integration. -/
theorem sampled_right_overlap_fiber_differs :
    (1 / 2 : ℝ) ∈ Ioc midpointCut 1 ∧ 0 < gap (1 / 2) ∧
    overlapLower (1 / 2) = fieldHeight (1 / 2) ∧
    overlapUpper (1 / 2) = 1 + currentHeight (1 / 2) ∧
    0 < sampledRightFiber ![1] ![0, 1] (1 / 2) - rightFiber ![1] ![0, 1] (1 / 2) := by
  have gapPositive : 0 < gap (1 / 2) := by norm_num [gap, delta]
  have ordered : currentHeight (1 / 2) ≤ fieldHeight (1 / 2) := by
    apply sub_nonneg.mp
    rw [height_gap]
    exact gapPositive.le
  refine ⟨by norm_num [midpointCut, mem_Ioc], gapPositive, ?_, ?_, ?_⟩
  · simp only [overlapLower, max_eq_right ordered]
  · simp only [overlapUpper, min_eq_left ordered]
  · rw [sampled_right_fiber_defect]
    norm_num [gap, delta]

/-- Sampling preserves the cut and the chart evaluation and changes the
unit height-mode work by a positive rational amount. -/
theorem sampling_changes_midpoint :
    let difference := sampledSplitWork ![1] ![0, 1] midpointCut - mixed midpointRow ![1] ![0, 1]
    difference = 1188422437704081914520810474193 / 30423614405477505635920876929024 ∧
      (1 / 32 : ℝ) < difference := by
  have exact_difference : sampledSplitWork ![1] ![0, 1] midpointCut - mixed midpointRow ![1] ![0, 1] =
      1188422437704081914520810474193 / 30423614405477505635920876929024 := by
    rw [midpoint_row_action, sampled_split_difference]
    norm_num [samplingMoment, delta, midpointCut]
  refine ⟨exact_difference, ?_⟩
  rw [exact_difference]
  norm_num

/-- The sampled action exceeds the certified work budget on the same pair
of unit coordinate modes and against the actual full reference. -/
theorem sampled_budget_rejected :
    (1 / 2^26 : ℝ)^2 * energy currentMetric ![1] * energy volumeMetric ![0, 1] <
      (sampledSplitWork ![1] ![0, 1] midpointCut - fullWork ![1] ![0, 1])^2 := by
  have correctBound := midpoint_residual_abs_le ![1] ![0, 1]
  norm_num at correctBound
  have correctLower := (abs_le.mp correctBound).1
  have sampledExceeds := sampling_changes_midpoint.2
  have residualExceeds : (1 / 64 : ℝ) <
      sampledSplitWork ![1] ![0, 1] midpointCut - fullWork ![1] ![0, 1] := by
    linarith only [correctLower, sampledExceeds]
  have lowerNonneg : (0 : ℝ) ≤ 1 / 64 := by norm_num
  have residualNonneg := lowerNonneg.trans residualExceeds.le
  refine lt_trans ?_ ((sq_lt_sq₀ lowerNonneg residualNonneg).mpr residualExceeds)
  norm_num [current_metric_eq, volume_metric_eq]

end

end Max.QuadraticHeightMidpointRegressions

/-- info: 'Max.QuadraticHeightMidpointRegressions.sampled_right_overlap_fiber_differs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightMidpointRegressions.sampled_right_overlap_fiber_differs

/-- info: 'Max.QuadraticHeightMidpointRegressions.sampling_changes_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightMidpointRegressions.sampling_changes_midpoint

/-- info: 'Max.QuadraticHeightMidpointRegressions.sampled_budget_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightMidpointRegressions.sampled_budget_rejected
