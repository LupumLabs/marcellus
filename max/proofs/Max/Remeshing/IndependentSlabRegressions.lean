import Max.Remeshing.IndependentSlabMetrics
import Max.Remeshing.IndependentSlabNative

/-! Counterexamples to replacing an owner, a Piola map or a physical metric. -/

namespace Max.IndependentSlabRegressions

open Aeneas Aeneas.Std Result Matrix MeasureTheory
open Max.MixedPairing Max.IndependentSlabGeometry Max.IndependentSlabMetrics Max.IndependentSlabNative
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

private theorem emitted_left_probe :
    ∃ (a b : I32), MaxIndependentSlabSource.emit_row true false = ok (336#i32, a, b) ∧
      (b.val : ℝ) / 336 = -3 / 28 := by
  obtain ⟨a, b, run, _, bWord⟩ := emit_row_exact true false
  norm_num [selected] at bWord
  refine ⟨a, b, run, ?_⟩
  rw [bWord]
  norm_num

/-- Both omission choices have the same volume. Their emitted errors differ
on the unit second-field-coordinate probe against the ambient full reference. -/
theorem swapped_equal_volume_owner_rejected :
    (volume : Measure Point).real intersectionLeft = (volume : Measure Point).real intersectionRight ∧
    ∃ (leftA leftB rightA rightB : I32),
      MaxIndependentSlabSource.emit_row true false = ok (336#i32, leftA, leftB) ∧
      MaxIndependentSlabSource.emit_row false true = ok (336#i32, rightA, rightB) ∧
      let target := ∫ p in intersection, ⟪current ![1] p, field ![0, 1] p⟫_ℝ
      (leftB.val : ℝ) / 336 - target = 9 / 14 ∧
      (rightB.val : ℝ) / 336 - target = 3 / 28 ∧
      (leftB.val : ℝ) / 336 - target ≠ (rightB.val : ℝ) / 336 - target := by
  obtain ⟨leftA, leftB, leftRun, leftValue⟩ := emitted_left_probe
  obtain ⟨rightA, rightB, rightRun, _, rightWord⟩ := emit_row_exact false true
  norm_num [selected] at rightWord
  have target : (∫ p in intersection, ⟪current ![1] p, field ![0, 1] p⟫_ℝ) = -3 / 4 := by
    rw [← reference_action, reference_coordinates]
    norm_num
  refine ⟨intersection_left_volume.trans intersection_right_volume.symm,
    leftA, leftB, rightA, rightB, leftRun, rightRun, ?_⟩
  dsimp only
  rw [leftValue, rightWord, target]
  norm_num

/-- Reusing the current Piola map predicts zero on the retained probe.
The actual emitted left row agrees with the independent-chart physical integral. -/
theorem common_piola_rejected :
    let physical := ∫ p in intersectionLeft, ⟪current ![1] p, field ![0, 1] p⟫_ℝ
    let substituted := ∫ p in intersectionLeft, ⟪current ![1] p, fieldUsingCurrentChart ![0, 1] p⟫_ℝ
    physical = -3 / 28 ∧ substituted = 0 ∧
    ∃ (a b : I32), MaxIndependentSlabSource.emit_row true false = ok (336#i32, a, b) ∧
      (b.val : ℝ) / 336 = physical ∧ (b.val : ℝ) / 336 ≠ substituted := by
  have physical : (∫ p in intersectionLeft, ⟪current ![1] p, field ![0, 1] p⟫_ℝ) = -3 / 28 := by
    rw [← left_action, left_coordinates]
    norm_num
  have substituted :
      (∫ p in intersectionLeft, ⟪current ![1] p, fieldUsingCurrentChart ![0, 1] p⟫_ℝ) = 0 := by
    simp [wrong_chart_pairing]
  obtain ⟨a, b, run, value⟩ := emitted_left_probe
  dsimp only
  rw [physical, substituted]
  exact ⟨rfl, rfl, a, b, run, value, by rw [value]; norm_num⟩

/-- The graph extremizer violates its sharp graph budget when the
denominator is replaced by volume energy. -/
theorem graph_as_volume_rejected :
    UniformBound residual currentMetric fieldMetric (1047537 / 12401312) ∧
    ¬ UniformBound residual currentMetric volumeMetric (1047537 / 12401312) := by
  refine ⟨graph_mask_bound, ?_⟩
  intro claimed
  have probe := claimed ![1] ![9968, 635]
  norm_num [residual_coordinates, current_metric_eq, volume_metric_eq] at probe

private def diagonalVolume : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1394 / 105]

/-- Deleting the cross term also invalidates the lower-Gram premise. -/
theorem diagonal_lower_gram_rejected : ¬ EnergyLe diagonalVolume volumeMetric := by
  intro claimed
  have probe := claimed ![1, 1]
  rw [volume_metric_eq] at probe
  norm_num [diagonalVolume, mixed, dotProduct, mulVec, Fin.sum_univ_two] at probe

end

end Max.IndependentSlabRegressions

/-- info: 'Max.IndependentSlabRegressions.swapped_equal_volume_owner_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabRegressions.swapped_equal_volume_owner_rejected

/-- info: 'Max.IndependentSlabRegressions.common_piola_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabRegressions.common_piola_rejected

/-- info: 'Max.IndependentSlabRegressions.graph_as_volume_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabRegressions.graph_as_volume_rejected

/-- info: 'Max.IndependentSlabRegressions.diagonal_lower_gram_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabRegressions.diagonal_lower_gram_rejected
