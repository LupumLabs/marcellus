import Navier.Spatial.Observation

namespace Navier.Spatial.ObservationRegressions

open scoped NNReal

noncomputable section

private def domain : Domain := ⟨3, by norm_num⟩
private def grid : Grid domain := ⟨4, by decide⟩

theorem zero_kernel : (Transport.Exposure.mk 0 0).kernel grid.cells = Pi.single 0 1 := by
  rw [Transport.Exposure.kernel, Transport.Exposure.flow_zero]
  rfl

theorem clockwise_seam (probe : Position domain → ℝ) (continuous : Continuous probe) :
    grid.average (fun point => probe (point + (grid.center 1 : Position domain))) 3 =
      grid.average probe 0 := by
  exact grid.average_translate probe continuous 3 1

theorem counterclockwise_seam (probe : Position domain → ℝ) (continuous : Continuous probe) :
    grid.average (fun point => probe (point + (grid.center 3 : Position domain))) 0 =
      grid.average probe 3 := by
  simpa only [zero_add] using grid.average_translate probe continuous 0 3

theorem zero_flow (constant : ℝ≥0) (amounts : Fin grid.cells → ℝ) :
    grid.ObservationBound constant ((Transport.Exposure.mk 0 0).flow grid.cells amounts) amounts 0 := by
  rw [Transport.Exposure.flow_zero]
  exact Grid.ObservationBound.refl grid constant amounts

theorem signed_amount_bound (constant : ℝ≥0) :
    grid.ObservationBound constant ![2, -4, 6, 0] ![2, -3, 6, 0] 1 := by
  apply Grid.ObservationBound.of_amount
  change (∑ i : Fin 4, |![2, -4, 6, 0] i - ![2, -3, 6, 0] i|) ≤ (1 : ℝ)
  norm_num [Fin.sum_univ_succ]

theorem unequal_mass_detected (constant : ℝ≥0) :
    ¬grid.ObservationBound constant ![1, 0, 0, 0] 0 (1 / 2) := by
  intro within
  have mass := within.mass
  change |(∑ i : Fin 4, (![1, 0, 0, 0] i : ℝ)) - ∑ _ : Fin 4, (0 : ℝ)| ≤
    ((1 / 2 : ℝ≥0) : ℝ) at mass
  norm_num [Fin.sum_univ_succ] at mass

theorem two_step_contraction (first second : Transport.Exposure) (constant radius : ℝ≥0)
    (left right : Fin grid.cells → ℝ) (within : grid.ObservationBound constant left right radius) :
    grid.ObservationBound constant ((first.add second).flow grid.cells left)
      (second.flow grid.cells (first.flow grid.cells right)) radius := by
  have bound := (within.transport first).transport second
  rwa [Transport.Exposure.flow_add, mul_apply_eq_comp]

end
end Navier.Spatial.ObservationRegressions

/-- info: 'Navier.Spatial.ObservationRegressions.zero_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ObservationRegressions.zero_kernel

/-- info: 'Navier.Spatial.ObservationRegressions.clockwise_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ObservationRegressions.clockwise_seam

/-- info: 'Navier.Spatial.ObservationRegressions.counterclockwise_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ObservationRegressions.counterclockwise_seam

/-- info: 'Navier.Spatial.ObservationRegressions.zero_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ObservationRegressions.zero_flow

/-- info: 'Navier.Spatial.ObservationRegressions.signed_amount_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ObservationRegressions.signed_amount_bound

/-- info: 'Navier.Spatial.ObservationRegressions.unequal_mass_detected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ObservationRegressions.unequal_mass_detected

/-- info: 'Navier.Spatial.ObservationRegressions.two_step_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.ObservationRegressions.two_step_contraction
