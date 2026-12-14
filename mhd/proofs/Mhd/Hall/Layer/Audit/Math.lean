import Mhd.Hall.Layer.AffineCoercivity
import Mhd.Hall.Layer.Candidate
import Mhd.Hall.Layer.CellAlias
import Mhd.Hall.Layer.CellObstruction
import Mhd.Hall.Layer.CellPotential
import Mhd.Hall.Layer.Chain
import Mhd.Hall.Layer.CircuitBudget
import Mhd.Hall.Layer.CutoffRate
import Mhd.Hall.Layer.HatCollision
import Mhd.Hall.Layer.Locked
import Mhd.Hall.Layer.MidpointSharpness
import Mhd.Hall.Layer.Obstruction
import Mhd.Hall.Layer.Reciprocal
import Mhd.Hall.Layer.ResistanceExample

/-! Layered midpoint bounds, chain and cell comparisons, evolution and sharpness. -/

/-- info: 'Mhd.HallLayer.guidePreconditioner_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.guidePreconditioner_field

/-- info: 'Mhd.HallLayer.jump_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.jump_transfer

/-- info: 'Mhd.HallLayer.enclosed_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.enclosed_root

/-- info: 'Mhd.HallLayer.Obstruction.trial_margin_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Obstruction.trial_margin_fails

/-- info: 'Mhd.HallLayer.Obstruction.three_cycle_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Obstruction.three_cycle_jump

/-- info: 'Mhd.HallLayer.Obstruction.jump_factor_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Obstruction.jump_factor_sharp

/-- info: 'Mhd.HallLayer.candidate_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.candidate_bound

/-- info: 'Mhd.HallLayer.Chain.center_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Chain.center_coverage

/-- info: 'Mhd.HallLayer.Chain.odd_seams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Chain.odd_seams

/-- info: 'Mhd.HallLayer.Chain.odd_seam_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Chain.odd_seam_flux

/-- info: 'Mhd.HallLayer.Resistance.exists_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Resistance.exists_solution

/-- info: 'Mhd.HallLayer.Resistance.inverse_bilinear_le_with_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Resistance.inverse_bilinear_le_with_total

/-- info: 'Mhd.HallLayer.Resistance.equal_total_energy_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Resistance.equal_total_energy_gap

/-- info: 'Mhd.HallLayer.Locked.low_fourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Locked.low_fourier

/-- info: 'Mhd.HallLayer.Locked.hidden_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Locked.hidden_mode

/-- info: 'Mhd.HallLayer.Locked.no_restart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Locked.no_restart

/-- info: 'Mhd.HallLayer.Reciprocal.primitive_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Reciprocal.primitive_eq_sum

/-- info: 'Mhd.HallLayer.Reciprocal.average_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Reciprocal.average_bounds

/-- info: 'Mhd.HallLayer.Reciprocal.integral_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Reciprocal.integral_step

/-- info: 'Mhd.HallLayer.DualFlux.corrected_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.DualFlux.corrected_bounds

/-- info: 'Mhd.HallLayer.DualFlux.total_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.DualFlux.total_eq

/-- info: 'Mhd.HallLayer.DualFlux.gauge_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.DualFlux.gauge_unique

/-- info: 'Mhd.HallLayer.DualFlux.inverse_bilinear_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.DualFlux.inverse_bilinear_eq

/-- info: 'Mhd.HallLayer.DualFlux.inverse_quadratic_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.DualFlux.inverse_quadratic_bounds

/-- info: 'Mhd.HallLayer.MomentCollision.inverse_energy_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.MomentCollision.inverse_energy_gap

/-- info: 'Mhd.HallLayer.MomentCollision.minimax_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.MomentCollision.minimax_error

/-- info: 'Mhd.HallLayer.HatCollision.profile_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.HatCollision.profile_bounds

/-- info: 'Mhd.HallLayer.HatCollision.moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.HatCollision.moments

/-- info: 'Mhd.HallLayer.HatCollision.shifted_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.HatCollision.shifted_moments

/-- info: 'Mhd.HallLayer.HatCollision.pairing_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.HatCollision.pairing_gap

/-- info: 'Mhd.HallLayer.DualFlux.pairing_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.DualFlux.pairing_lower

/-- info: 'Mhd.HallLayer.SpectralCut.generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.SpectralCut.generator

/-- info: 'Mhd.HallLayer.SpectralCut.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.SpectralCut.transfer

/-- info: 'Mhd.HallLayer.SpectralCut.norm_of_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.SpectralCut.norm_of_quadratic

/-- info: 'Mhd.HallLayer.SpectralCut.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.SpectralCut.cutoff

/-- info: 'Mhd.HallLayer.SpectralCut.Comparison.intertwine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.SpectralCut.Comparison.intertwine

/-- info: 'Mhd.HallLayer.Propagation.flow_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Propagation.flow_bound

/-- info: 'Mhd.HallLayer.Propagation.steps_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Propagation.steps_bound

/-- info: 'Mhd.HallLayer.Propagation.exists_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Propagation.exists_flow

/-- info: 'Mhd.HallLayer.Propagation.exists_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Propagation.exists_steps

/-- info: 'Mhd.HallLayer.SpectralCut.Comparison.flow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.SpectralCut.Comparison.flow_le

/-- info: 'Mhd.HallLayer.SpectralCut.Comparison.midpoint_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.SpectralCut.Comparison.midpoint_le

/-- info: 'Mhd.HallLayer.SpectralCut.quarter_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.SpectralCut.quarter_power

/-- info: 'Mhd.HallLayer.SpectralCut.half_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.SpectralCut.half_power

/-- info: 'Mhd.HallLayer.CutoffSharpness.larger_power_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CutoffSharpness.larger_power_fails

/-- info: 'Mhd.HallLayer.CutoffSharpness.unit_norm_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CutoffSharpness.unit_norm_fails

/-- info: 'Mhd.HallLayer.CutoffSharpness.missing_kernel_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CutoffSharpness.missing_kernel_fails

/-- info: 'Mhd.HallLayer.MidpointSharpness.larger_power_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.MidpointSharpness.larger_power_fails

/-- info: 'Mhd.HallLayer.MidpointSharpness.unit_norm_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.MidpointSharpness.unit_norm_fails

/-- info: 'Mhd.HallLayer.MidpointSharpness.missing_kernel_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.MidpointSharpness.missing_kernel_fails

/-- info: 'Mhd.HallLayer.MidpointSharpness.stiff_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.MidpointSharpness.stiff_step

/-- info: 'Mhd.HallLayer.Cell.average_pythagoras' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Cell.average_pythagoras

/-- info: 'Mhd.HallLayer.Cell.PeriodicH1.samples_projection_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Cell.PeriodicH1.samples_projection_le

/-- info: 'Mhd.HallLayer.Cell.PeriodicH1.shift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Cell.PeriodicH1.shift_le

/-- info: 'Mhd.HallLayer.Cell.centered_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Cell.centered_eq

/-- info: 'Mhd.HallLayer.Cell.centered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Cell.centered

/-- info: 'Mhd.HallLayer.Cell.physical_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Cell.physical_le

/-- info: 'Mhd.HallLayer.DualFlux.CellPotential.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.DualFlux.CellPotential.profile

/-- info: 'Mhd.HallLayer.DualFlux.CellPotential.energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.DualFlux.CellPotential.energy_eq

/-- info: 'Mhd.HallLayer.CellLift.Compression.minimizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.Compression.minimizes

/-- info: 'Mhd.HallLayer.CellLift.Compression.mass_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.Compression.mass_identity

/-- info: 'Mhd.HallLayer.CellLift.Compression.mass_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.Compression.mass_error

/-- info: 'Mhd.HallLayer.CellLift.Compression.projection_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.Compression.projection_first

/-- info: 'Mhd.HallLayer.CellLift.Compression.projection_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.Compression.projection_second

/-- info: 'Mhd.HallLayer.CellLift.Compression.low_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.Compression.low_residual

/-- info: 'Mhd.HallLayer.CellLift.Compression.initial_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.Compression.initial_energy

/-- info: 'Mhd.HallLayer.CellLift.WeakFlow.hasEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.WeakFlow.hasEnergy

/-- info: 'Mhd.HallLayer.CellLift.WeakSteps.hasEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.WeakSteps.hasEnergy

/-- info: 'Mhd.HallLayer.CellLift.Compression.flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.Compression.flow

/-- info: 'Mhd.HallLayer.CellLift.Compression.midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.Compression.midpoint

/-- info: 'Mhd.HallLayer.CellObstruction.compression_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellObstruction.compression_iff

/-- info: 'Mhd.HallLayer.CellObstruction.zero_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellObstruction.zero_gap

/-- info: 'Mhd.HallLayer.CellObstruction.invisible_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellObstruction.invisible_flow

/-- info: 'Mhd.HallLayer.CellObstruction.invisible_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellObstruction.invisible_steps

/-- info: 'Mhd.HallLayer.CellAlias.mean_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellAlias.mean_gap

/-- info: 'Mhd.HallLayer.CellAlias.half_cell_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellAlias.half_cell_error

/-- info: 'Mhd.HallLayer.CellAlias.centered_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellAlias.centered_error

/-- info: 'Mhd.HallLayer.CellAlias.larger_power_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellAlias.larger_power_fails

/-- info: 'Mhd.HallLayer.CellObstruction.singular_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellObstruction.singular_inverse

/-- info: 'Mhd.HallLayer.Propagation.steps_sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Propagation.steps_sum_bound

/-- info: 'Mhd.HallLayer.Propagation.exists_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Propagation.exists_schedule

/-- info: 'Mhd.HallLayer.SpectralCut.Comparison.midpoint_schedule_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.SpectralCut.Comparison.midpoint_schedule_le

/-- info: 'Mhd.HallLayer.CellLift.WeakSchedule.hasEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.WeakSchedule.hasEnergy

/-- info: 'Mhd.HallLayer.CellLift.Compression.midpoint_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.CellLift.Compression.midpoint_schedule

/-- info: 'Mhd.HallLayer.Cell.physical_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallLayer.Cell.physical_budget
