import Mhd.Bridges.HallReversal.Cell
import Mhd.Bridges.HallReversal.Compact
import Mhd.Bridges.HallReversal.Field
import Mhd.Bridges.HallReversal.Graded
import Mhd.Hall.Reversal.Adversarial

/-! Signed cells, passive companion dynamics and certified lift errors. -/

/-- info: 'Mhd.HallReversal.exists_companionFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.exists_companionFlow

/-- info: 'Mhd.HallReversal.CompanionFlow.loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.CompanionFlow.loss

/-- info: 'Mhd.HallReversal.CompanionFlow.loss_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.CompanionFlow.loss_pos

/-- info: 'Mhd.HallReversal.CompanionFlow.sub_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.CompanionFlow.sub_norm_le

/-- info: 'Mhd.HallReversal.CompanionFlow.visible_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.CompanionFlow.visible_loss

/-- info: 'Mhd.HallReversal.abruptState_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.abruptState_recovery

/-- info: 'Mhd.HallReversal.criticalState_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.criticalState_loss

/-- info: 'Mhd.HallReversal.matched_mean_distinct_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.matched_mean_distinct_visible

/-- info: 'Mhd.HallReversal.square_shelf_calibration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.square_shelf_calibration

/-- info: 'Mhd.HallReversal.shelfState_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.shelfState_partition

/-- info: 'Mhd.HallReversal.ContractiveFlow.lift_bound_of_inverse_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.ContractiveFlow.lift_bound_of_inverse_defect

/-- info: 'Mhd.HallReversal.ContractiveFlow.residual_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.ContractiveFlow.residual_le

/-- info: 'Mhd.HallReversal.ContractiveFlow.field_error_le_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.ContractiveFlow.field_error_le_on

/-- info: 'Mhd.HallReversal.ContractiveFlow.endpoint_factor_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.ContractiveFlow.endpoint_factor_sharp

/-- info: 'Mhd.HallReversal.GramEnclosure.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.GramEnclosure.bound

/-- info: 'Mhd.HallReversal.imaginary_alignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.imaginary_alignment

/-- info: 'Mhd.HallReversal.projection_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.projection_error

/-- info: 'Mhd.HallReversal.loss_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.loss_error

/-- info: 'Mhd.HallReversal.Check.certify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Check.certify_spec

/-- info: 'Mhd.HallReversal.Check.lift_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Check.lift_bound

/-- info: 'Mhd.HallReversal.Check.field_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Check.field_error

/-- info: 'Mhd.HallReversal.Check.observations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Check.observations

/-- info: 'Mhd.HallReversal.CellLift.primitive_periodicH1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.CellLift.primitive_periodicH1

/-- info: 'Mhd.HallReversal.CellLift.primitive_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.CellLift.primitive_bound

/-- info: 'Mhd.HallReversal.CellLift.companion_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.CellLift.companion_generator

/-- info: 'Mhd.HallReversal.CellLift.companion_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.CellLift.companion_columns

/-- info: 'Mhd.HallReversal.CellLift.wrong_phase_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.CellLift.wrong_phase_rejected

/-- info: 'Mhd.HallReversal.CellLift.wrong_sign_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.CellLift.wrong_sign_rejected

/-- info: 'Mhd.HallReversal.ContractiveFlow.field_error_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.ContractiveFlow.field_error_integral_le

/-- info: 'Mhd.HallReversal.ContractiveFlow.coordinate_field_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.ContractiveFlow.coordinate_field_error_le

/-- info: 'Mhd.HallReversal.ContractiveFlow.abrupt_field_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.ContractiveFlow.abrupt_field_error

/-- info: 'Mhd.HallReversal.ContractiveFlow.critical_field_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.ContractiveFlow.critical_field_error

/-- info: 'Mhd.HallReversal.criticalState_charge_undercount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.criticalState_charge_undercount

/-- info: 'Mhd.HallReversal.criticalState_norm_quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.criticalState_norm_quarter

/-- info: 'Mhd.HallReversal.terminal_loss_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.terminal_loss_bounds

/-- info: 'Mhd.HallReversal.visible_terminal_ambiguity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.visible_terminal_ambiguity

/-- info: 'Mhd.HallReversal.Check.column_radius_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Check.column_radius_spec

/-- info: 'Mhd.HallReversal.Check.quarter_turn_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Check.quarter_turn_spec

/-- info: 'Mhd.HallReversal.Check.compact_abrupt_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Check.compact_abrupt_64

/-- info: 'Mhd.HallReversal.Check.compact_critical_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Check.compact_critical_64

/-- info: 'Mhd.HallReversal.Check.compact_abrupt_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Check.compact_abrupt_32

/-- info: 'Mhd.HallReversal.Check.compact_critical_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Check.compact_critical_32

/-- info: 'Mhd.HallReversal.Check.quarter_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Check.quarter_field

/-- info: 'Mhd.HallReversal.Check.quarter_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Check.quarter_loss

/-- info: 'Mhd.HallReversal.Check.cell_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Check.cell_loss

/-- info: 'Mhd.HallReversal.Profile.affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Profile.affine

/-- info: 'Mhd.HallReversal.Profile.phase_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Profile.phase_bound

/-- info: 'Mhd.HallReversal.PanelPoly.Holds.integralSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.PanelPoly.Holds.integralSq

/-- info: 'Mhd.HallReversal.CellLift.Chain.stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.CellLift.Chain.stability

/-- info: 'Mhd.HallReversal.CellLift.Chain.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.CellLift.Chain.budget

/-- info: 'Mhd.HallReversal.Graded.panel_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Graded.panel_sound

/-- info: 'Mhd.HallReversal.Graded.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Graded.check_sound

/-- info: 'Mhd.HallReversal.Graded.hidden_between_probes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Graded.hidden_between_probes

/-- info: 'Mhd.HallReversal.Graded.residual_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Graded.residual_rejects

/-- info: 'Mhd.HallReversal.Graded.broken_chain_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Graded.broken_chain_rejects

/-- info: 'Mhd.HallReversal.Check.triangle_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Check.triangle_moments

/-- info: 'Mhd.HallReversal.Check.reconstruction_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Check.reconstruction_ae

/-- info: 'Mhd.HallReversal.Check.graded_quarter_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Check.graded_quarter_spec

/-- info: 'Mhd.HallReversal.Check.graded_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Check.graded_columns

/-- info: 'Mhd.HallReversal.Check.graded_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallReversal.Check.graded_loss
