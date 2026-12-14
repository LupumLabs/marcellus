import Navier.FreeSurfaceResponseCurl.NonlinearWetStage.Grounded
import Navier.FreeSurfaceResponseCurl.NonlinearWetStage.Controls

set_option warningAsError true

/-- info: 'NavierNonlinearWetSource.admit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierNonlinearWetSource.admit_eq

/-- info: 'NavierNonlinearWetSource.q48_upper_of_ceil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierNonlinearWetSource.q48_upper_of_ceil

/-- info: 'NavierNonlinearWetSource.admit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierNonlinearWetSource.admit_sound

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.passiveSolve_nonexpansive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.passiveSolve_nonexpansive

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.quadratic_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.quadratic_hasFDerivAt

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.certify_local_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.certify_local_step

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.wet_residual_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.wet_residual_sq

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.nonlinear_iff_raw_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.nonlinear_iff_raw_zero

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.convection_stage_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.convection_stage_words

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.budget_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.budget_contains

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.relativeDistance_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.relativeDistance_sound

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.stageScale_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.stageScale_max

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.native_certifies_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.native_certifies_root

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.later_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.later_error

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.observer_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.observer_error

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.height_observer_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.height_observer_error

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.physical_stages_at_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.physical_stages_at_root

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.original_source_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.original_source_contact

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.physical_certifies_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.physical_certifies_root

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.defect_eq_boundary_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.defect_eq_boundary_balance

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.sample_of_stored_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.sample_of_stored_words

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.NormalTailCheck.tailGain_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.NormalTailCheck.tailGain_sound

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.projected_root_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.projected_root_decision

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.checked_b4_root_and_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.checked_b4_root_and_power

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.zero_residual_outside_first_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.zero_residual_outside_first_ball

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.vanishing_sample_tail_with_nonzero_linear_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.vanishing_sample_tail_with_nonzero_linear_tail

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.one_replay_nonzero_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.one_replay_nonzero_residual

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.later_endpoint_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.later_endpoint_error

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.normal_tail_parseval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.normal_tail_parseval

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.complete_normal_of_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.FrozenCell.complete_normal_of_columns

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.root_power_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.root_power_bounds
