import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Controls
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Receipt
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.ProjectionNative

set_option warningAsError true

open Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Path.coefficients_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Path.coefficients_stage

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Path.stored_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Path.stored_graph

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Path.stored_impulse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Path.stored_impulse

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Path.heightTime_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Path.heightTime_at

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Path.slopeTime_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Path.slopeTime_at

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.loadTime_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loadTime_at

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Path.weight_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Path.weight_numerator

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Path.exactImpulse_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Path.exactImpulse_denotes

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Path.sourceImpulse_physicalSeconds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Path.sourceImpulse_physicalSeconds

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Path.wet_of_clearanceChecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Path.wet_of_clearanceChecked

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Path.wet_physicalSeconds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Path.wet_physicalSeconds

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Path.lowerWord_le_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Path.lowerWord_le_depth

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.NativeSamples.impulse_eq_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeSamples.impulse_eq_exact

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.NativeSamples.solved_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeSamples.solved_exact

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.JoinedCell.original_stage_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JoinedCell.original_stage_rows

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.JoinedCell.increment_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JoinedCell.increment_homogeneous

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.JoinedCell.carried_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JoinedCell.carried_dense

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Path.active_stages_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Path.active_stages_unique

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.JoinedCell.loadDifference_seconds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JoinedCell.loadDifference_seconds

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.ImpulseEndpoint.install_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ImpulseEndpoint.install_height

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.ImpulseEndpoint.velocityReport_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ImpulseEndpoint.velocityReport_correct

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.SecondKicks.weak_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SecondKicks.weak_difference

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.SecondKicks.source_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SecondKicks.source_energy

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.SecondKicks.source_energy_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SecondKicks.source_energy_pos

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.CheckedForcedSuffix.feedback_fitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CheckedForcedSuffix.feedback_fitted

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.CheckedForcedSuffix.report_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CheckedForcedSuffix.report_correct

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.CheckedForcedSuffix.energy_at_successor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CheckedForcedSuffix.energy_at_successor_le

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.same_wind_suffix_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms same_wind_suffix_exists

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Run.suffixDifference_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Run.suffixDifference_eq

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.successful_commit_feedback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms successful_commit_feedback

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Controls.flat_history_impulse_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.flat_history_impulse_zero

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Controls.same_wind_same_initial_height_different_impulse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.same_wind_same_initial_height_different_impulse
