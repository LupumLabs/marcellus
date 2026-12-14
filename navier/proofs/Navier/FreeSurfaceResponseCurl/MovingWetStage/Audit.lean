import Navier.FreeSurfaceResponseCurl.MovingWetStage.Controls
import Navier.FreeSurfaceResponseCurl.MovingWetStage.Observations

open Navier.FreeSurfaceResponseCurl

set_option warningAsError true

/-- info: 'NavierMovingWetSource.admit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierMovingWetSource.admit_eq

/-- info: 'NavierMovingWetSource.admit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierMovingWetSource.admit_sound

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.System.radau_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.System.radau_endpoint

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.System.stageCoordinates_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.System.stageCoordinates_energy

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.System.residual_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.System.residual_norm_sq

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.System.residual_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.System.residual_hasFDerivAt

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.System.jacobian_sub_frozen_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.System.jacobian_sub_frozen_action

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.columnMean_affine_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.columnMean_affine_hasDerivAt

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.graphFluxPair_affine_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.graphFluxPair_affine_hasDerivAt

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.Physical.Assembly.raw_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.Physical.Assembly.raw_rows

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.Physical.Assembly.mass_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.Physical.Assembly.mass_shape

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.Physical.Assembly.strain_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.Physical.Assembly.strain_shape

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.Physical.Assembly.convection_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.Physical.Assembly.convection_shape

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.Physical.Assembly.trace_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.Physical.Assembly.trace_shape

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.Physical.FollowingContact.incoming_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.Physical.FollowingContact.incoming_graph

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.variation_of_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.variation_of_hessian

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.System.certified_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.System.certified_root

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.stored_endpoint_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.stored_endpoint_error

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.endpoint_height_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.endpoint_height_transfer

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.endpoint_velocity_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.endpoint_velocity_transfer

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.paired_height_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.paired_height_enclosure

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.incoming_speed_rms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.incoming_speed_rms

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.paired_velocity_rms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.paired_velocity_rms

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.dropping_mass_shape_wrong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.dropping_mass_shape_wrong

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.center_only_does_not_imply_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.center_only_does_not_imply_unique

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.candidate_defect_does_not_imply_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MovingWetStage.candidate_defect_does_not_imply_exists
