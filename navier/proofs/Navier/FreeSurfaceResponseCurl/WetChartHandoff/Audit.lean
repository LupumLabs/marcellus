import Navier.FreeSurfaceResponseCurl.WetChartHandoff.Kinematic
import Navier.FreeSurfaceResponseCurl.WetChartHandoff.NativeSweep
import Navier.FreeSurfaceResponseCurl.WetChartHandoff.PrimitiveTail
import Navier.FreeSurfaceResponseCurl.WetChartHandoff.Slab
import Navier.FreeSurfaceResponseCurl.WetChartHandoff.SuccessorAdmission
import Navier.FreeSurfaceResponseCurl.WetChartHandoff.SuccessorObservations

open Navier.FreeSurfaceResponseCurl

set_option warningAsError true

/-- info: 'NavierWetChartSource.radau_excess_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierWetChartSource.radau_excess_sound

/-- info: 'Navier.FreeSurfaceResponseCurl.WetChartHandoff.swept_finite_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WetChartHandoff.swept_finite_polynomial

/-- info: 'Navier.FreeSurfaceResponseCurl.WetChartHandoff.Controls.linear_shear_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WetChartHandoff.Controls.linear_shear_control

/-- info: 'Navier.FreeSurfaceResponseCurl.WetChartHandoff.Controls.quadratic_shear_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WetChartHandoff.Controls.quadratic_shear_excess

/-- info: 'Navier.FreeSurfaceResponseCurl.WetChartHandoff.Controls.compatible_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WetChartHandoff.Controls.compatible_excess

/-- info: 'Navier.FreeSurfaceResponseCurl.WetChartHandoff.Controls.kinematic_compatibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WetChartHandoff.Controls.kinematic_compatibility

/-- info: 'Navier.FreeSurfaceResponseCurl.WetChartHandoff.Controls.divergence_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WetChartHandoff.Controls.divergence_free

/-- info: 'Navier.FreeSurfaceResponseCurl.WetChartHandoff.stripSpectrum_eq_dividedDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WetChartHandoff.stripSpectrum_eq_dividedDifference

/-- info: 'Navier.FreeSurfaceResponseCurl.WetChartHandoff.phaseMean_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WetChartHandoff.phaseMean_eq

/-- info: 'Navier.FreeSurfaceResponseCurl.WetChartHandoff.affineMoment_waveBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WetChartHandoff.affineMoment_waveBound

/-- info: 'Navier.FreeSurfaceResponseCurl.WetChartHandoff.native_sweep_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WetChartHandoff.native_sweep_bounds

/-- info: 'Navier.FreeSurfaceResponseCurl.WetChartHandoff.stored_endpoint_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WetChartHandoff.stored_endpoint_sweep

/-- info: 'Navier.FreeSurfaceResponseCurl.WetChartHandoff.slab_kinetic_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WetChartHandoff.slab_kinetic_rate

/-- info: 'Navier.FreeSurfaceResponseCurl.WetChartHandoff.primitiveMoment_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WetChartHandoff.primitiveMoment_tail

/-- info: 'Navier.FreeSurfaceResponseCurl.WetChartHandoff.SuccessorBranch.pressure_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WetChartHandoff.SuccessorBranch.pressure_contact

/-- info: 'Navier.FreeSurfaceResponseCurl.WetChartHandoff.SuccessorBranch.physical_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WetChartHandoff.SuccessorBranch.physical_balance

/-- info: 'Navier.FreeSurfaceResponseCurl.WetChartHandoff.SuccessorBranch.certified_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WetChartHandoff.SuccessorBranch.certified_endpoint

/-- info: 'Navier.FreeSurfaceResponseCurl.WetChartHandoff.SuccessorBranch.paired_height_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WetChartHandoff.SuccessorBranch.paired_height_radius

/-- info: 'Navier.FreeSurfaceResponseCurl.WetChartHandoff.SuccessorBranch.paired_velocity_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WetChartHandoff.SuccessorBranch.paired_velocity_radius
