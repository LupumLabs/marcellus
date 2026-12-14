import Navier.FreeSurfaceResponseCurl.WetVolume.Assembly
import Navier.FreeSurfaceResponseCurl.WetVolume.Certificate
import Navier.FreeSurfaceResponseCurl.WetVolume.Corrugation
import Navier.FreeSurfaceResponseCurl.WetVolume.Radau
import Navier.FreeSurfaceResponseCurl.WetVolume.Readout

set_option warningAsError true

/-- info: 'NavierWetVolumeSource.column_primitive_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierWetVolumeSource.column_primitive_words

/-- info: 'NavierWetVolumeSource.column_primitive_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierWetVolumeSource.column_primitive_success

/-- info: 'NavierWetVolumeSource.column_primitive_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierWetVolumeSource.column_primitive_full

/-- info: 'NavierWetVolumeSource.strain_weight_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierWetVolumeSource.strain_weight_words

/-- info: 'Navier.FreeSurfaceResponseCurl.WetVolume.phaseProduct_columnMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.WetVolume.phaseProduct_columnMean

/-- info: 'Navier.FreeSurfaceResponseCurl.WetVolume.strainDensity_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.WetVolume.strainDensity_words

/-- info: 'Navier.FreeSurfaceResponseCurl.WetVolume.exactMatrix_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.WetVolume.exactMatrix_pair

/-- info: 'Navier.FreeSurfaceResponseCurl.WetVolume.exactMatrix_symmetric_psd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.WetVolume.exactMatrix_symmetric_psd

/-- info: 'Navier.FreeSurfaceResponseCurl.WetVolume.radau_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.WetVolume.radau_energy

/-- info: 'Navier.FreeSurfaceResponseCurl.WetVolume.exactStages_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.WetVolume.exactStages_exists_unique

/-- info: 'Navier.FreeSurfaceResponseCurl.WetVolume.endpoint_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.WetVolume.endpoint_error

/-- info: 'Navier.FreeSurfaceResponseCurl.WetVolume.transverse_cross_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.WetVolume.transverse_cross_mass

/-- info: 'Navier.FreeSurfaceResponseCurl.WetVolume.transverse_kinetic_opposite_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.WetVolume.transverse_kinetic_opposite_signs

/-- info: 'Navier.FreeSurfaceResponseCurl.WetVolume.midDepthCurl_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.WetVolume.midDepthCurl_error

/-- info: 'Navier.FreeSurfaceResponseCurl.WetVolume.Ldl.dualSquare_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.WetVolume.Ldl.dualSquare_contains

/-- info: 'Navier.FreeSurfaceResponseCurl.WetVolume.wet_minus_slab_height_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.WetVolume.wet_minus_slab_height_decision

/-- info: 'Navier.FreeSurfaceResponseCurl.WetVolume.Ldl.ofSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.WetVolume.Ldl.ofSchur

/-- info: 'Navier.FreeSurfaceResponseCurl.WetVolume.Ldl.inverse_mass_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.WetVolume.Ldl.inverse_mass_apply

/-- info: 'Navier.FreeSurfaceResponseCurl.WetVolume.Ldl.dualQuadratic_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.WetVolume.Ldl.dualQuadratic_contains

/-- info: 'Navier.FreeSurfaceResponseCurl.WetVolume.physical_wet_minus_slab_height_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.WetVolume.physical_wet_minus_slab_height_decision

/-- info: 'Navier.FreeSurfaceResponseCurl.WetVolume.different_mass_entry_forces_different_metrics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.WetVolume.different_mass_entry_forces_different_metrics
