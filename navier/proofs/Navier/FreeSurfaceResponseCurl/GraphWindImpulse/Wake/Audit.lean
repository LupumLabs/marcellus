import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.Report
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Controls

set_option warningAsError true

open Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.forced_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forced_sub

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.CheckedCell.original_stage_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CheckedCell.original_stage_rows

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.energy_account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energy_account

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.CheckedWake.cons_of_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CheckedWake.cons_of_commit

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.CheckedWake.energy_account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CheckedWake.energy_account

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.CheckedWake.energy_at_successor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CheckedWake.energy_at_successor_le

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.surfaceEnergy_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms surfaceEnergy_physical

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.nativeEnergy_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeEnergy_denotes

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.viscous_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms viscous_rows

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.endpointReport_signed_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpointReport_signed_difference

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.source_native_seed_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_native_seed_energy

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.successful_source_wake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms successful_source_wake

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.successful_commit_wake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms successful_commit_wake

/-- info: 'Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Controls.radau_dense_energy_nonmonotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Controls.radau_dense_energy_nonmonotone
