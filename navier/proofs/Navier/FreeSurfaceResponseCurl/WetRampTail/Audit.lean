import Navier.FreeSurfaceResponseCurl.WetRampTail.FrozenNewton
import Navier.FreeSurfaceResponseCurl.WetRampTail.Observations

open Navier.FreeSurfaceResponseCurl.WetRampTail

set_option warningAsError true

/-- info: 'Navier.FreeSurfaceResponseCurl.WetRampTail.MetricTransfer.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricTransfer.endpoint

/-- info: 'Navier.FreeSurfaceResponseCurl.WetRampTail.separate_component_max_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms separate_component_max_fails

/-- info: 'Navier.FreeSurfaceResponseCurl.WetRampTail.le_dyadic_upper160' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms le_dyadic_upper160

/-- info: 'Navier.FreeSurfaceResponseCurl.WetRampTail.frozen_jacobian_sub_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frozen_jacobian_sub_apply

/-- info: 'Navier.FreeSurfaceResponseCurl.WetRampTail.frozenNewtonReplay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frozenNewtonReplay

/-- info: 'Navier.FreeSurfaceResponseCurl.WetRampTail.Schedule.radau_seconds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Schedule.radau_seconds

/-- info: 'Navier.FreeSurfaceResponseCurl.WetRampTail.Schedule.stored_radau_seconds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Schedule.stored_radau_seconds

/-- info: 'Navier.FreeSurfaceResponseCurl.WetRampTail.CellReplay.solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CellReplay.solve

/-- info: 'Navier.FreeSurfaceResponseCurl.WetRampTail.TailReplay.roots_from_prior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TailReplay.roots_from_prior

/-- info: 'Navier.FreeSurfaceResponseCurl.WetRampTail.CellReplay.Solution.reset_ne_of_height_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CellReplay.Solution.reset_ne_of_height_gap

/-- info: 'Navier.FreeSurfaceResponseCurl.WetRampTail.paired_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paired_height

/-- info: 'Navier.FreeSurfaceResponseCurl.WetRampTail.paired_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paired_curl
