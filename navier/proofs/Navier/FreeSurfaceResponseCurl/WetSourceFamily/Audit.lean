import Navier.FreeSurfaceResponseCurl.WetSourceFamily.Controls
import Navier.FreeSurfaceResponseCurl.WetSourceFamily.Observations

open Navier.FreeSurfaceResponseCurl.MovingWetStage
open Navier.FreeSurfaceResponseCurl.WetSourceFamily

set_option warningAsError true

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.System.jacobian_shiftSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms System.jacobian_shiftSource

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.System.rawRow_shiftFrozenSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms System.rawRow_shiftFrozenSource

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.System.frozen_sourceJacobian_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms System.frozen_sourceJacobian_apply

/-- info: 'Navier.FreeSurfaceResponseCurl.WetSourceFamily.Replay.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Replay.root

/-- info: 'Navier.FreeSurfaceResponseCurl.WetSourceFamily.Replay.source_shift_from_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Replay.source_shift_from_center

/-- info: 'Navier.FreeSurfaceResponseCurl.WetSourceFamily.source_from_prior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_from_prior

/-- info: 'Navier.FreeSurfaceResponseCurl.WetSourceFamily.PairReplay.frozen_nominal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PairReplay.frozen_nominal

/-- info: 'Navier.FreeSurfaceResponseCurl.WetSourceFamily.PairReplay.endpoints_from_prior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PairReplay.endpoints_from_prior

/-- info: 'Navier.FreeSurfaceResponseCurl.WetSourceFamily.PairReplay.Endpoints.height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PairReplay.Endpoints.height

/-- info: 'Navier.FreeSurfaceResponseCurl.WetSourceFamily.PairReplay.Endpoints.speed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PairReplay.Endpoints.speed

/-- info: 'Navier.FreeSurfaceResponseCurl.WetSourceFamily.PairReplay.Endpoints.curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PairReplay.Endpoints.curl

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.shear_wet_nonzero_mixed_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shear_wet_nonzero_mixed_source

/-- info: 'Navier.FreeSurfaceResponseCurl.MovingWetStage.stale_incoming_chart_wrong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stale_incoming_chart_wrong
