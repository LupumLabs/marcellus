import Navier.FreeSurfaceResponseCurl.Transport.Source
import Navier.FreeSurfaceResponseCurl.Transport.Controls
import Navier.FreeSurfaceResponseCurl.Transport.BalanceMomentum
import Navier.FreeSurfaceResponseCurl.Transport.SourceEndpoint

set_option warningAsError true

/-- info: 'Navier.FreeSurfaceResponseCurl.Transport.physicalVelocity_divergence_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.Transport.physicalVelocity_divergence_zero

/-- info: 'Navier.FreeSurfaceResponseCurl.Transport.physical_column_transport_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.Transport.physical_column_transport_balance

/-- info: 'Navier.FreeSurfaceResponseCurl.Transport.Source.successful_column_stretching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.Transport.Source.successful_column_stretching

/-- info: 'Navier.FreeSurfaceResponseCurl.Transport.Source.successful_outward_flux_per_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.Transport.Source.successful_outward_flux_per_depth

/-- info: 'Navier.FreeSurfaceResponseCurl.Transport.Source.successful_endpoint_tendency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.Transport.Source.successful_endpoint_tendency

/-- info: 'Navier.FreeSurfaceResponseCurl.Transport.Controls.family_measurements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.Transport.Controls.family_measurements

/-- info: 'Navier.FreeSurfaceResponseCurl.Transport.Controls.equal_stretching_opposite_tendency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.Transport.Controls.equal_stretching_opposite_tendency

/-- info: 'Navier.FreeSurfaceResponseCurl.Transport.Controls.equal_flux_opposite_tendency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.Transport.Controls.equal_flux_opposite_tendency

/-- info: 'Navier.FreeSurfaceResponseCurl.Transport.physical_curl_convectiveAcceleration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.Transport.physical_curl_convectiveAcceleration

/-- info: 'Navier.FreeSurfaceResponseCurl.Transport.physical_column_momentum_transport_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.Transport.physical_column_momentum_transport_balance

/-- info: 'Navier.FreeSurfaceResponseCurl.Transport.physical_column_enstrophy_snapshot_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.Transport.physical_column_enstrophy_snapshot_quotient

/-- info: 'Navier.FreeSurfaceResponseCurl.Transport.Source.endpointColumnCoefficient_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.Transport.Source.endpointColumnCoefficient_eq

/-- info: 'Navier.FreeSurfaceResponseCurl.Transport.Source.topVerticalCoefficient_stored_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.Transport.Source.topVerticalCoefficient_stored_stage

/-- info: 'Navier.FreeSurfaceResponseCurl.Transport.Source.successful_endpoint_momentum_tendency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.Transport.Source.successful_endpoint_momentum_tendency

/-- info: 'Navier.FreeSurfaceResponseCurl.Transport.Source.successful_native_endpoint_momentum_tendency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.Transport.Source.successful_native_endpoint_momentum_tendency
