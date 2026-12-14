import Navier.EndpointCallerSource.Types
import Navier.Source.PublicFuns
import Navier.ArithmeticSource.Funs

/-! The reference assessment is a concrete graph link. Native evolution remains parameterized. -/

namespace NavierEndpointCallerSource

abbrev core.f64.F64.to_bits := NavierSource.core.f64.F64.to_bits
abbrev reference.transport.periodic.Periodic.assess_endpoint :=
  NavierArithmeticSource.reference.transport.periodic.Periodic.assess_endpoint

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

abbrev hybrid.interval.duration_between := NavierSource.hybrid.interval.duration_between
abbrev hybrid.delay.DelayBuilder.build := NavierSource.hybrid.delay.DelayBuilder.build

end NavierEndpointCallerSource
