-- Derived by extract.mjs; complete unmodified emission is retained in raw/.
import Navier.Stokes3FrameInitCapture.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048

namespace NavierStokes3ViscosityProducerCapture

/-- [navier::cartesian::stokes3::certificate::dyadic::Direction]
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 32:0-35:1 -/
@[discriminant isize]
inductive cartesian.stokes3.certificate.dyadic.Direction where
| Down : cartesian.stokes3.certificate.dyadic.Direction
| Up : cartesian.stokes3.certificate.dyadic.Direction

/-- [navier::cartesian::stokes3::certificate::dyadic::{navier::cartesian::stokes3::certificate::dyadic::Dyadic}::round::closure]
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 126:55-126:87 -/
@[reducible]
def cartesian.stokes3.certificate.dyadic.Dyadic.round.closure := Unit


end NavierStokes3ViscosityProducerCapture
