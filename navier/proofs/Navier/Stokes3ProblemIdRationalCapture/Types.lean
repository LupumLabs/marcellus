import Navier.Stokes3ProblemIdNaturalCapture.Types
import Navier.Stokes3NarrowDotFixedPilot.Types

namespace NavierStokes3ProblemIdRationalCapture

abbrev core.num.error.IntErrorKind := NavierStokes3ProblemIdNaturalCapture.core.num.error.IntErrorKind
abbrev core.num.error.TryFromIntError := NavierStokes3ProblemIdNaturalCapture.core.num.error.TryFromIntError
abbrev core.num.error.IntErrorKind.PosOverflow : core.num.error.IntErrorKind :=
  NavierStokes3ProblemIdNaturalCapture.core.num.error.IntErrorKind.PosOverflow

abbrev cartesian.stokes3.certificate.arithmetic.Capacity :=
  NavierStokes3ProblemIdNaturalCapture.cartesian.stokes3.certificate.arithmetic.Capacity

abbrev cartesian.stokes3.certificate.identity.Encoder :=
  NavierStokes3ProblemIdNaturalCapture.cartesian.stokes3.certificate.identity.Encoder

abbrev cartesian.stokes3.certificate.identity.Encoder.natural.closure :=
  NavierStokes3ProblemIdNaturalCapture.cartesian.stokes3.certificate.identity.Encoder.natural.closure

abbrev reference.Register := NavierStokes3NarrowDotFixedPilot.reference.Register
abbrev reference.NonZeroRegister := NavierStokes3NarrowDotFixedPilot.reference.NonZeroRegister

abbrev cartesian.stokes3.certificate.arithmetic.CertificateRational :=
  NavierStokes3NarrowDotFixedPilot.cartesian.stokes3.certificate.arithmetic.CertificateRational

end NavierStokes3ProblemIdRationalCapture
