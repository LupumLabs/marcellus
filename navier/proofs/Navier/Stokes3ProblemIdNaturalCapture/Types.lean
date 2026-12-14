import Navier.Stokes3ProblemIdFieldCapture.Types

namespace NavierStokes3ProblemIdNaturalCapture

abbrev core.num.error.IntErrorKind := NavierStokes3ProblemIdFieldCapture.core.num.error.IntErrorKind
abbrev core.num.error.TryFromIntError := NavierStokes3ProblemIdFieldCapture.core.num.error.TryFromIntError
abbrev core.num.error.IntErrorKind.PosOverflow : core.num.error.IntErrorKind :=
  NavierStokes3ProblemIdFieldCapture.core.num.error.IntErrorKind.PosOverflow

abbrev cartesian.stokes3.certificate.arithmetic.Capacity :=
  NavierStokes3ProblemIdFieldCapture.cartesian.stokes3.certificate.arithmetic.Capacity

abbrev cartesian.stokes3.certificate.identity.Encoder :=
  NavierStokes3ProblemIdFieldCapture.cartesian.stokes3.certificate.identity.Encoder

/-- The zero-field closure of the emitted `map_err`. -/
abbrev cartesian.stokes3.certificate.identity.Encoder.natural.closure (_ : Aeneas.Std.Usize) := Unit

end NavierStokes3ProblemIdNaturalCapture
