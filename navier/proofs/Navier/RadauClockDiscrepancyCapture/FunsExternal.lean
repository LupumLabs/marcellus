import Navier.RadauClockDiscrepancyCapture.Types
import Navier.PeriodicPatchTractionSource.FunsExternal
import Navier.ArithmeticSource.Funs
import Navier.Source.FunsExternal

namespace NavierRadauClockDiscrepancyCapture

open Aeneas Aeneas.Std Result

abbrev core.f64.F64.to_bits := NavierSource.core.f64.F64.to_bits
abbrev core.result.Result.map_err := @NavierPeriodicPatchTractionSource.core.result.Result.map_err
abbrev reference.Register.is_zero := @NavierArithmeticSource.reference.Register.is_zero
abbrev reference.triple.evaluate := NavierArithmeticSource.reference.triple.evaluate

/-- Opaque native floating predicates, divisor conversion and diagnostic read. -/
structure DiscrepancyOperations where
  isFinite : F64 → Result Bool
  divisorWord : U64 → Result U64
  negativeLimit : F64 → Result Bool
  read : Bool → reference.Register 99#usize → U64 →
    Result (core.result.Result F64 cartesian.clock.ClockError)

end NavierRadauClockDiscrepancyCapture
