import Navier.Grid3ConstructorCapture.Types
import Navier.PeriodicPatchTractionSource.FunsExternal

open Aeneas Aeneas.Std Result

namespace NavierGrid3ConstructorCapture

abbrev core.option.Option.ok_or := @NavierPeriodicPatchTractionSource.core.option.Option.ok_or
abbrev core.result.Result.map_err := @NavierPeriodicPatchTractionSource.core.result.Result.map_err

/-- The individual native leaves of the emitted geometry body. The body
selects all operands, applies each length gate, and propagates rounded failures. -/
structure GeometryOperations where
  isFinite : F64 → Result Bool
  nonpositiveLength : F64 → Result Bool
  countWord : Usize → Result F64
  scaledNew : F64 → Result scaled.Scaled
  scaledDiv : scaled.Scaled → scaled.Scaled → Result scaled.Scaled
  scaledMul : scaled.Scaled → scaled.Scaled → Result scaled.Scaled
  scaledRound : scaled.Scaled → Result (core.result.Result F64 NumericalError)

end NavierGrid3ConstructorCapture
