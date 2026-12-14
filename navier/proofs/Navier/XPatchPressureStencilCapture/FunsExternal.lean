import Navier.XPatchPressureStencilCapture.Types
import Navier.Stokes3DyadicProductCapture.FunsExternal
import Navier.Stokes3DyadicShiftCapture.FunsExternal
import Navier.Stokes3NormalHeatDecayCapture.FunsExternal
import Navier.Source.FunsExternal

namespace NavierXPatchPressureStencilCapture

abbrev I128.Insts.CoreConvertFromU64.from := NavierStokes3NormalHeatDecayCapture.I128.Insts.CoreConvertFromU64.from
abbrev I64.Insts.CoreConvertFromU32.from := NavierStokes3DyadicProductCapture.I64.Insts.CoreConvertFromU32.from
abbrev I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from := NavierStokes3DyadicProductCapture.I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from
abbrev core.f64.F64.to_bits := NavierSource.core.f64.F64.to_bits
abbrev core.num.I128.unsigned_abs := NavierStokes3DyadicProductCapture.core.num.I128.unsigned_abs
abbrev core.option.Option.ok_or := @NavierStokes3DyadicShiftCapture.core.option.Option.ok_or
abbrev core.result.Result.map_err := @NavierStokes3DyadicProductCapture.core.result.Result.map_err

end NavierXPatchPressureStencilCapture
