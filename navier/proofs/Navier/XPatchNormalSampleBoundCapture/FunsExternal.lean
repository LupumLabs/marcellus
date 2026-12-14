import Navier.XPatchNormalSampleBoundCapture.Types
import Navier.XPatchReductionSource.FunsExternal
import Navier.Source.FunsExternal
import OptionModel

namespace NavierXPatchNormalSampleBoundCapture

abbrev core.option.Option.ok_or := @NavierXPatchReductionSource.core.option.Option.ok_or
abbrev cartesian.stokes3.Stokes3Budget.charge := NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.charge
abbrev core.result.Result.map_err := @NavierPeriodicPatchTractionSource.core.result.Result.map_err
abbrev core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq := NavierPeriodicPatchTractionSource.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq
abbrev core.f64.F64.to_bits := NavierSource.core.f64.F64.to_bits

end NavierXPatchNormalSampleBoundCapture
