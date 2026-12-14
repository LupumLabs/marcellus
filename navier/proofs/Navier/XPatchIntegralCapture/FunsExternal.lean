import Navier.XPatchIntegralCapture.Types
import Navier.XPatchRatioEndCapture.Funs
import Navier.XPatchWeightPointCapture.FunsExternal
import Navier.PeriodicPatchTractionSource.WeightQuotient

open Aeneas Aeneas.Std Result

namespace NavierXPatchIntegralCapture

def I128.Insts.CoreConvertFromU32.from (value : Std.U32) : Result Std.I128 :=
  IScalar.tryMk .I128 (Int.ofNat value.val)

abbrev core.num.I128.div_euclid :=
  NavierPeriodicPatchTractionSource.core.num.I128.div_euclid

abbrev cartesian.stokes3.stress.patch.geometry.Ratio.end :=
  NavierXPatchRatioEndCapture.cartesian.stokes3.stress.patch.geometry.Ratio.end

abbrev cartesian.stokes3.stress.patch.geometry.Ratio.relative :=
  NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.geometry.Ratio.relative

abbrev cartesian.stokes3.stress.patch.geometry.Ratio.mode :=
  NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.geometry.Ratio.mode

abbrev cartesian.stokes3.stress.patch.weights.ceil :=
  NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.weights.ceil

abbrev cartesian.stokes3.stress.patch.weights.quotient :=
  NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.weights.quotient

abbrev cartesian.stokes3.stress.patch.weights.trig :=
  NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.weights.trig

abbrev cartesian.stokes3.Stokes3Budget.charge :=
  NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.charge

abbrev core.cmp.Ord.max.default {T : Type} :=
  NavierXPatchWeightPointCapture.core.cmp.Ord.max.default (T := T)

abbrev core.cmp.Ord.min.trait_default {T : Type} :=
  NavierXPatchWeightPointCapture.core.cmp.Ord.min.trait_default (T := T)

end NavierXPatchIntegralCapture
