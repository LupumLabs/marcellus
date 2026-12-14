import Navier.XPatchWeightPointCapture.Types
import Navier.XPatchReductionSource.FunsExternal
import Navier.PeriodicPatchTractionSource.RatioRelative
import Navier.PeriodicPatchTractionSource.RatioMode
import Navier.PeriodicPatchTractionSource.WeightTrig

namespace NavierXPatchWeightPointCapture

open Aeneas Aeneas.Std Result

abbrev core.num.I128.div_euclid := NavierPeriodicPatchTractionSource.core.num.I128.div_euclid
abbrev cartesian.stokes3.stress.patch.geometry.Ratio.relative :=
  NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.geometry.Ratio.relative
abbrev cartesian.stokes3.stress.patch.geometry.Ratio.mode :=
  NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.geometry.Ratio.mode
abbrev cartesian.stokes3.stress.patch.weights.ceil :=
  NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.weights.ceil
abbrev cartesian.stokes3.stress.patch.weights.trig :=
  NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.weights.trig
abbrev cartesian.stokes3.Stokes3Budget.charge := NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.charge

/-- Pinned Rust default. The comparison observes right before left. -/
def core.cmp.Ord.max.default {T : Type} (ord : Aeneas.Std.core.cmp.Ord T) (left right : T) : Result T := do
  let lower ← ord.partialOrdInst.lt right left
  ok (if lower then left else right)

/-- Pinned Rust default. The comparison observes right before left. -/
def core.cmp.Ord.min.trait_default {T : Type} (ord : Aeneas.Std.core.cmp.Ord T) (left right : T) : Result T := do
  let lower ← ord.partialOrdInst.lt right left
  ok (if lower then right else left)

end NavierXPatchWeightPointCapture
