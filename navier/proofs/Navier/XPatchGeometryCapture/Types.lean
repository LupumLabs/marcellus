import Navier.XPatchReductionSource.Types

/-! These aliases give the emitted constructors the reducer and caller's
canonical argument, result and error types. -/

namespace NavierXPatchGeometryCapture

abbrev cartesian.grid3.Axis3 := NavierGrid3Source.cartesian.grid3.Axis3

abbrev cartesian.stokes3.stress.patch.PatchTraction3Error :=
  NavierXPatchReductionSource.cartesian.stokes3.stress.patch.PatchTraction3Error

namespace cartesian.stokes3.stress.patch.PatchTraction3Error
export NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.PatchTraction3Error (Geometry)
end cartesian.stokes3.stress.patch.PatchTraction3Error

abbrev cartesian.stokes3.stress.patch.PatchOrientation3 :=
  NavierXPatchReductionSource.cartesian.stokes3.stress.patch.PatchOrientation3

abbrev cartesian.stokes3.stress.patch.RationalTurn3 :=
  NavierXPatchReductionSource.cartesian.stokes3.stress.patch.RationalTurn3

abbrev cartesian.stokes3.stress.patch.TurnSpan3 :=
  NavierXPatchReductionSource.cartesian.stokes3.stress.patch.TurnSpan3

abbrev cartesian.stokes3.stress.patch.PeriodicPatch3 :=
  NavierXPatchReductionSource.cartesian.stokes3.stress.patch.PeriodicPatch3

end NavierXPatchGeometryCapture
