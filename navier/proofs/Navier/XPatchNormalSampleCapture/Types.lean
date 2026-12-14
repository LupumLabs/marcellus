import Navier.RadauEndpointTermsCapture.Types
import Navier.PeriodicPatchTractionSource.Types
import Navier.Grid3Source.Types
import Navier.XPatchReductionSource.Types

open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace NavierXPatchNormalSampleCapture

abbrev F64 := NavierSource.F64

abbrev binary64.Nonnegative := NavierSource.binary64.Nonnegative

abbrev binary64.InvalidWord := NavierSource.binary64.InvalidWord
namespace binary64.InvalidWord
export NavierSource.binary64.InvalidWord (Nonfinite Negative)
end binary64.InvalidWord

abbrev binary64.Finite := NavierArithmeticSource.binary64.Finite

abbrev cartesian.grid3.layout.Layout3 := NavierGrid3Source.cartesian.grid3.layout.Layout3

abbrev cartesian.grid3.Axis3 := NavierGrid3Source.cartesian.grid3.Axis3
namespace cartesian.grid3.Axis3
export NavierGrid3Source.cartesian.grid3.Axis3 (X Y Z)
end cartesian.grid3.Axis3

abbrev cartesian.grid3.stress.StressDifference3 := NavierGrid3Source.cartesian.grid3.stress.StressDifference3

abbrev cartesian.grid3.Grid3 := NavierRadauEndpointLimitCapture.cartesian.grid3.Grid3

abbrev reference.Register := NavierArithmeticSource.reference.Register

abbrev cartesian.stokes3.stress.patch.arithmetic.Integer := NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer 104#usize

abbrev cartesian.stokes3.stress.patch.arithmetic.Interval := NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.arithmetic.Interval

abbrev cartesian.stokes3.stress.patch.TurnSpan3 := NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.TurnSpan3

abbrev cartesian.stokes3.stress.patch.RationalTurn3 :=
  NavierXPatchReductionSource.cartesian.stokes3.stress.patch.RationalTurn3

abbrev cartesian.stokes3.stress.patch.PatchOrientation3 :=
  NavierXPatchReductionSource.cartesian.stokes3.stress.patch.PatchOrientation3
namespace cartesian.stokes3.stress.patch.PatchOrientation3
export NavierXPatchReductionSource.cartesian.stokes3.stress.patch.PatchOrientation3 (Positive Negative)
end cartesian.stokes3.stress.patch.PatchOrientation3

abbrev cartesian.stokes3.stress.patch.PeriodicPatch3 :=
  NavierXPatchReductionSource.cartesian.stokes3.stress.patch.PeriodicPatch3

abbrev reference.triple.Term := NavierArithmeticSource.reference.triple.Term

abbrev cartesian.stokes3.PeriodicStokes3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.PeriodicStokes3

abbrev cartesian.stokes3.KinematicPressure3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.KinematicPressure3

abbrev cartesian.stokes3.FaceVelocity3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.FaceVelocity3

abbrev cartesian.stokes3.StokesFrame3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.StokesFrame3

abbrev cartesian.stokes3.stress.patch.PatchTraction3Component :=
  NavierXPatchReductionSource.cartesian.stokes3.stress.patch.PatchTraction3Component

/-- [navier::cartesian::stokes3::stress::patch::PatchTraction3Cost]
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 56:0-66:1
    Visibility: public -/
structure cartesian.stokes3.stress.patch.PatchTraction3Cost where
  workspace_bytes : Std.Usize
  weight_rows : Std.U64
  mode_terms : Std.U64
  phase_evaluations : Std.U64
  sample_rows : Std.U64
  pressure_rows : Std.U64
  reduction_rows : Std.U64
  integer_divisions : Std.U64
  operations : Std.U64

abbrev cartesian.stokes3.stress.patch.weights.PatchWeight3 := NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.weights.PatchWeight3

/-- [navier::cartesian::stokes3::stress::patch::PatchTraction3]
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 141:0-148:1
    Visibility: public -/
structure cartesian.stokes3.stress.patch.PatchTraction3 where
  frame : cartesian.stokes3.StokesFrame3
  patch : cartesian.stokes3.stress.patch.PeriodicPatch3
  samples : alloc.vec.Vec (Array Std.U64 3#usize)
  tables : Array (alloc.vec.Vec (Array
    cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize)) 3#usize
  components : Array cartesian.stokes3.stress.patch.PatchTraction3Component
    3#usize
  cost : cartesian.stokes3.stress.patch.PatchTraction3Cost

abbrev reference.triple.SignedSum := NavierArithmeticSource.reference.triple.SignedSum

abbrev reference.triple.Error := NavierArithmeticSource.reference.triple.Error
namespace reference.triple.Error
export NavierArithmeticSource.reference.triple.Error (TermCount Nonfinite Capacity)
end reference.triple.Error

abbrev reference.triple.Decoded := NavierArithmeticSource.reference.triple.Decoded

abbrev reference.triple.Admitted := NavierArithmeticSource.reference.triple.Admitted

abbrev reference.triple.Row := NavierArithmeticSource.reference.triple.Row

end NavierXPatchNormalSampleCapture
