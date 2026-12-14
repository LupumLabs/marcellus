-- Selected unchanged bodies from pinned Aeneas output.
import Navier.XPatchPressureLaplacianCapture.Funs
import Navier.XPatchNormalSampleCapture.Types
import Navier.XPatchReductionSource.FunsExternal
import Navier.Stokes3DyadicShiftCapture.Funs

open Aeneas Aeneas.Std Result ControlFlow

set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

noncomputable section

namespace NavierXPatchPressureScanCapture

abbrev F64 := NavierSource.F64
abbrev binary64.Finite := NavierXPatchPressureLaplacianCapture.binary64.Finite
abbrev cartesian.grid3.layout.Layout3 := NavierGrid3Source.cartesian.grid3.layout.Layout3
abbrev cartesian.grid3.Axis3 := NavierGrid3Source.cartesian.grid3.Axis3
namespace cartesian.grid3.Axis3
export NavierGrid3Source.cartesian.grid3.Axis3 (X Y Z)
end cartesian.grid3.Axis3
abbrev cartesian.grid3.Grid3 := NavierRadauEndpointLimitCapture.cartesian.grid3.Grid3
abbrev cartesian.stokes3.certificate.dyadic.Dyadic := NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.dyadic.Dyadic
abbrev cartesian.stokes3.certificate.dyadic.Enclosure := NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.dyadic.Enclosure
abbrev cartesian.stokes3.certificate.CertificateRefusal := NavierStokes3DyadicShiftCapture.cartesian.stokes3.certificate.CertificateRefusal
namespace cartesian.stokes3.certificate.CertificateRefusal
export NavierStokes3DyadicShiftCapture.cartesian.stokes3.certificate.CertificateRefusal (NonPositiveLength)
end cartesian.stokes3.certificate.CertificateRefusal
abbrev cartesian.stokes3.certificate.patch_pressure.Field := NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.patch_pressure.Field
namespace cartesian.stokes3.certificate.patch_pressure.Field
export NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.patch_pressure.Field (Endpoint Reference Dual)
end cartesian.stokes3.certificate.patch_pressure.Field
abbrev cartesian.stokes3.certificate.patch_pressure.Error := NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.patch_pressure.Error
namespace cartesian.stokes3.certificate.patch_pressure.Error
export NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.patch_pressure.Error (Axis FieldLength TableLength Weight Layout Work)
end cartesian.stokes3.certificate.patch_pressure.Error
abbrev cartesian.stokes3.certificate.patch_pressure.Fields := NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.patch_pressure.Fields
abbrev cartesian.stokes3.Stokes3Error := NavierPeriodicPatchTractionSource.cartesian.stokes3.Stokes3Error
abbrev cartesian.stokes3.Stokes3Budget := NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget
abbrev cartesian.stokes3.StokesFrame3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.StokesFrame3
abbrev cartesian.stokes3.FaceVelocity3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.FaceVelocity3
abbrev cartesian.stokes3.KinematicPressure3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.KinematicPressure3
abbrev cartesian.stokes3.PeriodicStokes3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.PeriodicStokes3
abbrev cartesian.stokes3.radau.PreparedRadauTransport3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.radau.PreparedRadauTransport3
abbrev cartesian.stokes3.stress.patch.weights.PatchWeight3 := NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.weights.PatchWeight3
abbrev cartesian.stokes3.stress.patch.TurnSpan3 := NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.TurnSpan3
abbrev cartesian.stokes3.stress.patch.PatchOrientation3 := NavierXPatchReductionSource.cartesian.stokes3.stress.patch.PatchOrientation3
namespace cartesian.stokes3.stress.patch.PatchOrientation3
export NavierXPatchReductionSource.cartesian.stokes3.stress.patch.PatchOrientation3 (Positive Negative)
end cartesian.stokes3.stress.patch.PatchOrientation3
abbrev cartesian.stokes3.stress.patch.PeriodicPatch3 := NavierXPatchReductionSource.cartesian.stokes3.stress.patch.PeriodicPatch3
abbrev cartesian.stokes3.stress.patch.PatchTraction3 := NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch.PatchTraction3
/-- [navier::cartesian::stokes3::certificate::patch_pressure::PatchInputs]
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 217:0-224:1 -/
structure cartesian.stokes3.certificate.patch_pressure.PatchInputs where
  grid : cartesian.grid3.Grid3
  cells : Std.Usize
  shape : Array Std.Usize 3#usize
  patch : cartesian.stokes3.stress.patch.PeriodicPatch3
  fields : cartesian.stokes3.certificate.patch_pressure.Fields
  tables : Array (Slice (Array
    cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize)) 3#usize

abbrev cartesian.grid3.Axis3.index := NavierGrid3Source.cartesian.grid3.Axis3.index
abbrev cartesian.grid3.layout.Layout3.coordinates := NavierGrid3Source.cartesian.grid3.layout.Layout3.coordinates
abbrev cartesian.grid3.Grid3.cells := NavierRadauEndpointTermsCapture.cartesian.grid3.Grid3.cells
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.ZERO := NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.dyadic.Enclosure.ZERO
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.multiply := NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.dyadic.Enclosure.multiply
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.sum := NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.dyadic.Enclosure.sum
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.subtract := NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.dyadic.Enclosure.subtract
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.shifted := NavierStokes3DyadicShiftCapture.cartesian.stokes3.certificate.dyadic.Enclosure.shifted
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.negate := NavierStokes3DyadicShiftCapture.cartesian.stokes3.certificate.dyadic.Enclosure.negate
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.integer := NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.dyadic.Enclosure.integer
abbrev cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpOrd := NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpOrd
abbrev cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal := NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
abbrev cartesian.stokes3.certificate.patch_pressure.laplacians := NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.patch_pressure.laplacians
abbrev cartesian.stokes3.certificate.patch_pressure.finite_point := NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.patch_pressure.finite_point
abbrev cartesian.stokes3.certificate.patch_pressure.positive_word := NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.patch_pressure.positive_word
abbrev core.cmp.Ord.max.default := @NavierStokes3DyadicProductCapture.core.cmp.Ord.max.default
abbrev core.option.Option.ok_or := @NavierXPatchPressureStencilCapture.core.option.Option.ok_or
def core.num.I128.abs (value : Std.I128) : Result Std.I128 :=
  IScalar.tryMk .I128 (Int.ofNat value.val.natAbs)
def I128.Insts.CoreConvertFromU32.from (value : Std.U32) : Result Std.I128 :=
  IScalar.tryMk .I128 (Int.ofNat value.val)
abbrev cartesian.stokes3.Stokes3Budget.charge := NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.charge

/-- [navier::cartesian::grid3::layout::{navier::cartesian::grid3::layout::Layout3}::shape]:
    Source: 'src/cartesian/grid3/layout.rs', lines 41:4-43:5 -/
def cartesian.grid3.layout.Layout3.impl.shape
  (self : cartesian.grid3.layout.Layout3) :
  Result (Array Std.Usize 3#usize)
  := do
  ok self.shape

/-- [navier::cartesian::grid3::{impl core::cmp::PartialEq<navier::cartesian::grid3::Axis3> for navier::cartesian::grid3::Axis3}::eq]:
    Source: 'src/cartesian/grid3.rs', lines 12:29-12:38
    Visibility: public -/
def cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3.eq
  (self : cartesian.grid3.Axis3) (other : cartesian.grid3.Axis3) :
  Result Bool
  := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [navier::cartesian::grid3::{impl core::cmp::PartialEq<navier::cartesian::grid3::Axis3> for navier::cartesian::grid3::Axis3}]
    Source: 'src/cartesian/grid3.rs', lines 12:29-12:38 -/
@[reducible]
impl_def cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3 : core.cmp.PartialEq
  cartesian.grid3.Axis3 cartesian.grid3.Axis3 := {
  eq := cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3.eq
  ne := core.cmp.PartialEq.ne.trait_default
    cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3
}

/-- [navier::cartesian::grid3::{navier::cartesian::grid3::Grid3}::shape]:
    Source: 'src/cartesian/grid3.rs', lines 131:4-133:5
    Visibility: public -/
def cartesian.grid3.Grid3.shape
  (self : cartesian.grid3.Grid3) : Result (Array Std.Usize 3#usize) := do
  cartesian.grid3.layout.Layout3.impl.shape self.layout

/-- [navier::cartesian::grid3::{navier::cartesian::grid3::Grid3}::lengths]:
    Source: 'src/cartesian/grid3.rs', lines 136:4-138:5
    Visibility: public -/
def cartesian.grid3.Grid3.impl.lengths
  (self : cartesian.grid3.Grid3) : Result (Array F64 3#usize) := do
  ok self.lengths

/-- [navier::cartesian::grid3::{navier::cartesian::grid3::Grid3}::coordinates]:
    Source: 'src/cartesian/grid3.rs', lines 162:4-164:5
    Visibility: public -/
def cartesian.grid3.Grid3.coordinates
  (self : cartesian.grid3.Grid3) (cell : Std.Usize) :
  Result (Option (Array Std.Usize 3#usize))
  := do
  cartesian.grid3.layout.Layout3.coordinates self.layout cell

/-- [navier::cartesian::stokes3::certificate::dyadic::{navier::cartesian::stokes3::certificate::dyadic::Dyadic}::absolute]:
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 181:4-186:5 -/
def cartesian.stokes3.certificate.dyadic.Dyadic.absolute
  (self : cartesian.stokes3.certificate.dyadic.Dyadic) :
  Result cartesian.stokes3.certificate.dyadic.Dyadic
  := do
  let i ← core.num.I128.abs self.mantissa
  ok { self with mantissa := i }

/-- [navier::cartesian::stokes3::certificate::dyadic::{navier::cartesian::stokes3::certificate::dyadic::Enclosure}::point]:
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 401:4-406:5
    Visibility: public -/
def cartesian.stokes3.certificate.dyadic.Enclosure.point
  (value : cartesian.stokes3.certificate.dyadic.Dyadic) :
  Result cartesian.stokes3.certificate.dyadic.Enclosure
  := do
  ok { lo := value, hi := value }

/-- [navier::cartesian::stokes3::certificate::dyadic::{navier::cartesian::stokes3::certificate::dyadic::Enclosure}::hull]:
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 417:4-422:5
    Visibility: public -/
def cartesian.stokes3.certificate.dyadic.Enclosure.hull
  (self : cartesian.stokes3.certificate.dyadic.Enclosure)
  (other : cartesian.stokes3.certificate.dyadic.Enclosure) :
  Result cartesian.stokes3.certificate.dyadic.Enclosure
  := do
  let d ←
    core.cmp.Ord.min.trait_default
      cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpOrd self.lo
      other.lo
  let d1 ←
    core.cmp.Ord.max.default
      cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpOrd self.hi
      other.hi
  ok { lo := d, hi := d1 }

/-- [navier::cartesian::stokes3::certificate::dyadic::{navier::cartesian::stokes3::certificate::dyadic::Enclosure}::magnitude_upper]:
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 505:4-507:5
    Visibility: public -/
def cartesian.stokes3.certificate.dyadic.Enclosure.magnitude_upper
  (self : cartesian.stokes3.certificate.dyadic.Enclosure) :
  Result cartesian.stokes3.certificate.dyadic.Dyadic
  := do
  let d ← cartesian.stokes3.certificate.dyadic.Dyadic.absolute self.lo
  let d1 ← cartesian.stokes3.certificate.dyadic.Dyadic.absolute self.hi
  core.cmp.Ord.max.default
    cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpOrd d d1

/-- [navier::cartesian::stokes3::certificate::patch_pressure::{impl core::convert::From<navier::cartesian::stokes3::Stokes3Error> for navier::cartesian::stokes3::certificate::patch_pressure::Error}::from]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 23:27-23:43
    Visibility: public -/
def
  cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromStokes3Error.from
  (source : cartesian.stokes3.Stokes3Error) :
  Result cartesian.stokes3.certificate.patch_pressure.Error
  := do
  ok (cartesian.stokes3.certificate.patch_pressure.Error.Work source)

/-- Trait implementation: [navier::cartesian::stokes3::certificate::patch_pressure::{impl core::convert::From<navier::cartesian::stokes3::Stokes3Error> for navier::cartesian::stokes3::certificate::patch_pressure::Error}]
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 52:9-52:16 -/
@[reducible]
def
  cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromStokes3Error
  : core.convert.From cartesian.stokes3.certificate.patch_pressure.Error
  cartesian.stokes3.Stokes3Error := {
  «from» :=
    cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromStokes3Error.from
}

/-- [navier::cartesian::stokes3::stress::patch::weights::{navier::cartesian::stokes3::stress::patch::weights::PatchWeight3}::upper_q48]:
    Source: 'src/cartesian/stokes3/stress/patch/weights.rs', lines 20:4-22:5
    Visibility: public -/
def cartesian.stokes3.stress.patch.weights.PatchWeight3.upper_q48
  (self : cartesian.stokes3.stress.patch.weights.PatchWeight3) :
  Result Std.I64
  := do
  ok self.upper

/-- [navier::cartesian::stokes3::stress::patch::weights::{navier::cartesian::stokes3::stress::patch::weights::PatchWeight3}::lower_q48]:
    Source: 'src/cartesian/stokes3/stress/patch/weights.rs', lines 17:4-19:5
    Visibility: public -/
def cartesian.stokes3.stress.patch.weights.PatchWeight3.lower_q48
  (self : cartesian.stokes3.stress.patch.weights.PatchWeight3) :
  Result Std.I64
  := do
  ok self.lower

/-- [navier::cartesian::stokes3::certificate::patch_pressure::table_weight]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 175:0-184:1 -/
def cartesian.stokes3.certificate.patch_pressure.table_weight
  (row : cartesian.stokes3.stress.patch.weights.PatchWeight3)
  (axis : cartesian.grid3.Axis3) (coordinate : Std.Usize) :
  Result (core.result.Result cartesian.stokes3.certificate.dyadic.Enclosure
    cartesian.stokes3.certificate.patch_pressure.Error)
  := do
  let lower ← cartesian.stokes3.stress.patch.weights.PatchWeight3.lower_q48 row
  let upper ← cartesian.stokes3.stress.patch.weights.PatchWeight3.upper_q48 row
  if lower > upper
  then
    ok (core.result.Result.Err
      (cartesian.stokes3.certificate.patch_pressure.Error.Weight axis
      coordinate))
  else
    let i ← lift (core.convert.num.FromI128I64.from lower)
    let r ← cartesian.stokes3.certificate.dyadic.Enclosure.integer i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 ← lift (core.convert.num.FromI128I64.from upper)
      let r1 ← cartesian.stokes3.certificate.dyadic.Enclosure.integer i1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let e ← cartesian.stokes3.certificate.dyadic.Enclosure.hull val val1
        let r2 ←
          cartesian.stokes3.certificate.dyadic.Enclosure.shifted e (-48)#i32
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          ok (core.result.Result.Ok val2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            cartesian.stokes3.certificate.dyadic.Enclosure
            cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          cartesian.stokes3.certificate.dyadic.Enclosure
          cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        cartesian.stokes3.certificate.dyadic.Enclosure
        cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
        residual

/-- [navier::cartesian::stokes3::certificate::patch_pressure::add_square]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 186:0-189:1 -/
def cartesian.stokes3.certificate.patch_pressure.add_square
  (sum : cartesian.stokes3.certificate.dyadic.Enclosure)
  (value : cartesian.stokes3.certificate.dyadic.Enclosure) :
  Result (core.result.Result cartesian.stokes3.certificate.dyadic.Enclosure
    cartesian.stokes3.certificate.CertificateRefusal)
  := do
  let d ← cartesian.stokes3.certificate.dyadic.Enclosure.magnitude_upper value
  let magnitude ← cartesian.stokes3.certificate.dyadic.Enclosure.point d
  let r ←
    cartesian.stokes3.certificate.dyadic.Enclosure.multiply magnitude magnitude
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    cartesian.stokes3.certificate.dyadic.Enclosure.sum sum val
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      cartesian.stokes3.certificate.dyadic.Enclosure (core.convert.FromSame
      cartesian.stokes3.certificate.CertificateRefusal) residual

/-- [navier::cartesian::stokes3::certificate::patch_pressure::check_field]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 226:0-235:1 -/
def cartesian.stokes3.certificate.patch_pressure.check_field
  (field : cartesian.stokes3.certificate.patch_pressure.Field)
  (actual : Std.Usize) (expected : Std.Usize) :
  Result (core.result.Result Unit
    cartesian.stokes3.certificate.patch_pressure.Error)
  := do
  if actual != expected
  then
    ok (core.result.Result.Err
      (cartesian.stokes3.certificate.patch_pressure.Error.FieldLength field
      actual expected))
  else ok (core.result.Result.Ok ())

/-- [navier::cartesian::stokes3::certificate::patch_pressure::check_table]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 237:0-246:1 -/
def cartesian.stokes3.certificate.patch_pressure.check_table
  (axis : cartesian.grid3.Axis3) (actual : Std.Usize) (expected : Std.Usize) :
  Result (core.result.Result Unit
    cartesian.stokes3.certificate.patch_pressure.Error)
  := do
  if actual != expected
  then
    ok (core.result.Result.Err
      (cartesian.stokes3.certificate.patch_pressure.Error.TableLength axis
      actual expected))
  else ok (core.result.Result.Ok ())

/-- [navier::cartesian::stokes3::{navier::cartesian::stokes3::StokesFrame3<'a>}::pressure]:
    Source: 'src/cartesian/stokes3.rs', lines 770:4-772:5
    Visibility: public -/
def cartesian.stokes3.StokesFrame3.impl.pressure
  (self : cartesian.stokes3.StokesFrame3) :
  Result cartesian.stokes3.KinematicPressure3
  := do
  ok self.pressure

/-- [navier::cartesian::stokes3::{navier::cartesian::stokes3::StokesFrame3<'a>}::velocity]:
    Source: 'src/cartesian/stokes3.rs', lines 767:4-769:5
    Visibility: public -/
def cartesian.stokes3.StokesFrame3.impl.velocity
  (self : cartesian.stokes3.StokesFrame3) :
  Result cartesian.stokes3.FaceVelocity3
  := do
  ok self.velocity

/-- [navier::cartesian::stokes3::{navier::cartesian::stokes3::KinematicPressure3<'a>}::as_slice]:
    Source: 'src/cartesian/stokes3.rs', lines 754:4-756:5
    Visibility: public -/
def cartesian.stokes3.KinematicPressure3.as_slice
  (self : cartesian.stokes3.KinematicPressure3) : Result (Slice F64) := do
  ok (alloc.vec.Vec.deref self.values)

/-- [navier::cartesian::stokes3::{navier::cartesian::stokes3::FaceVelocity3<'a>}::operator]:
    Source: 'src/cartesian/stokes3.rs', lines 743:4-745:5
    Visibility: public -/
def cartesian.stokes3.FaceVelocity3.impl.operator
  (self : cartesian.stokes3.FaceVelocity3) :
  Result cartesian.stokes3.PeriodicStokes3
  := do
  ok self.operator

/-- [navier::cartesian::stokes3::{navier::cartesian::stokes3::PeriodicStokes3}::grid]:
    Source: 'src/cartesian/stokes3.rs', lines 508:4-510:5
    Visibility: public -/
def cartesian.stokes3.PeriodicStokes3.impl.grid
  (self : cartesian.stokes3.PeriodicStokes3) :
  Result cartesian.grid3.Grid3
  := do
  ok self.grid

/-- [navier::cartesian::stokes3::stress::patch::{navier::cartesian::stokes3::stress::patch::PatchTraction3<'f, 'a>}::axis_weights]:
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 169:4-171:5
    Visibility: public -/
def cartesian.stokes3.stress.patch.PatchTraction3.axis_weights
  (self : cartesian.stokes3.stress.patch.PatchTraction3)
  (axis : cartesian.grid3.Axis3) :
  Result (Slice (Array cartesian.stokes3.stress.patch.weights.PatchWeight3
    2#usize))
  := do
  let i ← cartesian.grid3.Axis3.index axis
  let v ← Array.index_usize self.tables i
  ok (alloc.vec.Vec.deref v)

/-- [navier::cartesian::stokes3::stress::patch::{navier::cartesian::stokes3::stress::patch::PatchTraction3<'f, 'a>}::patch]:
    Source: 'src/cartesian/stokes3/stress/patch.rs', lines 153:4-155:5
    Visibility: public -/
def cartesian.stokes3.stress.patch.PatchTraction3.impl.patch
  (self : cartesian.stokes3.stress.patch.PatchTraction3) :
  Result cartesian.stokes3.stress.patch.PeriodicPatch3
  := do
  ok self.patch

/-- [navier::cartesian::stokes3::stress::patch::geometry::{navier::cartesian::stokes3::stress::patch::PeriodicPatch3}::axis]:
    Source: 'src/cartesian/stokes3/stress/patch/geometry.rs', lines 79:4-81:5
    Visibility: public -/
def cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.axis
  (self : cartesian.stokes3.stress.patch.PeriodicPatch3) :
  Result cartesian.grid3.Axis3
  := do
  ok self.axis

/-- [navier::cartesian::stokes3::radau::{navier::cartesian::stokes3::radau::PreparedRadauTransport3<'s, 'a>}::candidate]:
    Source: 'src/cartesian/stokes3/radau.rs', lines 554:4-556:5
    Visibility: public -/
def cartesian.stokes3.radau.PreparedRadauTransport3.impl.candidate
  (self : cartesian.stokes3.radau.PreparedRadauTransport3) :
  Result cartesian.stokes3.StokesFrame3
  := do
  ok self.candidate

/-- [navier::cartesian::stokes3::certificate::patch_pressure::admit]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 248:0-287:1 -/
def cartesian.stokes3.certificate.patch_pressure.admit
  (prepared : cartesian.stokes3.radau.PreparedRadauTransport3)
  (observation : cartesian.stokes3.stress.patch.PatchTraction3)
  (reference : Slice Std.U64) (scaled_dual : Slice Std.U64) :
  Result (core.result.Result
    cartesian.stokes3.certificate.patch_pressure.PatchInputs
    cartesian.stokes3.certificate.patch_pressure.Error)
  := do
  let patch ←
    cartesian.stokes3.stress.patch.PatchTraction3.impl.patch observation
  let a ← cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.axis patch
  let b ←
    core.cmp.PartialEq.ne.trait_default
      cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3 a
      cartesian.grid3.Axis3.X
  if b
  then
    ok (core.result.Result.Err
      cartesian.stokes3.certificate.patch_pressure.Error.Axis)
  else
    let candidate ←
      cartesian.stokes3.radau.PreparedRadauTransport3.impl.candidate prepared
    let fv ← cartesian.stokes3.StokesFrame3.impl.velocity candidate
    let operator ← cartesian.stokes3.FaceVelocity3.impl.operator fv
    let grid ← cartesian.stokes3.PeriodicStokes3.impl.grid operator
    let cells ← cartesian.grid3.Grid3.cells grid
    let shape ← cartesian.grid3.Grid3.shape grid
    let kp ← cartesian.stokes3.StokesFrame3.impl.pressure candidate
    let endpoint ← cartesian.stokes3.KinematicPressure3.as_slice kp
    let i := Slice.len endpoint
    let r ←
      cartesian.stokes3.certificate.patch_pressure.check_field
        cartesian.stokes3.certificate.patch_pressure.Field.Endpoint i cells
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i1 := Slice.len reference
      let r1 ←
        cartesian.stokes3.certificate.patch_pressure.check_field
          cartesian.stokes3.certificate.patch_pressure.Field.Reference i1 cells
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i2 := Slice.len scaled_dual
        let r2 ←
          cartesian.stokes3.certificate.patch_pressure.check_field
            cartesian.stokes3.certificate.patch_pressure.Field.Dual i2 cells
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let tx ←
            cartesian.stokes3.stress.patch.PatchTraction3.axis_weights
              observation cartesian.grid3.Axis3.X
          let ty ←
            cartesian.stokes3.stress.patch.PatchTraction3.axis_weights
              observation cartesian.grid3.Axis3.Y
          let tz ←
            cartesian.stokes3.stress.patch.PatchTraction3.axis_weights
              observation cartesian.grid3.Axis3.Z
          let i3 := Slice.len tx
          let i4 ← Array.index_usize shape 0#usize
          let r3 ←
            cartesian.stokes3.certificate.patch_pressure.check_table
              cartesian.grid3.Axis3.X i3 i4
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i5 := Slice.len ty
            let i6 ← Array.index_usize shape 1#usize
            let r4 ←
              cartesian.stokes3.certificate.patch_pressure.check_table
                cartesian.grid3.Axis3.Y i5 i6
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i7 := Slice.len tz
              let i8 ← Array.index_usize shape 2#usize
              let r5 ←
                cartesian.stokes3.certificate.patch_pressure.check_table
                  cartesian.grid3.Axis3.Z i7 i8
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                ok (core.result.Result.Ok
                  {
                    grid,
                    cells,
                    shape,
                    patch,
                    fields := { endpoint, reference, dual := scaled_dual },
                    tables := (Array.make 3#usize [ tx, ty, tz ])
                  })
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  cartesian.stokes3.certificate.patch_pressure.PatchInputs
                  (core.convert.FromSame
                  cartesian.stokes3.certificate.patch_pressure.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                cartesian.stokes3.certificate.patch_pressure.PatchInputs
                (core.convert.FromSame
                cartesian.stokes3.certificate.patch_pressure.Error) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              cartesian.stokes3.certificate.patch_pressure.PatchInputs
              (core.convert.FromSame
              cartesian.stokes3.certificate.patch_pressure.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            cartesian.stokes3.certificate.patch_pressure.PatchInputs
            (core.convert.FromSame
            cartesian.stokes3.certificate.patch_pressure.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          cartesian.stokes3.certificate.patch_pressure.PatchInputs
          (core.convert.FromSame
          cartesian.stokes3.certificate.patch_pressure.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        cartesian.stokes3.certificate.patch_pressure.PatchInputs
        (core.convert.FromSame
        cartesian.stokes3.certificate.patch_pressure.Error) residual

/-- [navier::cartesian::stokes3::certificate::patch_pressure::tangent_area]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 289:0-296:1 -/
def cartesian.stokes3.certificate.patch_pressure.tangent_area
  (grid : cartesian.grid3.Grid3) :
  Result (core.result.Result cartesian.stokes3.certificate.dyadic.Enclosure
    cartesian.stokes3.certificate.CertificateRefusal)
  := do
  let a ← cartesian.grid3.Grid3.impl.lengths grid
  let length_y ← Array.index_usize a 1#usize
  let length_z ← Array.index_usize a 2#usize
  let o ← cartesian.stokes3.certificate.patch_pressure.positive_word length_y
  let r ←
    core.option.Option.ok_or o
      (cartesian.stokes3.certificate.CertificateRefusal.NonPositiveLength
      cartesian.grid3.Axis3.Y)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ←
      cartesian.stokes3.certificate.patch_pressure.positive_word length_z
    let r1 ←
      core.option.Option.ok_or o1
        (cartesian.stokes3.certificate.CertificateRefusal.NonPositiveLength
        cartesian.grid3.Axis3.Z)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← cartesian.stokes3.certificate.patch_pressure.finite_point val
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r3 ← cartesian.stokes3.certificate.patch_pressure.finite_point val1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          cartesian.stokes3.certificate.dyadic.Enclosure.multiply val2 val3
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            cartesian.stokes3.certificate.dyadic.Enclosure
            (core.convert.FromSame
            cartesian.stokes3.certificate.CertificateRefusal) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          cartesian.stokes3.certificate.dyadic.Enclosure (core.convert.FromSame
          cartesian.stokes3.certificate.CertificateRefusal) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        cartesian.stokes3.certificate.dyadic.Enclosure (core.convert.FromSame
        cartesian.stokes3.certificate.CertificateRefusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      cartesian.stokes3.certificate.dyadic.Enclosure (core.convert.FromSame
      cartesian.stokes3.certificate.CertificateRefusal) residual

/-- [navier::cartesian::stokes3::stress::patch::geometry::{navier::cartesian::stokes3::stress::patch::PeriodicPatch3}::spans]:
    Source: 'src/cartesian/stokes3/stress/patch/geometry.rs', lines 91:4-93:5
    Visibility: public -/
def cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.spans
  (self : cartesian.stokes3.stress.patch.PeriodicPatch3) :
  Result (Array cartesian.stokes3.stress.patch.TurnSpan3 2#usize)
  := do
  ok self.spans

/-- [navier::cartesian::stokes3::stress::patch::geometry::{navier::cartesian::stokes3::stress::patch::TurnSpan3}::denominator]:
    Source: 'src/cartesian/stokes3/stress/patch/geometry.rs', lines 54:4-56:5
    Visibility: public -/
def cartesian.stokes3.stress.patch.geometry.TurnSpan3.denominator
  (self : cartesian.stokes3.stress.patch.TurnSpan3) : Result Std.U32 := do
  ok self.denominator

/-- [navier::cartesian::stokes3::stress::patch::geometry::{navier::cartesian::stokes3::stress::patch::TurnSpan3}::numerator]:
    Source: 'src/cartesian/stokes3/stress/patch/geometry.rs', lines 51:4-53:5
    Visibility: public -/
def cartesian.stokes3.stress.patch.geometry.TurnSpan3.numerator
  (self : cartesian.stokes3.stress.patch.TurnSpan3) : Result Std.U32 := do
  ok self.numerator

/-- [navier::cartesian::stokes3::certificate::patch_pressure::mean_parts]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 298:0-305:1 -/
def cartesian.stokes3.certificate.patch_pressure.mean_parts
  (patch : cartesian.stokes3.stress.patch.PeriodicPatch3) (cells : Std.Usize) :
  Result (Std.I128 × Std.U128)
  := do
  let a ← cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.spans patch
  let span_y ← Array.index_usize a 0#usize
  let span_z ← Array.index_usize a 1#usize
  let i ← cartesian.stokes3.stress.patch.geometry.TurnSpan3.numerator span_y
  let i1 ← I128.Insts.CoreConvertFromU32.from i
  let i2 ← cartesian.stokes3.stress.patch.geometry.TurnSpan3.numerator span_z
  let i3 ← I128.Insts.CoreConvertFromU32.from i2
  let numerator ← i1 * i3
  let i4 ← cartesian.stokes3.stress.patch.geometry.TurnSpan3.denominator span_y
  let i5 ← lift (core.convert.num.FromU128U32.from i4)
  let i6 ← cartesian.stokes3.stress.patch.geometry.TurnSpan3.denominator span_z
  let i7 ← lift (core.convert.num.FromU128U32.from i6)
  let i8 ← i5 * i7
  let i9 ← lift (UScalar.cast .U128 cells)
  let denominator ← i8 * i9
  ok (numerator, denominator)

/-- [navier::cartesian::stokes3::certificate::patch_pressure::pressure_sign]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 307:0-312:1 -/
def cartesian.stokes3.certificate.patch_pressure.pressure_sign
  (centered : cartesian.stokes3.certificate.dyadic.Enclosure)
  (orientation : cartesian.stokes3.stress.patch.PatchOrientation3) :
  Result cartesian.stokes3.certificate.dyadic.Enclosure
  := do
  match orientation with
  | cartesian.stokes3.stress.patch.PatchOrientation3.Positive =>
    cartesian.stokes3.certificate.dyadic.Enclosure.negate centered
  | cartesian.stokes3.stress.patch.PatchOrientation3.Negative => ok centered

/-- [navier::cartesian::stokes3::stress::patch::geometry::{navier::cartesian::stokes3::stress::patch::PeriodicPatch3}::orientation]:
    Source: 'src/cartesian/stokes3/stress/patch/geometry.rs', lines 82:4-84:5
    Visibility: public -/
def cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.orientation
  (self : cartesian.stokes3.stress.patch.PeriodicPatch3) :
  Result cartesian.stokes3.stress.patch.PatchOrientation3
  := do
  ok self.orientation

/-- [navier::cartesian::stokes3::certificate::patch_pressure::centered_row]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 314:0-331:1 -/
def cartesian.stokes3.certificate.patch_pressure.centered_row
  (inputs : cartesian.stokes3.certificate.patch_pressure.PatchInputs)
  (area : cartesian.stokes3.certificate.dyadic.Enclosure)
  (mean : cartesian.stokes3.certificate.dyadic.Enclosure) (cell : Std.Usize) :
  Result (core.result.Result cartesian.stokes3.certificate.dyadic.Enclosure
    cartesian.stokes3.certificate.patch_pressure.Error)
  := do
  let o ← cartesian.grid3.Grid3.coordinates inputs.grid cell
  let r ←
    core.option.Option.ok_or o
      (cartesian.stokes3.certificate.patch_pressure.Error.Layout cell)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let x ← Array.index_usize val 0#usize
    let y ← Array.index_usize val 1#usize
    let z ← Array.index_usize val 2#usize
    let tx ← Array.index_usize inputs.tables 0#usize
    let ty ← Array.index_usize inputs.tables 1#usize
    let tz ← Array.index_usize inputs.tables 2#usize
    let a ← Slice.index_usize tx x
    let pw ← Array.index_usize a 0#usize
    let r1 ←
      cartesian.stokes3.certificate.patch_pressure.table_weight pw
        cartesian.grid3.Axis3.X x
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let a1 ← Slice.index_usize ty y
      let pw1 ← Array.index_usize a1 0#usize
      let r2 ←
        cartesian.stokes3.certificate.patch_pressure.table_weight pw1
          cartesian.grid3.Axis3.Y y
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let a2 ← Slice.index_usize tz z
        let pw2 ← Array.index_usize a2 0#usize
        let r3 ←
          cartesian.stokes3.certificate.patch_pressure.table_weight pw2
            cartesian.grid3.Axis3.Z z
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let r4 ←
            cartesian.stokes3.certificate.dyadic.Enclosure.multiply val1 val2
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let r5 ←
              cartesian.stokes3.certificate.dyadic.Enclosure.multiply val4 val3
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let r6 ←
                cartesian.stokes3.certificate.dyadic.Enclosure.subtract val5
                  mean
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val6 =>
                let po ←
                  cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.orientation
                    inputs.patch
                let signed ←
                  cartesian.stokes3.certificate.patch_pressure.pressure_sign
                    val6 po
                let r7 ←
                  cartesian.stokes3.certificate.dyadic.Enclosure.multiply area
                    signed
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val7 =>
                  ok (core.result.Result.Ok val7)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    cartesian.stokes3.certificate.dyadic.Enclosure
                    cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
                    residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  cartesian.stokes3.certificate.dyadic.Enclosure
                  cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
                  residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                cartesian.stokes3.certificate.dyadic.Enclosure
                cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              cartesian.stokes3.certificate.dyadic.Enclosure
              cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            cartesian.stokes3.certificate.dyadic.Enclosure
            (core.convert.FromSame
            cartesian.stokes3.certificate.patch_pressure.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          cartesian.stokes3.certificate.dyadic.Enclosure (core.convert.FromSame
          cartesian.stokes3.certificate.patch_pressure.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        cartesian.stokes3.certificate.dyadic.Enclosure (core.convert.FromSame
        cartesian.stokes3.certificate.patch_pressure.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      cartesian.stokes3.certificate.dyadic.Enclosure (core.convert.FromSame
      cartesian.stokes3.certificate.patch_pressure.Error) residual

/-- [navier::cartesian::stokes3::certificate::patch_pressure::push_cell]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 333:0-349:1 -/
def cartesian.stokes3.certificate.patch_pressure.push_cell
  (inputs : cartesian.stokes3.certificate.patch_pressure.PatchInputs)
  (coefficients : Array cartesian.stokes3.certificate.dyadic.Enclosure 3#usize)
  (area : cartesian.stokes3.certificate.dyadic.Enclosure)
  (mean : cartesian.stokes3.certificate.dyadic.Enclosure) (cell : Std.Usize)
  (a : Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
  (budget : cartesian.stokes3.Stokes3Budget) :
  Result ((core.result.Result (Array
    cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
    cartesian.stokes3.certificate.patch_pressure.Error) ×
    cartesian.stokes3.Stokes3Budget)
  := do
  let defect ← Array.index_usize a 0#usize
  let residual ← Array.index_usize a 1#usize
  let (r, budget1) ← cartesian.stokes3.Stokes3Budget.charge budget 2#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ←
      cartesian.stokes3.certificate.patch_pressure.laplacians inputs.grid
        coefficients inputs.fields cell
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let lap_residual ← Array.index_usize val 0#usize
      let lap_dual ← Array.index_usize val 1#usize
      let r2 ←
        cartesian.stokes3.certificate.patch_pressure.centered_row inputs area
          mean cell
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let r3 ←
          cartesian.stokes3.certificate.dyadic.Enclosure.subtract val1 lap_dual
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let r4 ←
            cartesian.stokes3.certificate.patch_pressure.add_square defect val2
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let r5 ←
              cartesian.stokes3.certificate.patch_pressure.add_square residual
                lap_residual
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              ok (core.result.Result.Ok (Array.make 2#usize [ val3, val4 ]),
                budget1)
            | core.ops.control_flow.ControlFlow.Break residual1 =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (Array cartesian.stokes3.certificate.dyadic.Enclosure
                  2#usize)
                  cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
                  residual1
              ok (r6, budget1)
          | core.ops.control_flow.ControlFlow.Break residual1 =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
                cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
                residual1
            ok (r5, budget1)
        | core.ops.control_flow.ControlFlow.Break residual1 =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
              cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
              residual1
          ok (r4, budget1)
      | core.ops.control_flow.ControlFlow.Break residual1 =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
            (core.convert.FromSame
            cartesian.stokes3.certificate.patch_pressure.Error) residual1
        ok (r3, budget1)
    | core.ops.control_flow.ControlFlow.Break residual1 =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
          (core.convert.FromSame
          cartesian.stokes3.certificate.patch_pressure.Error) residual1
      ok (r2, budget1)
  | core.ops.control_flow.ControlFlow.Break residual1 =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
        cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromStokes3Error
        residual1
    ok (r1, budget1)

/-- [navier::cartesian::stokes3::certificate::patch_pressure::squared_sums]: loop body 0:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 361:4-372:5 -/
@[rust_loop_body]
def cartesian.stokes3.certificate.patch_pressure.squared_sums_loop.body
  (inputs : cartesian.stokes3.certificate.patch_pressure.PatchInputs)
  (coefficients : Array cartesian.stokes3.certificate.dyadic.Enclosure 3#usize)
  (area : cartesian.stokes3.certificate.dyadic.Enclosure)
  (mean : cartesian.stokes3.certificate.dyadic.Enclosure)
  (budget : cartesian.stokes3.Stokes3Budget)
  (sums : Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
  (cell : Std.Usize)
  (refused : Option cartesian.stokes3.certificate.patch_pressure.Error) :
  Result (ControlFlow (cartesian.stokes3.Stokes3Budget × (Array
    cartesian.stokes3.certificate.dyadic.Enclosure 2#usize) × Std.Usize ×
    (Option cartesian.stokes3.certificate.patch_pressure.Error))
    (cartesian.stokes3.Stokes3Budget × (Array
    cartesian.stokes3.certificate.dyadic.Enclosure 2#usize) × (Option
    cartesian.stokes3.certificate.patch_pressure.Error)))
  := do
  if cell < inputs.cells
  then
    let (r, budget1) ←
      cartesian.stokes3.certificate.patch_pressure.push_cell inputs
        coefficients area mean cell sums budget
    match r with
    | core.result.Result.Ok next =>
      let cell1 ← cell + 1#usize
      ok (cont (budget1, next, cell1, refused))
    | core.result.Result.Err error =>
      ok (cont (budget1, sums, inputs.cells, some error))
  else ok (done (budget, sums, refused))

/-- [navier::cartesian::stokes3::certificate::patch_pressure::squared_sums]: loop 0:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 361:4-372:5 -/
@[rust_loop]
def cartesian.stokes3.certificate.patch_pressure.squared_sums_loop
  (inputs : cartesian.stokes3.certificate.patch_pressure.PatchInputs)
  (coefficients : Array cartesian.stokes3.certificate.dyadic.Enclosure 3#usize)
  (area : cartesian.stokes3.certificate.dyadic.Enclosure)
  (mean : cartesian.stokes3.certificate.dyadic.Enclosure)
  (budget : cartesian.stokes3.Stokes3Budget)
  (sums : Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
  (cell : Std.Usize)
  (refused : Option cartesian.stokes3.certificate.patch_pressure.Error) :
  Result (cartesian.stokes3.Stokes3Budget × (Array
    cartesian.stokes3.certificate.dyadic.Enclosure 2#usize) × (Option
    cartesian.stokes3.certificate.patch_pressure.Error))
  := do
  loop
    (fun (budget1, sums1, cell1, refused1) =>
      cartesian.stokes3.certificate.patch_pressure.squared_sums_loop.body
      inputs coefficients area mean budget1 sums1 cell1 refused1)
    (budget, sums, cell, refused)

/-- [navier::cartesian::stokes3::certificate::patch_pressure::squared_sums]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 351:0-377:1 -/
def cartesian.stokes3.certificate.patch_pressure.squared_sums
  (inputs : cartesian.stokes3.certificate.patch_pressure.PatchInputs)
  (coefficients : Array cartesian.stokes3.certificate.dyadic.Enclosure 3#usize)
  (area : cartesian.stokes3.certificate.dyadic.Enclosure)
  (mean : cartesian.stokes3.certificate.dyadic.Enclosure)
  (budget : cartesian.stokes3.Stokes3Budget) :
  Result ((core.result.Result (Array
    cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
    cartesian.stokes3.certificate.patch_pressure.Error) ×
    cartesian.stokes3.Stokes3Budget)
  := do
  let sums :=
    Array.repeat 2#usize cartesian.stokes3.certificate.dyadic.Enclosure.ZERO
  let (budget1, sums1, refused) ←
    cartesian.stokes3.certificate.patch_pressure.squared_sums_loop inputs
      coefficients area mean budget sums 0#usize none
  match refused with
  | none => ok (core.result.Result.Ok sums1, budget1)
  | some error => ok (core.result.Result.Err error, budget1)

end NavierXPatchPressureScanCapture
