-- Selected bodies from the pinned Aeneas emission.
import Navier.XPatchPressureStencilCapture.Funs
import Navier.RadauEndpointTermsCapture.Funs
import Navier.Stokes3DyadicProductCapture.AddFuns

open Aeneas Aeneas.Std Result ControlFlow

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

noncomputable section

namespace NavierXPatchPressureLaplacianCapture

abbrev F64 := NavierSource.F64
abbrev binary64.Finite := NavierXPatchPressureStencilCapture.binary64.Finite
abbrev cartesian.grid3.Axis3 := NavierGrid3Source.cartesian.grid3.Axis3
namespace cartesian.grid3.Axis3
export NavierGrid3Source.cartesian.grid3.Axis3 (X Y Z)
end cartesian.grid3.Axis3
abbrev cartesian.grid3.Grid3 := NavierRadauEndpointTermsCapture.cartesian.grid3.Grid3
abbrev cartesian.stokes3.certificate.dyadic.Dyadic := NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.dyadic.Dyadic
abbrev cartesian.stokes3.certificate.dyadic.Enclosure := NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.dyadic.Enclosure
abbrev cartesian.stokes3.certificate.CertificateRefusal := NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.CertificateRefusal
abbrev cartesian.stokes3.certificate.patch_pressure.Field := NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.patch_pressure.Field
abbrev cartesian.stokes3.certificate.patch_pressure.Error := NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.patch_pressure.Error
namespace cartesian.stokes3.certificate.patch_pressure.Error
export NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.patch_pressure.Error (InverseSpacing Layout)
end cartesian.stokes3.certificate.patch_pressure.Error
abbrev cartesian.stokes3.certificate.patch_pressure.Fields := NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.patch_pressure.Fields
abbrev cartesian.stokes3.PeriodicStokes3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.PeriodicStokes3
abbrev cartesian.stokes3.StokesFrame3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.StokesFrame3
abbrev cartesian.stokes3.FaceVelocity3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.FaceVelocity3
abbrev cartesian.stokes3.radau.PreparedRadauTransport3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.radau.PreparedRadauTransport3

abbrev binary64.Nonnegative.parts := NavierXPatchPressureStencilCapture.binary64.Nonnegative.parts
abbrev binary64.Finite.from_bits := NavierXPatchPressureStencilCapture.binary64.Finite.from_bits
abbrev binary64.Finite.is_negative := NavierXPatchPressureStencilCapture.binary64.Finite.is_negative
abbrev binary64.Finite.impl.magnitude := NavierXPatchPressureStencilCapture.binary64.Finite.impl.magnitude
abbrev cartesian.stokes3.certificate.patch_pressure.finite_point := NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.patch_pressure.finite_point
abbrev cartesian.stokes3.certificate.patch_pressure.Fields.read := NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.patch_pressure.Fields.read
abbrev cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal := NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.subtract := NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.dyadic.Enclosure.subtract
abbrev cartesian.grid3.Axis3.index := NavierGrid3Source.cartesian.grid3.Axis3.index
abbrev cartesian.grid3.Grid3.neighbor := NavierRadauEndpointTermsCapture.cartesian.grid3.Grid3.neighbor
abbrev cartesian.stokes3.certificate.dyadic.Dyadic.ZERO := NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.ZERO
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.sum := NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Enclosure.sum
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.multiply := NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Enclosure.multiply
abbrev core.f64.F64.to_bits := NavierSource.core.f64.F64.to_bits
abbrev core.option.Option.ok_or := @NavierXPatchPressureStencilCapture.core.option.Option.ok_or

/-- [core::bool::{bool}::then_some]: pinned Rust core/src/bool.rs:36–38. -/
def core.bool.Bool.then_some {T : Type} (test : Bool) (value : T) :
    Result (Option T) := ok (if test then some value else none)

/-- [navier::cartesian::stokes3::certificate::dyadic::{navier::cartesian::stokes3::certificate::dyadic::Enclosure}::ZERO]
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 379:4-382:6
    Visibility: public -/
@[global_simps, irreducible]
def cartesian.stokes3.certificate.dyadic.Enclosure.ZERO
  : cartesian.stokes3.certificate.dyadic.Enclosure :=
  {
    lo := cartesian.stokes3.certificate.dyadic.Dyadic.ZERO,
    hi := cartesian.stokes3.certificate.dyadic.Dyadic.ZERO
  }

/-- [navier::cartesian::stokes3::certificate::patch_pressure::positive_word]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 76:0-79:1 -/
def cartesian.stokes3.certificate.patch_pressure.positive_word
  (word : F64) : Result (Option binary64.Finite) := do
  let i ← core.f64.F64.to_bits word
  let o ← binary64.Finite.from_bits i
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← binary64.Finite.is_negative val
    let b1 ←
      if b
      then ok false
      else
        do
        let n ← binary64.Finite.impl.magnitude val
        let (i1, _) ← binary64.Nonnegative.parts n
        ok (i1 != 0#u64)
    core.bool.Bool.then_some b1 val
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      binary64.Finite residual

/-- [navier::cartesian::stokes3::certificate::patch_pressure::axis_coefficient]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 100:0-105:1 -/
def cartesian.stokes3.certificate.patch_pressure.axis_coefficient
  (operator : cartesian.stokes3.PeriodicStokes3) (axis : cartesian.grid3.Axis3)
  :
  Result (core.result.Result cartesian.stokes3.certificate.dyadic.Enclosure
    cartesian.stokes3.certificate.patch_pressure.Error)
  := do
  let i ← cartesian.grid3.Axis3.index axis
  let fl ← Array.index_usize operator.inverse_spacing i
  let o ← cartesian.stokes3.certificate.patch_pressure.positive_word fl
  let r ←
    core.option.Option.ok_or o
      (cartesian.stokes3.certificate.patch_pressure.Error.InverseSpacing axis)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← cartesian.stokes3.certificate.patch_pressure.finite_point val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ←
        cartesian.stokes3.certificate.dyadic.Enclosure.multiply val1 val1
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
      cartesian.stokes3.certificate.dyadic.Enclosure (core.convert.FromSame
      cartesian.stokes3.certificate.patch_pressure.Error) residual

/-- [navier::cartesian::stokes3::{navier::cartesian::stokes3::StokesFrame3<'a>}::velocity]:
    Source: 'src/cartesian/stokes3.rs', lines 767:4-769:5
    Visibility: public -/
def cartesian.stokes3.StokesFrame3.impl.velocity
  (self : cartesian.stokes3.StokesFrame3) :
  Result cartesian.stokes3.FaceVelocity3
  := do
  ok self.velocity

/-- [navier::cartesian::stokes3::{navier::cartesian::stokes3::FaceVelocity3<'a>}::operator]:
    Source: 'src/cartesian/stokes3.rs', lines 743:4-745:5
    Visibility: public -/
def cartesian.stokes3.FaceVelocity3.impl.operator
  (self : cartesian.stokes3.FaceVelocity3) :
  Result cartesian.stokes3.PeriodicStokes3
  := do
  ok self.operator

/-- [navier::cartesian::stokes3::radau::{navier::cartesian::stokes3::radau::PreparedRadauTransport3<'s, 'a>}::candidate]:
    Source: 'src/cartesian/stokes3/radau.rs', lines 554:4-556:5
    Visibility: public -/
def cartesian.stokes3.radau.PreparedRadauTransport3.impl.candidate
  (self : cartesian.stokes3.radau.PreparedRadauTransport3) :
  Result cartesian.stokes3.StokesFrame3
  := do
  ok self.candidate

/-- [navier::cartesian::stokes3::certificate::patch_pressure::laplacian_coefficients]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 107:0-116:1 -/
def cartesian.stokes3.certificate.patch_pressure.laplacian_coefficients
  (prepared : cartesian.stokes3.radau.PreparedRadauTransport3) :
  Result (core.result.Result (Array
    cartesian.stokes3.certificate.dyadic.Enclosure 3#usize)
    cartesian.stokes3.certificate.patch_pressure.Error)
  := do
  let sf ←
    cartesian.stokes3.radau.PreparedRadauTransport3.impl.candidate prepared
  let fv ← cartesian.stokes3.StokesFrame3.impl.velocity sf
  let operator ← cartesian.stokes3.FaceVelocity3.impl.operator fv
  let r ←
    cartesian.stokes3.certificate.patch_pressure.axis_coefficient operator
      cartesian.grid3.Axis3.X
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ←
      cartesian.stokes3.certificate.patch_pressure.axis_coefficient operator
        cartesian.grid3.Axis3.Y
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ←
        cartesian.stokes3.certificate.patch_pressure.axis_coefficient operator
          cartesian.grid3.Axis3.Z
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        ok (core.result.Result.Ok (Array.make 3#usize [ val, val1, val2 ]))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array cartesian.stokes3.certificate.dyadic.Enclosure 3#usize)
          (core.convert.FromSame
          cartesian.stokes3.certificate.patch_pressure.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array cartesian.stokes3.certificate.dyadic.Enclosure 3#usize)
        (core.convert.FromSame
        cartesian.stokes3.certificate.patch_pressure.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array cartesian.stokes3.certificate.dyadic.Enclosure 3#usize)
      (core.convert.FromSame
      cartesian.stokes3.certificate.patch_pressure.Error) residual

/-- [navier::cartesian::stokes3::certificate::patch_pressure::add_laplacian_term]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 118:0-127:1 -/
def cartesian.stokes3.certificate.patch_pressure.add_laplacian_term
  (sum : cartesian.stokes3.certificate.dyadic.Enclosure)
  (coefficient : cartesian.stokes3.certificate.dyadic.Enclosure)
  (center : cartesian.stokes3.certificate.dyadic.Enclosure)
  (back : cartesian.stokes3.certificate.dyadic.Enclosure)
  (front : cartesian.stokes3.certificate.dyadic.Enclosure) :
  Result (core.result.Result cartesian.stokes3.certificate.dyadic.Enclosure
    cartesian.stokes3.certificate.CertificateRefusal)
  := do
  let r ← cartesian.stokes3.certificate.dyadic.Enclosure.subtract center back
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ←
      cartesian.stokes3.certificate.dyadic.Enclosure.subtract center front
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← cartesian.stokes3.certificate.dyadic.Enclosure.sum val val1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r3 ←
          cartesian.stokes3.certificate.dyadic.Enclosure.multiply coefficient
            val2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          cartesian.stokes3.certificate.dyadic.Enclosure.sum sum val3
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

/-- [navier::cartesian::stokes3::certificate::patch_pressure::add_laplacian_axis]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 129:0-155:1 -/
def cartesian.stokes3.certificate.patch_pressure.add_laplacian_axis
  (grid : cartesian.grid3.Grid3)
  (fields : cartesian.stokes3.certificate.patch_pressure.Fields)
  (cell : Std.Usize) (axis : cartesian.grid3.Axis3)
  (coefficient : cartesian.stokes3.certificate.dyadic.Enclosure)
  (a : Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
  (a1 : Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize) :
  Result (core.result.Result (Array
    cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
    cartesian.stokes3.certificate.patch_pressure.Error)
  := do
  let center_residual ← Array.index_usize a 0#usize
  let center_dual ← Array.index_usize a 1#usize
  let residual ← Array.index_usize a1 0#usize
  let dual ← Array.index_usize a1 1#usize
  let o ← cartesian.grid3.Grid3.neighbor grid cell axis false
  let r ←
    core.option.Option.ok_or o
      (cartesian.stokes3.certificate.patch_pressure.Error.Layout cell)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ←
      cartesian.stokes3.certificate.patch_pressure.Fields.read fields val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let back_residual ← Array.index_usize val1 0#usize
      let back_dual ← Array.index_usize val1 1#usize
      let o1 ← cartesian.grid3.Grid3.neighbor grid cell axis true
      let r2 ←
        core.option.Option.ok_or o1
          (cartesian.stokes3.certificate.patch_pressure.Error.Layout cell)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r3 ←
          cartesian.stokes3.certificate.patch_pressure.Fields.read fields val2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let front_residual ← Array.index_usize val3 0#usize
          let front_dual ← Array.index_usize val3 1#usize
          let r4 ←
            cartesian.stokes3.certificate.patch_pressure.add_laplacian_term
              residual coefficient center_residual back_residual front_residual
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let r5 ←
              cartesian.stokes3.certificate.patch_pressure.add_laplacian_term
                dual coefficient center_dual back_dual front_dual
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              ok (core.result.Result.Ok (Array.make 2#usize [ val4, val5 ]))
            | core.ops.control_flow.ControlFlow.Break residual1 =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
                cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
                residual1
          | core.ops.control_flow.ControlFlow.Break residual1 =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
              cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
              residual1
        | core.ops.control_flow.ControlFlow.Break residual1 =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
            (core.convert.FromSame
            cartesian.stokes3.certificate.patch_pressure.Error) residual1
      | core.ops.control_flow.ControlFlow.Break residual1 =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
          (core.convert.FromSame
          cartesian.stokes3.certificate.patch_pressure.Error) residual1
    | core.ops.control_flow.ControlFlow.Break residual1 =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
        (core.convert.FromSame
        cartesian.stokes3.certificate.patch_pressure.Error) residual1
  | core.ops.control_flow.ControlFlow.Break residual1 =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
      (core.convert.FromSame
      cartesian.stokes3.certificate.patch_pressure.Error) residual1

/-- [navier::cartesian::stokes3::certificate::patch_pressure::laplacians]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 157:0-175:1 -/
def cartesian.stokes3.certificate.patch_pressure.laplacians
  (grid : cartesian.grid3.Grid3)
  (a : Array cartesian.stokes3.certificate.dyadic.Enclosure 3#usize)
  (fields : cartesian.stokes3.certificate.patch_pressure.Fields)
  (cell : Std.Usize) :
  Result (core.result.Result (Array
    cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
    cartesian.stokes3.certificate.patch_pressure.Error)
  := do
  let x ← Array.index_usize a 0#usize
  let y ← Array.index_usize a 1#usize
  let z ← Array.index_usize a 2#usize
  let r ← cartesian.stokes3.certificate.patch_pressure.Fields.read fields cell
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a1 :=
      Array.repeat 2#usize cartesian.stokes3.certificate.dyadic.Enclosure.ZERO
    let r1 ←
      cartesian.stokes3.certificate.patch_pressure.add_laplacian_axis grid
        fields cell cartesian.grid3.Axis3.X x val a1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ←
        cartesian.stokes3.certificate.patch_pressure.add_laplacian_axis grid
          fields cell cartesian.grid3.Axis3.Y y val val1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        cartesian.stokes3.certificate.patch_pressure.add_laplacian_axis grid
          fields cell cartesian.grid3.Axis3.Z z val val2
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
          (core.convert.FromSame
          cartesian.stokes3.certificate.patch_pressure.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
        (core.convert.FromSame
        cartesian.stokes3.certificate.patch_pressure.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array cartesian.stokes3.certificate.dyadic.Enclosure 2#usize)
      (core.convert.FromSame
      cartesian.stokes3.certificate.patch_pressure.Error) residual

end NavierXPatchPressureLaplacianCapture
