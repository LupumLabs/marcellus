-- Selected pinned Aeneas bodies and shared providers.
import Navier.XPatchPressureRatioCapture.Funs
import Navier.XPatchPressureScanCapture.Funs
import Navier.XPatchReductionSource.FunsExternal

open Aeneas Aeneas.Std Result ControlFlow

set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

noncomputable section

namespace NavierXPatchPressureMarginCapture

abbrev binary64.Finite := NavierXPatchPressureStencilCapture.binary64.Finite

abbrev cartesian.stokes3.certificate.dyadic.Dyadic := NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic

abbrev cartesian.stokes3.certificate.dyadic.Enclosure := NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Enclosure

abbrev cartesian.stokes3.certificate.CertificateRefusal := NavierStokes3DyadicShiftCapture.cartesian.stokes3.certificate.CertificateRefusal

abbrev cartesian.stokes3.Stokes3Error := NavierXPatchPressureScanCapture.cartesian.stokes3.Stokes3Error

abbrev cartesian.stokes3.radau.PreparedRadauTransport3 := NavierXPatchPressureScanCapture.cartesian.stokes3.radau.PreparedRadauTransport3

abbrev cartesian.stokes3.stress.patch.PatchTraction3 := NavierXPatchPressureScanCapture.cartesian.stokes3.stress.patch.PatchTraction3

abbrev cartesian.stokes3.certificate.patch_pressure.Error := NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.patch_pressure.Error
namespace cartesian.stokes3.certificate.patch_pressure.Error
export NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.patch_pressure.Error (Frame Arithmetic Work)
end cartesian.stokes3.certificate.patch_pressure.Error

abbrev cartesian.stokes3.certificate.patch_pressure.PatchInputs := NavierXPatchPressureScanCapture.cartesian.stokes3.certificate.patch_pressure.PatchInputs

abbrev cartesian.stokes3.Stokes3Budget := NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget

/-- [navier::cartesian::stokes3::certificate::patch_pressure::Bounds]
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 56:0-60:1 -/
structure cartesian.stokes3.certificate.patch_pressure.Bounds where
  defect_upper : cartesian.stokes3.certificate.dyadic.Dyadic
  residual_upper : cartesian.stokes3.certificate.dyadic.Dyadic
  gap_lower : cartesian.stokes3.certificate.dyadic.Dyadic

/-- [navier::cartesian::stokes3::certificate::patch_pressure::MarginError]
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 421:0-426:1 -/
@[discriminant isize]
inductive cartesian.stokes3.certificate.patch_pressure.MarginError where
| Radius : cartesian.stokes3.certificate.patch_pressure.MarginError
| Pressure :
  cartesian.stokes3.certificate.patch_pressure.Error →
  cartesian.stokes3.certificate.patch_pressure.MarginError

abbrev binary64.Finite.from_bits := NavierXPatchPressureStencilCapture.binary64.Finite.from_bits
abbrev binary64.Finite.is_negative := NavierXPatchPressureStencilCapture.binary64.Finite.is_negative
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.point := NavierXPatchPressureScanCapture.cartesian.stokes3.certificate.dyadic.Enclosure.point
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.lower := NavierXPatchPressureRatioCapture.cartesian.stokes3.certificate.dyadic.Enclosure.lower
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.multiply := NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Enclosure.multiply
abbrev cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic := NavierXPatchPressureRatioCapture.cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic
abbrev cartesian.stokes3.certificate.patch_pressure.finite_point := NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.patch_pressure.finite_point
abbrev cartesian.stokes3.certificate.patch_pressure.admit := NavierXPatchPressureScanCapture.cartesian.stokes3.certificate.patch_pressure.admit
abbrev cartesian.stokes3.certificate.patch_pressure.tangent_area := NavierXPatchPressureScanCapture.cartesian.stokes3.certificate.patch_pressure.tangent_area
abbrev cartesian.stokes3.certificate.patch_pressure.squared_sums := NavierXPatchPressureScanCapture.cartesian.stokes3.certificate.patch_pressure.squared_sums
abbrev cartesian.stokes3.certificate.patch_pressure.laplacian_coefficients := NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.patch_pressure.laplacian_coefficients
abbrev cartesian.stokes3.certificate.patch_pressure.mean_interval := NavierXPatchPressureRatioCapture.cartesian.stokes3.certificate.patch_pressure.mean_interval
abbrev cartesian.stokes3.certificate.patch_pressure.chord_gap_lower := NavierXPatchPressureRatioCapture.cartesian.stokes3.certificate.patch_pressure.chord_gap_lower
abbrev cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromStokes3Error := NavierXPatchPressureScanCapture.cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromStokes3Error
abbrev cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal := NavierXPatchPressureScanCapture.cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
abbrev cartesian.stokes3.Stokes3Budget.charge := NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.charge
abbrev core.bool.Bool.then_some := @NavierXPatchPressureLaplacianCapture.core.bool.Bool.then_some
abbrev core.option.Option.ok_or := @NavierXPatchPressureScanCapture.core.option.Option.ok_or
abbrev core.cmp.PartialOrd.le.default := @NavierXPatchPressureRatioCapture.core.cmp.PartialOrd.le.default
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} (item : Option T) :
    Result (core.ops.control_flow.ControlFlow (Option core.convert.Infallible) T) :=
  match item with
  | some x => ok (.Continue x)
  | none => ok (.Break none)

def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
    (T : Type) (item : Option core.convert.Infallible) : Result (Option T) :=
  match item with | none => ok none | some x => nomatch x

/-- The only Rust operation outside this executable replay is borrowed raw pointer identity. -/
abbrev cartesian.stokes3.certificate.patch_pressure.FrameCheck :=
  cartesian.stokes3.radau.PreparedRadauTransport3 →
  cartesian.stokes3.stress.patch.PatchTraction3 → Result (core.result.Result Unit cartesian.stokes3.certificate.patch_pressure.Error)

/-- [navier::cartesian::stokes3::certificate::dyadic::{navier::cartesian::stokes3::certificate::dyadic::Enclosure}::upper]:
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 437:4-439:5
    Visibility: public -/
def cartesian.stokes3.certificate.dyadic.Enclosure.upper
  (self : cartesian.stokes3.certificate.dyadic.Enclosure) :
  Result cartesian.stokes3.certificate.dyadic.Dyadic
  := do
  ok self.hi

/-- [navier::cartesian::stokes3::certificate::patch_pressure::outward]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 397:0-418:1 -/
def cartesian.stokes3.certificate.patch_pressure.outward
  (same_frame : cartesian.stokes3.certificate.patch_pressure.FrameCheck)
  (prepared : cartesian.stokes3.radau.PreparedRadauTransport3)
  (observation : cartesian.stokes3.stress.patch.PatchTraction3)
  (reference : Slice Std.U64) (scaled_dual : Slice Std.U64)
  (budget : cartesian.stokes3.Stokes3Budget) :
  Result ((core.result.Result
    cartesian.stokes3.certificate.patch_pressure.Bounds
    cartesian.stokes3.certificate.patch_pressure.Error) ×
    cartesian.stokes3.Stokes3Budget)
  := do
  let r ←
    same_frame prepared
      observation
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ←
      cartesian.stokes3.certificate.patch_pressure.admit prepared observation
        reference scaled_dual
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue pi =>
      let (r2, budget1) ← cartesian.stokes3.Stokes3Budget.charge budget 1#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let r3 ←
          cartesian.stokes3.certificate.patch_pressure.laplacian_coefficients
            prepared
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let r4 ←
            cartesian.stokes3.certificate.patch_pressure.tangent_area pi.grid
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let r5 ←
              cartesian.stokes3.certificate.patch_pressure.mean_interval
                pi.patch pi.cells
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let r6 ←
                cartesian.stokes3.certificate.patch_pressure.chord_gap_lower
                  pi.shape val
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let (r7, budget2) ←
                  cartesian.stokes3.certificate.patch_pressure.squared_sums pi
                    val val1 val2 budget1
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val4 =>
                  let defect ← Array.index_usize val4 0#usize
                  let residual ← Array.index_usize val4 1#usize
                  let d ←
                    cartesian.stokes3.certificate.dyadic.Enclosure.upper defect
                  let d1 ←
                    cartesian.stokes3.certificate.dyadic.Enclosure.upper
                      residual
                  ok (core.result.Result.Ok
                    {
                      defect_upper := d,
                      residual_upper := d1,
                      gap_lower := val3
                    }, budget2)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r8 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      cartesian.stokes3.certificate.patch_pressure.Bounds
                      (core.convert.FromSame
                      cartesian.stokes3.certificate.patch_pressure.Error)
                      residual
                  ok (r8, budget2)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r7 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    cartesian.stokes3.certificate.patch_pressure.Bounds
                    cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
                    residual
                ok (r7, budget1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  cartesian.stokes3.certificate.patch_pressure.Bounds
                  cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
                  residual
              ok (r6, budget1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                cartesian.stokes3.certificate.patch_pressure.Bounds
                cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
                residual
            ok (r5, budget1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              cartesian.stokes3.certificate.patch_pressure.Bounds
              (core.convert.FromSame
              cartesian.stokes3.certificate.patch_pressure.Error) residual
          ok (r4, budget1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            cartesian.stokes3.certificate.patch_pressure.Bounds
            cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromStokes3Error
            residual
        ok (r3, budget1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          cartesian.stokes3.certificate.patch_pressure.Bounds
          (core.convert.FromSame
          cartesian.stokes3.certificate.patch_pressure.Error) residual
      ok (r2, budget)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        cartesian.stokes3.certificate.patch_pressure.Bounds
        (core.convert.FromSame
        cartesian.stokes3.certificate.patch_pressure.Error) residual
    ok (r1, budget)

/-- [navier::cartesian::stokes3::certificate::patch_pressure::{impl core::convert::From<navier::cartesian::stokes3::certificate::patch_pressure::Error> for navier::cartesian::stokes3::certificate::patch_pressure::MarginError}::from]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 420:27-420:43
    Visibility: public -/
def
  cartesian.stokes3.certificate.patch_pressure.MarginError.Insts.CoreConvertFromError.from
  (source : cartesian.stokes3.certificate.patch_pressure.Error) :
  Result cartesian.stokes3.certificate.patch_pressure.MarginError
  := do
  ok (cartesian.stokes3.certificate.patch_pressure.MarginError.Pressure source)

/-- Trait implementation: [navier::cartesian::stokes3::certificate::patch_pressure::{impl core::convert::From<navier::cartesian::stokes3::certificate::patch_pressure::Error> for navier::cartesian::stokes3::certificate::patch_pressure::MarginError}]
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 425:13-425:20 -/
@[reducible]
def
  cartesian.stokes3.certificate.patch_pressure.MarginError.Insts.CoreConvertFromError
  : core.convert.From cartesian.stokes3.certificate.patch_pressure.MarginError
  cartesian.stokes3.certificate.patch_pressure.Error := {
  «from» :=
    cartesian.stokes3.certificate.patch_pressure.MarginError.Insts.CoreConvertFromError.from
}

/-- [navier::cartesian::stokes3::certificate::patch_pressure::radius_word]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 428:0-431:1 -/
def cartesian.stokes3.certificate.patch_pressure.radius_word
  (bits : Std.U64) : Result (Option binary64.Finite) := do
  let o ← binary64.Finite.from_bits bits
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← binary64.Finite.is_negative val
    core.bool.Bool.then_some (¬ b) val
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      binary64.Finite residual

/-- [navier::cartesian::stokes3::certificate::patch_pressure::compare_margin]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 433:0-440:1 -/
def cartesian.stokes3.certificate.patch_pressure.compare_margin
  (bounds : cartesian.stokes3.certificate.patch_pressure.Bounds)
  (radius : binary64.Finite) :
  Result (core.result.Result Bool
    cartesian.stokes3.certificate.CertificateRefusal)
  := do
  let e ←
    cartesian.stokes3.certificate.dyadic.Enclosure.point bounds.defect_upper
  let e1 ←
    cartesian.stokes3.certificate.dyadic.Enclosure.point bounds.residual_upper
  let r ← cartesian.stokes3.certificate.dyadic.Enclosure.multiply e e1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let left_upper ← cartesian.stokes3.certificate.dyadic.Enclosure.upper val
    let e2 ←
      cartesian.stokes3.certificate.dyadic.Enclosure.point bounds.gap_lower
    let r1 ← cartesian.stokes3.certificate.patch_pressure.finite_point radius
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← cartesian.stokes3.certificate.dyadic.Enclosure.multiply e2 val1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r3 ←
          cartesian.stokes3.certificate.dyadic.Enclosure.multiply val2 val2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let right_lower ←
            cartesian.stokes3.certificate.dyadic.Enclosure.lower val3
          let b ←
            core.cmp.PartialOrd.le.default
              cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic
              left_upper right_lower
          ok (core.result.Result.Ok b)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Bool (core.convert.FromSame
            cartesian.stokes3.certificate.CertificateRefusal) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame
          cartesian.stokes3.certificate.CertificateRefusal) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame
        cartesian.stokes3.certificate.CertificateRefusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Bool (core.convert.FromSame
      cartesian.stokes3.certificate.CertificateRefusal) residual

/-- [navier::cartesian::stokes3::certificate::patch_pressure::finish_margin]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 442:0-450:1 -/
def cartesian.stokes3.certificate.patch_pressure.finish_margin
  (bounds : cartesian.stokes3.certificate.patch_pressure.Bounds)
  (radius : binary64.Finite) (budget : cartesian.stokes3.Stokes3Budget) :
  Result ((core.result.Result Bool
    cartesian.stokes3.certificate.patch_pressure.Error) ×
    cartesian.stokes3.Stokes3Budget)
  := do
  let (r, budget1) ← cartesian.stokes3.Stokes3Budget.charge budget 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ←
      cartesian.stokes3.certificate.patch_pressure.compare_margin bounds radius
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok val, budget1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool
          cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromCertificateRefusal
          residual
      ok (r2, budget1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool
        cartesian.stokes3.certificate.patch_pressure.Error.Insts.CoreConvertFromStokes3Error
        residual
    ok (r1, budget1)

/-- [navier::cartesian::stokes3::certificate::patch_pressure::within_margin]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 457:0-468:1 -/
def cartesian.stokes3.certificate.patch_pressure.within_margin
  (same_frame : cartesian.stokes3.certificate.patch_pressure.FrameCheck)
  (prepared : cartesian.stokes3.radau.PreparedRadauTransport3)
  (observation : cartesian.stokes3.stress.patch.PatchTraction3)
  (reference : Slice Std.U64) (scaled_dual : Slice Std.U64)
  (radius_bits : Std.U64) (budget : cartesian.stokes3.Stokes3Budget) :
  Result ((core.result.Result Bool
    cartesian.stokes3.certificate.patch_pressure.MarginError) ×
    cartesian.stokes3.Stokes3Budget)
  := do
  let o ← cartesian.stokes3.certificate.patch_pressure.radius_word radius_bits
  let r ←
    core.option.Option.ok_or o
      cartesian.stokes3.certificate.patch_pressure.MarginError.Radius
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, budget1) ←
      cartesian.stokes3.certificate.patch_pressure.outward same_frame prepared observation
        reference scaled_dual budget
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, budget2) ←
        cartesian.stokes3.certificate.patch_pressure.finish_margin val1 val
          budget1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        ok (core.result.Result.Ok val2, budget2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Bool
            cartesian.stokes3.certificate.patch_pressure.MarginError.Insts.CoreConvertFromError
            residual
        ok (r3, budget2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool
          cartesian.stokes3.certificate.patch_pressure.MarginError.Insts.CoreConvertFromError
          residual
      ok (r2, budget1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame
        cartesian.stokes3.certificate.patch_pressure.MarginError) residual
    ok (r1, budget)

end NavierXPatchPressureMarginCapture
