-- Selected pinned Aeneas bodies with shared providers for unchanged operations.
import Navier.XPatchPressureScanCapture.Funs
import Navier.Stokes3DyadicProductCapture.Funs

open Aeneas Aeneas.Std Result ControlFlow

noncomputable section

namespace NavierXPatchPressureRatioCapture

abbrev cartesian.stokes3.certificate.dyadic.Direction := NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Direction
namespace cartesian.stokes3.certificate.dyadic.Direction
export NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Direction (Up Down)
end cartesian.stokes3.certificate.dyadic.Direction
abbrev cartesian.stokes3.certificate.dyadic.Dyadic := NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic
abbrev cartesian.stokes3.certificate.dyadic.Enclosure := NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Enclosure
abbrev cartesian.stokes3.certificate.CertificateRefusal := NavierStokes3DyadicShiftCapture.cartesian.stokes3.certificate.CertificateRefusal
namespace cartesian.stokes3.certificate.CertificateRefusal
export NavierStokes3DyadicShiftCapture.cartesian.stokes3.certificate.CertificateRefusal (Capacity ZeroDenominator)
end cartesian.stokes3.certificate.CertificateRefusal
abbrev cartesian.stokes3.stress.patch.PeriodicPatch3 := NavierXPatchReductionSource.cartesian.stokes3.stress.patch.PeriodicPatch3

abbrev cartesian.stokes3.certificate.dyadic.HALF := NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.HALF
abbrev cartesian.stokes3.certificate.dyadic.Dyadic.ZERO := NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.ZERO
abbrev cartesian.stokes3.certificate.dyadic.Dyadic.round := NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.round
abbrev cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpOrd := NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpOrd
abbrev cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic := NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.multiply := NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Enclosure.multiply
abbrev cartesian.stokes3.certificate.patch_pressure.mean_parts := NavierXPatchPressureScanCapture.cartesian.stokes3.certificate.patch_pressure.mean_parts
abbrev core.num.I128.unsigned_abs := NavierStokes3DyadicProductCapture.core.num.I128.unsigned_abs
def core.cmp.PartialOrd.le.default {α : Type} (inst : Aeneas.Std.core.cmp.PartialOrd α α)
    (a b : α) : Result Bool := Aeneas.Std.core.cmp.PartialOrd.le.default inst.partial_cmp a b

/-- [navier::cartesian::stokes3::certificate::dyadic::divide]: loop body 0:
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 328:4-340:5 -/
@[rust_loop_body]
def cartesian.stokes3.certificate.dyadic.divide_loop.body
  (denominator : Std.U128) (quotient : Std.U128) (remainder : Std.U128)
  (exponent : Std.I64) :
  Result (ControlFlow (Std.U128 × Std.U128 × Std.I64) (Std.U128 × Std.U128 ×
    Std.I64))
  := do
  let i ← cartesian.stokes3.certificate.dyadic.HALF
  let i1 ← i <<< 1#i32
  if quotient < i1
  then
    let i2 ← remainder >>> 127#i32
    let doubled ← remainder <<< 1#i32
    let quotient1 ← quotient <<< 1#i32
    let (quotient2, remainder1) ←
      if i2 = 1#u128
      then
        do
        let remainder2 ← lift (core.num.U128.wrapping_sub doubled denominator)
        let quotient3 ← lift (quotient1 ||| 1#u128)
        ok (quotient3, remainder2)
      else
        if doubled >= denominator
        then
          do
          let remainder2 ←
            lift (core.num.U128.wrapping_sub doubled denominator)
          let quotient3 ← lift (quotient1 ||| 1#u128)
          ok (quotient3, remainder2)
        else ok (quotient1, doubled)
    let exponent1 ← exponent - 1#i64
    ok (cont (quotient2, remainder1, exponent1))
  else ok (done (quotient, remainder, exponent))

/-- [navier::cartesian::stokes3::certificate::dyadic::divide]: loop 0:
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 328:4-340:5 -/
@[rust_loop]
def cartesian.stokes3.certificate.dyadic.divide_loop
  (denominator : Std.U128) (quotient : Std.U128) (remainder : Std.U128)
  (exponent : Std.I64) :
  Result (Std.U128 × Std.U128 × Std.I64)
  := do
  loop
    (fun (quotient1, remainder1, exponent1) =>
      cartesian.stokes3.certificate.dyadic.divide_loop.body denominator
      quotient1 remainder1 exponent1)
    (quotient, remainder, exponent)

/-- [navier::cartesian::stokes3::certificate::dyadic::divide]:
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 321:0-342:1 -/
def cartesian.stokes3.certificate.dyadic.divide
  (numerator : Std.U128) (denominator : Std.U128) :
  Result (Std.U128 × Std.I64 × Bool)
  := do
  if numerator = 0#u128
  then ok (0#u128, 0#i64, false)
  else
    let quotient ← numerator / denominator
    let remainder ← numerator % denominator
    let (quotient1, remainder1, exponent) ←
      cartesian.stokes3.certificate.dyadic.divide_loop denominator quotient
        remainder 0#i64
    ok (quotient1, exponent, remainder1 != 0#u128)

/-- [navier::cartesian::stokes3::certificate::dyadic::{navier::cartesian::stokes3::certificate::dyadic::Dyadic}::from_narrow_parts]:
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 152:4-160:5 -/
def cartesian.stokes3.certificate.dyadic.Dyadic.from_narrow_parts
  (negative : Bool) (numerator : Std.U128) (denominator : Std.U128)
  (direction : cartesian.stokes3.certificate.dyadic.Direction) :
  Result (core.result.Result cartesian.stokes3.certificate.dyadic.Dyadic
    cartesian.stokes3.certificate.CertificateRefusal)
  := do
  let (quotient, exponent, sticky) ←
    cartesian.stokes3.certificate.dyadic.divide numerator denominator
  cartesian.stokes3.certificate.dyadic.Dyadic.round negative (0#u128, quotient)
    exponent sticky direction

/-- [navier::cartesian::stokes3::certificate::dyadic::{navier::cartesian::stokes3::certificate::dyadic::Enclosure}::from_narrow_ratio]:
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 411:4-424:5 -/
def cartesian.stokes3.certificate.dyadic.Enclosure.from_narrow_ratio
  (numerator : Std.I128) (denominator : Std.U128) :
  Result (core.result.Result cartesian.stokes3.certificate.dyadic.Enclosure
    cartesian.stokes3.certificate.CertificateRefusal)
  := do
  if denominator = 0#u128
  then
    ok (core.result.Result.Err
      cartesian.stokes3.certificate.CertificateRefusal.ZeroDenominator)
  else
    let magnitude ← core.num.I128.unsigned_abs numerator
    let r ←
      cartesian.stokes3.certificate.dyadic.Dyadic.from_narrow_parts (numerator
        < 0#i128) magnitude denominator
        cartesian.stokes3.certificate.dyadic.Direction.Down
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ←
        cartesian.stokes3.certificate.dyadic.Dyadic.from_narrow_parts
          (numerator < 0#i128) magnitude denominator
          cartesian.stokes3.certificate.dyadic.Direction.Up
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok { lo := val, hi := val1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          cartesian.stokes3.certificate.dyadic.Enclosure (core.convert.FromSame
          cartesian.stokes3.certificate.CertificateRefusal) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        cartesian.stokes3.certificate.dyadic.Enclosure (core.convert.FromSame
        cartesian.stokes3.certificate.CertificateRefusal) residual

/-- [navier::cartesian::stokes3::certificate::dyadic::{navier::cartesian::stokes3::certificate::dyadic::Enclosure}::lower]:
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 433:4-435:5
    Visibility: public -/
def cartesian.stokes3.certificate.dyadic.Enclosure.lower
  (self : cartesian.stokes3.certificate.dyadic.Enclosure) :
  Result cartesian.stokes3.certificate.dyadic.Dyadic
  := do
  ok self.lo

/-- [navier::cartesian::stokes3::certificate::patch_pressure::axis_gap]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 191:0-195:1 -/
def cartesian.stokes3.certificate.patch_pressure.axis_gap
  (count : Std.Usize)
  (coefficient : cartesian.stokes3.certificate.dyadic.Enclosure) :
  Result (core.result.Result cartesian.stokes3.certificate.dyadic.Dyadic
    cartesian.stokes3.certificate.CertificateRefusal)
  := do
  let count1 ← lift (UScalar.cast .U128 count)
  let i ← count1 * count1
  let r ←
    cartesian.stokes3.certificate.dyadic.Enclosure.from_narrow_ratio 16#i128 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ←
      cartesian.stokes3.certificate.dyadic.Enclosure.multiply coefficient val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let d ← cartesian.stokes3.certificate.dyadic.Enclosure.lower val1
      ok (core.result.Result.Ok d)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        cartesian.stokes3.certificate.dyadic.Dyadic (core.convert.FromSame
        cartesian.stokes3.certificate.CertificateRefusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      cartesian.stokes3.certificate.dyadic.Dyadic (core.convert.FromSame
      cartesian.stokes3.certificate.CertificateRefusal) residual

/-- [navier::cartesian::stokes3::certificate::patch_pressure::chord_gap_lower]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 197:0-210:1 -/
def cartesian.stokes3.certificate.patch_pressure.chord_gap_lower
  (shape : Array Std.Usize 3#usize)
  (coefficients : Array cartesian.stokes3.certificate.dyadic.Enclosure 3#usize)
  :
  Result (core.result.Result cartesian.stokes3.certificate.dyadic.Dyadic
    cartesian.stokes3.certificate.CertificateRefusal)
  := do
  let nx ← Array.index_usize shape 0#usize
  let ny ← Array.index_usize shape 1#usize
  let nz ← Array.index_usize shape 2#usize
  let cx ← Array.index_usize coefficients 0#usize
  let cy ← Array.index_usize coefficients 1#usize
  let cz ← Array.index_usize coefficients 2#usize
  let r ← cartesian.stokes3.certificate.patch_pressure.axis_gap nx cx
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← cartesian.stokes3.certificate.patch_pressure.axis_gap ny cy
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let d ←
        core.cmp.Ord.min.trait_default
          cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpOrd val val1
      let r2 ← cartesian.stokes3.certificate.patch_pressure.axis_gap nz cz
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let gap ←
          core.cmp.Ord.min.trait_default
            cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpOrd d val2
        let b ←
          core.cmp.PartialOrd.le.default
            cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic
            gap cartesian.stokes3.certificate.dyadic.Dyadic.ZERO
        if b
        then
          ok (core.result.Result.Err
            cartesian.stokes3.certificate.CertificateRefusal.Capacity)
        else ok (core.result.Result.Ok gap)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          cartesian.stokes3.certificate.dyadic.Dyadic (core.convert.FromSame
          cartesian.stokes3.certificate.CertificateRefusal) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        cartesian.stokes3.certificate.dyadic.Dyadic (core.convert.FromSame
        cartesian.stokes3.certificate.CertificateRefusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      cartesian.stokes3.certificate.dyadic.Dyadic (core.convert.FromSame
      cartesian.stokes3.certificate.CertificateRefusal) residual

/-- [navier::cartesian::stokes3::certificate::patch_pressure::mean_interval]:
    Source: 'src/cartesian/stokes3/certificate/patch_pressure.rs', lines 312:0-315:1 -/
def cartesian.stokes3.certificate.patch_pressure.mean_interval
  (patch : cartesian.stokes3.stress.patch.PeriodicPatch3) (cells : Std.Usize) :
  Result (core.result.Result cartesian.stokes3.certificate.dyadic.Enclosure
    cartesian.stokes3.certificate.CertificateRefusal)
  := do
  let (numerator, denominator) ←
    cartesian.stokes3.certificate.patch_pressure.mean_parts patch cells
  cartesian.stokes3.certificate.dyadic.Enclosure.from_narrow_ratio numerator
    denominator

end NavierXPatchPressureRatioCapture
