-- Derived by extract.mjs; complete unmodified emission is retained in raw/.
import Navier.Stokes3FrameInitCapture.Funs
import Navier.Stokes3ReferenceTableCapture.Types
import Navier.Stokes3ReferenceTableCapture.FunsExternal
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048

/- You can remove the following line by using the CLI option `-all-computable`: -/
noncomputable section

namespace NavierStokes3ViscosityProducerCapture

/-- [navier::cartesian::stokes3::certificate::arithmetic::{navier::cartesian::stokes3::certificate::arithmetic::CertificateRational}::binary_window]:
    Source: 'src/cartesian/stokes3/certificate/arithmetic.rs', lines 724:4-741:5 -/
def cartesian.stokes3.certificate.arithmetic.CertificateRational.binary_window
  (self : cartesian.stokes3.certificate.arithmetic.CertificateRational)
  (width : Std.U32) :
  Result (core.result.Result (Bool × Std.U128 × Std.I64 × Bool)
    cartesian.stokes3.certificate.arithmetic.Capacity)
  := do
  let b ←
    cartesian.stokes3.certificate.arithmetic.CertificateRational.is_zero self
  if b
  then ok (core.result.Result.Ok (false, 0#u128, 0#i64, false))
  else
    let i ← I64.Insts.CoreConvertFromU32.from width
    let a ←
      cartesian.stokes3.certificate.arithmetic.CertificateRational.den self
    let i1 ← cartesian.stokes3.certificate.arithmetic.bits a
    let i2 ← I64.Insts.CoreConvertFromU32.from i1
    let i3 ← i + i2
    let a1 ←
      cartesian.stokes3.certificate.arithmetic.CertificateRational.num self
    let i4 ← cartesian.stokes3.certificate.arithmetic.bits a1
    let i5 ← I64.Insts.CoreConvertFromU32.from i4
    let shift ← i3 - i5
    if shift >= 0#i64
    then
      let i6 ← lift (IScalar.hcast .U32 shift)
      let r ← cartesian.stokes3.certificate.arithmetic.shift_left a1 i6
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let quotient ← cartesian.stokes3.certificate.arithmetic.divide val a
        let r1 ← cartesian.stokes3.certificate.arithmetic.multiply quotient a
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let sticky ←
            core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64 val1
              val
          let i7 ← Array.index_usize quotient 0#usize
          let i8 ← lift (core.convert.num.FromU128U64.from i7)
          let i9 ← Array.index_usize quotient 1#usize
          let i10 ← lift (core.convert.num.FromU128U64.from i9)
          let i11 ← i10 <<< 64#i32
          let q ← lift (i8 ||| i11)
          let i12 ← -. shift
          ok (core.result.Result.Ok (self.negative, q, i12, sticky))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Bool × Std.U128 × Std.I64 × Bool) (core.convert.FromSame
            cartesian.stokes3.certificate.arithmetic.Capacity) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Bool × Std.U128 × Std.I64 × Bool) (core.convert.FromSame
          cartesian.stokes3.certificate.arithmetic.Capacity) residual
    else
      let i6 ← core.num.I64.unsigned_abs shift
      let i7 ← lift (UScalar.cast .U32 i6)
      let r ← cartesian.stokes3.certificate.arithmetic.shift_left a i7
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let quotient ← cartesian.stokes3.certificate.arithmetic.divide a1 val
        let r1 ← cartesian.stokes3.certificate.arithmetic.multiply quotient val
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let sticky ←
            core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64 val1 a1
          let i8 ← Array.index_usize quotient 0#usize
          let i9 ← lift (core.convert.num.FromU128U64.from i8)
          let i10 ← Array.index_usize quotient 1#usize
          let i11 ← lift (core.convert.num.FromU128U64.from i10)
          let i12 ← i11 <<< 64#i32
          let q ← lift (i9 ||| i12)
          let i13 ← -. shift
          ok (core.result.Result.Ok (self.negative, q, i13, sticky))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Bool × Std.U128 × Std.I64 × Bool) (core.convert.FromSame
            cartesian.stokes3.certificate.arithmetic.Capacity) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Bool × Std.U128 × Std.I64 × Bool) (core.convert.FromSame
          cartesian.stokes3.certificate.arithmetic.Capacity) residual

/-- [navier::cartesian::stokes3::certificate::dyadic::DYADIC_BITS]
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 20:0-20:33
    Visibility: public -/
@[global_simps, irreducible]
def cartesian.stokes3.certificate.dyadic.DYADIC_BITS : Std.U32 := 120#u32

/-- [navier::cartesian::stokes3::certificate::dyadic::TOP]
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 22:0-22:35 -/
@[global_simps, irreducible]
def cartesian.stokes3.certificate.dyadic.TOP : Result Std.U128 :=
  1#u128 <<< cartesian.stokes3.certificate.dyadic.DYADIC_BITS

/-- [navier::cartesian::stokes3::certificate::dyadic::HALF]
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 23:0-23:42 -/
@[global_simps, irreducible]
def cartesian.stokes3.certificate.dyadic.HALF : Result Std.U128 := do
  let i ← cartesian.stokes3.certificate.dyadic.DYADIC_BITS - 1#u32
  1#u128 <<< i

/-- [navier::cartesian::stokes3::certificate::dyadic::{impl core::cmp::PartialEq<navier::cartesian::stokes3::certificate::dyadic::Direction> for navier::cartesian::stokes3::certificate::dyadic::Direction}::eq]:
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 31:29-31:38
    Visibility: public -/
def
  cartesian.stokes3.certificate.dyadic.Direction.Insts.CoreCmpPartialEqDirection.eq
  (self : cartesian.stokes3.certificate.dyadic.Direction)
  (other : cartesian.stokes3.certificate.dyadic.Direction) :
  Result Bool
  := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [navier::cartesian::stokes3::certificate::dyadic::bit_length]:
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 57:0-63:1 -/
def cartesian.stokes3.certificate.dyadic.bit_length
  (high : Std.U128) (low : Std.U128) : Result Std.U32 := do
  if high != 0#u128
  then let i ← lift (core.num.U128.leading_zeros high)
       256#u32 - i
  else let i ← lift (core.num.U128.leading_zeros low)
       128#u32 - i

/-- [navier::cartesian::stokes3::certificate::dyadic::{navier::cartesian::stokes3::certificate::dyadic::Dyadic}::ZERO]
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 80:4-83:6
    Visibility: public -/
@[global_simps, irreducible]
def cartesian.stokes3.certificate.dyadic.Dyadic.ZERO
  : cartesian.stokes3.certificate.dyadic.Dyadic :=
  { mantissa := 0#i128, exponent := 0#i32 }

/-- [navier::cartesian::stokes3::certificate::dyadic::{navier::cartesian::stokes3::certificate::dyadic::Dyadic}::round::{impl core::ops::function::FnOnce<(core::num::error::TryFromIntError,), navier::cartesian::stokes3::certificate::CertificateRefusal> for navier::cartesian::stokes3::certificate::dyadic::{navier::cartesian::stokes3::certificate::dyadic::Dyadic}::round::closure}::call_once]:
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 126:55-126:87 -/
def
  cartesian.stokes3.certificate.dyadic.Dyadic.round.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorCertificateRefusal.call_once
  (c : cartesian.stokes3.certificate.dyadic.Dyadic.round.closure)
  (tupled_args : core.num.error.TryFromIntError) :
  Result cartesian.stokes3.certificate.CertificateRefusal
  := do
  ok cartesian.stokes3.certificate.CertificateRefusal.Capacity

/-- Trait implementation: [navier::cartesian::stokes3::certificate::dyadic::{navier::cartesian::stokes3::certificate::dyadic::Dyadic}::round::{impl core::ops::function::FnOnce<(core::num::error::TryFromIntError,), navier::cartesian::stokes3::certificate::CertificateRefusal> for navier::cartesian::stokes3::certificate::dyadic::{navier::cartesian::stokes3::certificate::dyadic::Dyadic}::round::closure}]
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 126:55-126:87 -/
@[reducible]
def
  cartesian.stokes3.certificate.dyadic.Dyadic.round.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorCertificateRefusal
  : core.ops.function.FnOnce
  cartesian.stokes3.certificate.dyadic.Dyadic.round.closure
  core.num.error.TryFromIntError
  cartesian.stokes3.certificate.CertificateRefusal := {
  call_once :=
    cartesian.stokes3.certificate.dyadic.Dyadic.round.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorCertificateRefusal.call_once
}

/-- [navier::cartesian::stokes3::certificate::dyadic::{navier::cartesian::stokes3::certificate::dyadic::Dyadic}::round]:
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 88:4-133:5 -/
def cartesian.stokes3.certificate.dyadic.Dyadic.round
  (negative : Bool) (p : (Std.U128 × Std.U128)) (exponent : Std.I64)
  (sticky : Bool) (direction : cartesian.stokes3.certificate.dyadic.Direction)
  :
  Result (core.result.Result cartesian.stokes3.certificate.dyadic.Dyadic
    cartesian.stokes3.certificate.CertificateRefusal)
  := do
  let (high, low) := p
  let length ← cartesian.stokes3.certificate.dyadic.bit_length high low
  let (magnitude, exponent1, lost) ←
    if length > cartesian.stokes3.certificate.dyadic.DYADIC_BITS
    then
      do
      let shift ← length - cartesian.stokes3.certificate.dyadic.DYADIC_BITS
      let (kept, dropped) ←
        if shift >= 128#u32
        then
          do
          let i ← shift - 128#u32
          let i1 ← high >>> i
          let b ←
            if low != 0#u128
            then ok true
            else
              do
              let i2 ← 1#u128 <<< i
              let i3 ← i2 - 1#u128
              let i4 ← lift (high &&& i3)
              ok (i4 != 0#u128)
          ok (i1, b)
        else
          do
          let i ← low >>> shift
          let i1 ← 128#u32 - shift
          let i2 ← high <<< i1
          let i3 ← lift (i ||| i2)
          let i4 ← 1#u128 <<< shift
          let i5 ← i4 - 1#u128
          let i6 ← lift (low &&& i5)
          ok (i3, i6 != 0#u128)
      let i ← I64.Insts.CoreConvertFromU32.from shift
      let i1 ← exponent + i
      let b ← if dropped
              then ok true
              else ok sticky
      ok (kept, i1, b)
    else ok (low, exponent, sticky)
  let magnitude1 ←
    if lost
    then
      do
      let b ←
        cartesian.stokes3.certificate.dyadic.Direction.Insts.CoreCmpPartialEqDirection.eq
          direction cartesian.stokes3.certificate.dyadic.Direction.Up
      if b != negative
      then magnitude + 1#u128
      else ok magnitude
    else ok magnitude
  if magnitude1 = 0#u128
  then
    ok (core.result.Result.Ok cartesian.stokes3.certificate.dyadic.Dyadic.ZERO)
  else
    let i ← cartesian.stokes3.certificate.dyadic.TOP
    let (magnitude2, exponent2) ←
      if magnitude1 = i
      then
        do
        let magnitude3 ← cartesian.stokes3.certificate.dyadic.HALF
        let exponent3 ← exponent1 + 1#i64
        ok (magnitude3, exponent3)
      else ok (magnitude1, exponent1)
    let i1 ← lift (core.num.U128.leading_zeros magnitude2)
    let i2 ← 128#u32 - i1
    let normalization_shift ←
      cartesian.stokes3.certificate.dyadic.DYADIC_BITS - i2
    let magnitude3 ← magnitude2 <<< normalization_shift
    let i3 ← I64.Insts.CoreConvertFromU32.from normalization_shift
    let exponent3 ← exponent2 - i3
    let r ← I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from exponent3
    let r1 ←
      core.result.Result.map_err
        cartesian.stokes3.certificate.dyadic.Dyadic.round.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorCertificateRefusal
        r ()
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let mantissa ← lift (UScalar.hcast .I128 magnitude3)
      if negative
      then
        let mantissa1 ← -. mantissa
        ok (core.result.Result.Ok { mantissa := mantissa1, exponent := val })
      else ok (core.result.Result.Ok { mantissa, exponent := val })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        cartesian.stokes3.certificate.dyadic.Dyadic (core.convert.FromSame
        cartesian.stokes3.certificate.CertificateRefusal) residual

/-- [navier::cartesian::stokes3::certificate::dyadic::divide]: loop body 0:
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 319:4-331:5 -/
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
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 319:4-331:5 -/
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
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 312:0-333:1 -/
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

/-- [navier::cartesian::stokes3::certificate::dyadic::{navier::cartesian::stokes3::certificate::dyadic::Dyadic}::from_rational]:
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 141:4-151:5 -/
def cartesian.stokes3.certificate.dyadic.Dyadic.from_rational
  (value : cartesian.stokes3.certificate.arithmetic.CertificateRational)
  (direction : cartesian.stokes3.certificate.dyadic.Direction) :
  Result (core.result.Result cartesian.stokes3.certificate.dyadic.Dyadic
    cartesian.stokes3.certificate.CertificateRefusal)
  := do
  let o ←
    cartesian.stokes3.certificate.arithmetic.CertificateRational.narrow_parts
      value
  match o with
  | none =>
    let r ←
      cartesian.stokes3.certificate.arithmetic.CertificateRational.binary_window
        value cartesian.stokes3.certificate.dyadic.DYADIC_BITS
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (negative, quotient, exponent, sticky) := val
      cartesian.stokes3.certificate.dyadic.Dyadic.round negative (0#u128,
        quotient) exponent sticky direction
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        cartesian.stokes3.certificate.dyadic.Dyadic
        cartesian.stokes3.certificate.CertificateRefusal.Insts.CoreConvertFromCapacity
        residual
  | some t =>
    let (negative, numerator, denominator) := t
    let (quotient, exponent, sticky) ←
      cartesian.stokes3.certificate.dyadic.divide numerator denominator
    cartesian.stokes3.certificate.dyadic.Dyadic.round negative (0#u128,
      quotient) exponent sticky direction

/-- [navier::cartesian::stokes3::certificate::dyadic::{navier::cartesian::stokes3::certificate::dyadic::Enclosure}::from_rational]:
    Source: 'src/cartesian/stokes3/certificate/dyadic.rs', lines 394:4-399:5
    Visibility: public -/
def cartesian.stokes3.certificate.dyadic.Enclosure.from_rational
  (value : cartesian.stokes3.certificate.arithmetic.CertificateRational) :
  Result (core.result.Result cartesian.stokes3.certificate.dyadic.Enclosure
    cartesian.stokes3.certificate.CertificateRefusal)
  := do
  let r ←
    cartesian.stokes3.certificate.dyadic.Dyadic.from_rational value
      cartesian.stokes3.certificate.dyadic.Direction.Down
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ←
      cartesian.stokes3.certificate.dyadic.Dyadic.from_rational value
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

/-- [navier::cartesian::stokes3::certificate::reference::enclose_row]: loop body 0:
    Source: 'src/cartesian/stokes3/certificate/reference.rs', lines 344:4-353:1 -/
@[rust_loop_body]
def cartesian.stokes3.certificate.reference.enclose_row_loop.body
  (iter : core.slice.iter.Iter (Array
  cartesian.stokes3.certificate.arithmetic.CertificateRational 3#usize))
  (out : alloc.vec.Vec (Array cartesian.stokes3.certificate.dyadic.Enclosure
  3#usize)) :
  Result (ControlFlow ((core.slice.iter.Iter (Array
    cartesian.stokes3.certificate.arithmetic.CertificateRational 3#usize)) ×
    (alloc.vec.Vec (Array cartesian.stokes3.certificate.dyadic.Enclosure
    3#usize))) (core.result.Result (alloc.vec.Vec (Array
    cartesian.stokes3.certificate.dyadic.Enclosure 3#usize))
    cartesian.stokes3.certificate.CertificateRefusal))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some z =>
    let cr ← Array.index_usize z 0#usize
    let r ← cartesian.stokes3.certificate.dyadic.Enclosure.from_rational cr
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let cr1 ← Array.index_usize z 1#usize
      let r1 ← cartesian.stokes3.certificate.dyadic.Enclosure.from_rational cr1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let cr2 ← Array.index_usize z 2#usize
        let r2 ←
          cartesian.stokes3.certificate.dyadic.Enclosure.from_rational cr2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let out1 ←
            alloc.vec.Vec.push out (Array.make 3#usize [ val, val1, val2 ] :
              Array cartesian.stokes3.certificate.dyadic.Enclosure 3#usize)
          ok (cont (iter1, out1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (Array
              cartesian.stokes3.certificate.dyadic.Enclosure 3#usize))
              (core.convert.FromSame
              cartesian.stokes3.certificate.CertificateRefusal) residual
          ok (done r3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (Array
            cartesian.stokes3.certificate.dyadic.Enclosure 3#usize))
            (core.convert.FromSame
            cartesian.stokes3.certificate.CertificateRefusal) residual
        ok (done r2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Array cartesian.stokes3.certificate.dyadic.Enclosure
          3#usize)) (core.convert.FromSame
          cartesian.stokes3.certificate.CertificateRefusal) residual
      ok (done r1)

/-- [navier::cartesian::stokes3::certificate::reference::enclose_row]: loop 0:
    Source: 'src/cartesian/stokes3/certificate/reference.rs', lines 344:4-353:1 -/
@[rust_loop]
def cartesian.stokes3.certificate.reference.enclose_row_loop
  (iter : core.slice.iter.Iter (Array
  cartesian.stokes3.certificate.arithmetic.CertificateRational 3#usize))
  (out : alloc.vec.Vec (Array cartesian.stokes3.certificate.dyadic.Enclosure
  3#usize)) :
  Result (core.result.Result (alloc.vec.Vec (Array
    cartesian.stokes3.certificate.dyadic.Enclosure 3#usize))
    cartesian.stokes3.certificate.CertificateRefusal)
  := do
  loop
    (fun (iter1, out1) =>
      cartesian.stokes3.certificate.reference.enclose_row_loop.body iter1 out1)
    (iter, out)

/-- [navier::cartesian::stokes3::certificate::reference::enclose_row]:
    Source: 'src/cartesian/stokes3/certificate/reference.rs', lines 340:0-353:1 -/
def cartesian.stokes3.certificate.reference.enclose_row
  (row : Slice (Array
  cartesian.stokes3.certificate.arithmetic.CertificateRational 3#usize)) :
  Result (core.result.Result (alloc.vec.Vec (Array
    cartesian.stokes3.certificate.dyadic.Enclosure 3#usize))
    cartesian.stokes3.certificate.CertificateRefusal)
  := do
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter row
  cartesian.stokes3.certificate.reference.enclose_row_loop iter
    (alloc.vec.Vec.new (Array cartesian.stokes3.certificate.dyadic.Enclosure
    3#usize))

/-- [navier::cartesian::stokes3::certificate::reference::enclose]: loop body 0:
    Source: 'src/cartesian/stokes3/certificate/reference.rs', lines 359:4-364:1 -/
@[rust_loop_body]
def cartesian.stokes3.certificate.reference.enclose_loop.body
  (iter : core.slice.iter.Iter (alloc.vec.Vec (Array
  cartesian.stokes3.certificate.arithmetic.CertificateRational 3#usize)))
  (out : alloc.vec.Vec (alloc.vec.Vec (Array
  cartesian.stokes3.certificate.dyadic.Enclosure 3#usize))) :
  Result (ControlFlow ((core.slice.iter.Iter (alloc.vec.Vec (Array
    cartesian.stokes3.certificate.arithmetic.CertificateRational 3#usize))) ×
    (alloc.vec.Vec (alloc.vec.Vec (Array
    cartesian.stokes3.certificate.dyadic.Enclosure 3#usize))))
    (core.result.Result (alloc.vec.Vec (alloc.vec.Vec (Array
    cartesian.stokes3.certificate.dyadic.Enclosure 3#usize)))
    cartesian.stokes3.certificate.CertificateRefusal))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some row =>
    let s := alloc.vec.Vec.deref row
    let r ← cartesian.stokes3.certificate.reference.enclose_row s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec (Array
          cartesian.stokes3.certificate.dyadic.Enclosure 3#usize)))
          (core.convert.FromSame
          cartesian.stokes3.certificate.CertificateRefusal) residual
      ok (done r1)

/-- [navier::cartesian::stokes3::certificate::reference::enclose]: loop 0:
    Source: 'src/cartesian/stokes3/certificate/reference.rs', lines 359:4-364:1 -/
@[rust_loop]
def cartesian.stokes3.certificate.reference.enclose_loop
  (iter : core.slice.iter.Iter (alloc.vec.Vec (Array
  cartesian.stokes3.certificate.arithmetic.CertificateRational 3#usize)))
  (out : alloc.vec.Vec (alloc.vec.Vec (Array
  cartesian.stokes3.certificate.dyadic.Enclosure 3#usize))) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec (Array
    cartesian.stokes3.certificate.dyadic.Enclosure 3#usize)))
    cartesian.stokes3.certificate.CertificateRefusal)
  := do
  loop
    (fun (iter1, out1) =>
      cartesian.stokes3.certificate.reference.enclose_loop.body iter1 out1)
    (iter, out)

/-- [navier::cartesian::stokes3::certificate::reference::enclose]:
    Source: 'src/cartesian/stokes3/certificate/reference.rs', lines 355:0-364:1 -/
def cartesian.stokes3.certificate.reference.enclose
  (rows : Slice (alloc.vec.Vec (Array
  cartesian.stokes3.certificate.arithmetic.CertificateRational 3#usize))) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec (Array
    cartesian.stokes3.certificate.dyadic.Enclosure 3#usize)))
    cartesian.stokes3.certificate.CertificateRefusal)
  := do
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
      rows
  cartesian.stokes3.certificate.reference.enclose_loop iter (alloc.vec.Vec.new
    (alloc.vec.Vec (Array cartesian.stokes3.certificate.dyadic.Enclosure
    3#usize)))

end NavierStokes3ViscosityProducerCapture
