import Navier.ArithmeticSource.Funs
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FunsExternal

open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.unusedVariables false
noncomputable section

namespace NavierRadauEndpointDivergenceCapture

abbrev binary64.Nonnegative := NavierArithmeticSource.binary64.Nonnegative
abbrev binary64.InvalidWord := NavierArithmeticSource.binary64.InvalidWord
abbrev reference.Register := NavierArithmeticSource.reference.Register
abbrev reference.triple.Term := NavierArithmeticSource.reference.triple.Term
abbrev reference.triple.Error := NavierArithmeticSource.reference.triple.Error
abbrev reference.triple.SignedSum := NavierArithmeticSource.reference.triple.SignedSum
abbrev reference.triple.evaluate := NavierArithmeticSource.reference.triple.evaluate
abbrev reference.triple.add := NavierArithmeticSource.reference.triple.add
abbrev reference.triple.SignedSum.finish := NavierArithmeticSource.reference.triple.SignedSum.finish
abbrev reference.Register.ZERO := NavierArithmeticSource.reference.Register.ZERO
abbrev reference.Register.compare {N : Std.Usize}  := @NavierArithmeticSource.reference.Register.compare N
abbrev reference.triple.product := NavierArithmeticSource.reference.triple.product
abbrev reference.triple.Row.impl.negative := NavierArithmeticSource.reference.triple.Row.impl.negative
abbrev reference.triple.Row.impl.numerator := NavierArithmeticSource.reference.triple.Row.impl.numerator

namespace reference.triple.Error
export NavierArithmeticSource.reference.triple.Error (TermCount Nonfinite Capacity)
end reference.triple.Error

abbrev core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq :=
  NavierFreeSurfaceResponsePiecewiseChargeSource.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq
abbrev core.result.Result.map_err {T E F O : Type} :=
  @NavierArithmeticSource.core.result.Result.map_err T E F O

/-- [navier::reference::triple::evaluate_two_nines::closure]
    Source: 'src/reference/triple.rs', lines 208:40-214:5 -/
@[reducible]
def reference.triple.evaluate_two_nines.closure := Unit

/-- Trait implementation: [core::cmp::{impl core::cmp::PartialEq<core::cmp::Ordering> for core::cmp::Ordering}]
    Source: '/rustc/library/core/src/cmp.rs', lines 398:43-398:52
    Name pattern: [core::cmp::PartialEq<core::cmp::Ordering, core::cmp::Ordering>] -/
@[reducible, rust_trait_impl
  "core::cmp::PartialEq<core::cmp::Ordering, core::cmp::Ordering>"]
impl_def core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering : core.cmp.PartialEq
  Ordering Ordering := {
  eq := core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq
  ne := core.cmp.PartialEq.ne.trait_default
    core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering
}

/-- [navier::reference::triple::add_row]:
    Source: 'src/reference/triple.rs', lines 196:0-202:1 -/
def reference.triple.add_row
  (sum : reference.triple.SignedSum) (negative : Bool)
  (magnitude : reference.Register 99#usize) :
  Result ((core.result.Result Unit reference.triple.Error) ×
    reference.triple.SignedSum)
  := do
  if negative
  then
    let (r, r1) ← reference.triple.add sum.negative magnitude
    ok (r, { sum with negative := r1 })
  else
    let (r, r1) ← reference.triple.add sum.positive magnitude
    ok (r, { sum with positive := r1 })

/-- [navier::reference::triple::evaluate_two_nines::{impl core::ops::function::FnOnce<(navier::reference::triple::Error,), navier::reference::triple::Error> for navier::reference::triple::evaluate_two_nines::closure}::call_once]:
    Source: 'src/reference/triple.rs', lines 208:40-214:5 -/
def
  reference.triple.evaluate_two_nines.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  (c : reference.triple.evaluate_two_nines.closure)
  (tupled_args : reference.triple.Error) :
  Result reference.triple.Error
  := do
  match tupled_args with
  | reference.triple.Error.TermCount _ => ok tupled_args
  | reference.triple.Error.Nonfinite term factor =>
    let i ← term + 9#usize
    ok (reference.triple.Error.Nonfinite i factor)
  | reference.triple.Error.Capacity => ok reference.triple.Error.Capacity

/-- Trait implementation: [navier::reference::triple::evaluate_two_nines::{impl core::ops::function::FnOnce<(navier::reference::triple::Error,), navier::reference::triple::Error> for navier::reference::triple::evaluate_two_nines::closure}]
    Source: 'src/reference/triple.rs', lines 208:40-214:5 -/
@[reducible]
def
  reference.triple.evaluate_two_nines.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
  : core.ops.function.FnOnce reference.triple.evaluate_two_nines.closure
  reference.triple.Error reference.triple.Error := {
  call_once :=
    reference.triple.evaluate_two_nines.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
}

/-- [navier::reference::triple::evaluate_two_nines]:
    Source: 'src/reference/triple.rs', lines 205:0-222:1 -/
def reference.triple.evaluate_two_nines
  (terms : Array reference.triple.Term 18#usize) :
  Result (core.result.Result (Bool × (reference.Register 99#usize))
    reference.triple.Error)
  := do
  let s ← lift (Array.to_slice terms)
  let (left, right) ← core.slice.Slice.split_at s 9#usize
  let r ← reference.triple.evaluate left
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue r1 =>
    let r2 ← reference.triple.evaluate right
    let r3 ←
      core.result.Result.map_err
        reference.triple.evaluate_two_nines.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
        r2 ()
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue r4 =>
      let b ← reference.triple.Row.impl.negative r1
      let r5 ← reference.triple.Row.impl.numerator r1
      let (r6, sum) ←
        reference.triple.add_row
          {
            positive := (reference.Register.ZERO 99#usize),
            negative := (reference.Register.ZERO 99#usize)
          } b r5
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r6
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b1 ← reference.triple.Row.impl.negative r4
        let r7 ← reference.triple.Row.impl.numerator r4
        let (r8, sum1) ← reference.triple.add_row sum b1 r7
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r8
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let p ← reference.triple.SignedSum.finish sum1
          ok (core.result.Result.Ok p)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Bool × (reference.Register 99#usize)) (core.convert.FromSame
            reference.triple.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Bool × (reference.Register 99#usize)) (core.convert.FromSame
          reference.triple.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Bool × (reference.Register 99#usize)) (core.convert.FromSame
        reference.triple.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Bool × (reference.Register 99#usize)) (core.convert.FromSame
      reference.triple.Error) residual

/-- [navier::binary64::{navier::binary64::Nonnegative}::TWO]
    Source: 'src/binary64.rs', lines 21:4-24:6 -/
@[global_simps, irreducible]
def binary64.Nonnegative.TWO : Result binary64.Nonnegative := do
  let i ← 1#u64 <<< 52#i32
  ok { significand := i, shift := 1023#usize }

/-- [navier::reference::triple::magnitude_le_doubled_product]:
    Source: 'src/reference/triple.rs', lines 225:0-231:1 -/
def reference.triple.magnitude_le_doubled_product
  (magnitude : reference.Register 99#usize) (step : binary64.Nonnegative)
  (limit : binary64.Nonnegative) :
  Result Bool
  := do
  let n ← binary64.Nonnegative.TWO
  let r ← reference.triple.product n step limit
  let o ← reference.Register.compare magnitude r
  core.cmp.PartialEq.ne.trait_default
    core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering o Ordering.gt

end NavierRadauEndpointDivergenceCapture
