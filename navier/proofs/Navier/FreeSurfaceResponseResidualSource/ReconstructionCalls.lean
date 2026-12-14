import Navier.FreeSurfaceResponseResidualSource.FunsParts.Reconstruction

/-! A common spelling of the three emitted reconstruction loop bodies. The
following equalities are definitional checks against those actual source calls. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.ReconstructionCalls

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response free_surface.response.residual

abbrev Integer64 := arithmetic.Integer 64#usize
abbrev Reply := core.result.Result Integer64 arithmetic.Capacity
abbrev Flow := ControlFlow (Integer64 × Usize) Reply

/-- The emitted contribution and Capacity continuations, including cursor advancement. -/
def accumulate (receipt : Receipt) (inputs : assembly.Inputs)
    (mode phase component power index stage : Usize) (numerator : I64) (denominator : U64)
    (result : Integer64) (cursor : Usize) : Result Flow := do
  let (weight, time_denominator) ← assembly.time_weight receipt.method power stage
  let word ← assembly.reconstruction_word receipt mode phase component index stage
  let r ← scaled_word word inputs.fractional_bits
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue value =>
    let total_denominator ← denominator * time_denominator
    let divisible ← core.num.U64.is_multiple_of assembly.L total_denominator
    if divisible then
      let signed_weight ← numerator * weight
      let quotient ← assembly.L / total_denominator
      let converted ← lift (UScalar.hcast .I64 quotient)
      let coefficient ← signed_weight * converted
      let r1 ← assembly.signed_scale value coefficient
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | .Continue term =>
        let r2 ← arithmetic.Integer.add result term
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | .Continue accumulated =>
          let next ← cursor + 1#usize
          ok (.cont (accumulated, next))
        | .Break residual =>
          let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Integer64 (core.convert.FromSame arithmetic.Capacity) residual
          ok (.done refused)
      | .Break residual =>
        let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Integer64 (core.convert.FromSame arithmetic.Capacity) residual
        ok (.done refused)
    else ok (.done (.Err ()))
  | .Break residual =>
    let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Integer64 (core.convert.FromSame arithmetic.Capacity) residual
    ok (.done refused)

def contribution (receipt : Receipt) (inputs : assembly.Inputs)
    (mode phase component power depth index stage : Usize) (result : Integer64) (cursor : Usize) : Result Flow := do
  if component = 2#usize then
    accumulate receipt inputs mode phase component power index stage 1#i64 1#u64 result cursor
  else
    let descriptor ← if component = 0#usize then basis.poloidal_coefficient index depth
      else basis.transverse_coefficient index depth
    match descriptor with
    | none => ok (.done (.Err ()))
    | some c =>
      let denominator ← lift (core.convert.num.FromU64U16.from c.denominator)
      accumulate receipt inputs mode phase component power index stage c.numerator denominator result cursor

def body (count : Usize) (receipt : Receipt) (inputs : assembly.Inputs)
    (mode phase component power depth stages : Usize) (result : Integer64) (cursor : Usize) : Result Flow := do
  let limit ← count * stages
  if cursor < limit then
    let index ← cursor / stages
    let stage ← cursor % stages
    contribution receipt inputs mode phase component power depth index stage result cursor
  else ok (.done (.Ok result))

def run (count : Usize) (receipt : Receipt) (inputs : assembly.Inputs)
    (mode phase component power depth : Usize) (result : Integer64) (stages cursor : Usize) : Result Reply := do
  loop (fun (current, position) => body count receipt inputs mode phase component power depth stages current position)
    (result, cursor)

theorem poloidal_body (receipt : Receipt) (inputs : assembly.Inputs)
    (mode phase component power depth stages : Usize) (result : Integer64) (cursor : Usize) :
    assembly.reconstruct_loop0.body receipt inputs mode phase component power depth stages result cursor =
      body receipt.operator.order.poloidal receipt inputs mode phase component power depth stages result cursor := by
  rfl

theorem transverse_body (receipt : Receipt) (inputs : assembly.Inputs)
    (mode phase component power depth stages : Usize) (result : Integer64) (cursor : Usize) :
    assembly.reconstruct_loop1.body receipt inputs mode phase component power depth stages result cursor =
      body receipt.operator.order.transverse receipt inputs mode phase component power depth stages result cursor := by
  rfl

theorem height_body (receipt : Receipt) (inputs : assembly.Inputs)
    (mode phase component power depth stages : Usize) (result : Integer64) (cursor : Usize) :
    assembly.reconstruct_loop2.body receipt inputs mode phase component power depth stages result cursor =
      body 1#usize receipt inputs mode phase component power depth stages result cursor := by
  rfl

theorem poloidal_loop (receipt : Receipt) (inputs : assembly.Inputs)
    (mode phase component power depth : Usize) (result : Integer64) (stages cursor : Usize) :
    assembly.reconstruct_loop0 receipt inputs mode phase component power depth result stages cursor =
      run receipt.operator.order.poloidal receipt inputs mode phase component power depth result stages cursor := by
  rfl

theorem transverse_loop (receipt : Receipt) (inputs : assembly.Inputs)
    (mode phase component power depth : Usize) (result : Integer64) (stages cursor : Usize) :
    assembly.reconstruct_loop1 receipt inputs mode phase component power depth result stages cursor =
      run receipt.operator.order.transverse receipt inputs mode phase component power depth result stages cursor := by
  rfl

theorem height_loop (receipt : Receipt) (inputs : assembly.Inputs)
    (mode phase component power depth : Usize) (result : Integer64) (stages cursor : Usize) :
    assembly.reconstruct_loop2 receipt inputs mode phase component power depth result stages cursor =
      run 1#usize receipt inputs mode phase component power depth result stages cursor := by
  rfl

end
end Navier.FreeSurfaceResponseResidualSource.ReconstructionCalls
