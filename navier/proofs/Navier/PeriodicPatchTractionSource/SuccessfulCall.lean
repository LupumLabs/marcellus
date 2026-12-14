import Navier.PeriodicPatchTractionSource.SharedArithmetic

/-! A successful Rust Result bind exposes the exact successful callee and its
continuation. This is the emitted Try/from_residual control flow, including
unchanged error propagation; it assumes no success relation for a primitive. -/

open Aeneas Aeneas.Std Result WP NavierPeriodicPatchTractionSource

namespace Navier.PeriodicPatchTractionSource.SuccessfulCall

set_option autoImplicit false
set_option warningAsError true

abbrev PatchError := SharedArithmetic.Error

def rustThen {T U : Type} (call : Result (core.result.Result T PatchError))
    (next : T → Result (core.result.Result U PatchError)) : Result (core.result.Result U PatchError) := do
  let returned ← call
  let flow ← core.result.Result.Insts.CoreOpsTry.branch returned
  match flow with
  | .Continue value => next value
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      U (core.convert.FromSame PatchError) residual

theorem rustThen_eq {T U : Type} (call : Result (core.result.Result T PatchError))
    (next : T → Result (core.result.Result U PatchError)) :
    rustThen call next = (do
      let returned ← call
      match returned with
      | .Ok value => next value
      | .Err error => ok (.Err error)) := by
  cases call with
  | fail error => rfl
  | div => rfl
  | ok returned => cases returned <;> rfl

theorem successful {T U : Type} (call : Result (core.result.Result T PatchError))
    (next : T → Result (core.result.Result U PatchError)) (output : U)
    (actual : rustThen call next = ok (.Ok output)) :
    ∃ value, call = ok (.Ok value) ∧ next value = ok (.Ok output) := by
  rw [rustThen_eq] at actual
  obtain ⟨returned,called,rest⟩ := SharedArithmetic.bind_success _ _ _ actual
  cases returned with
  | Err error => cases rest
  | Ok value => exact ⟨value,called,rest⟩

end Navier.PeriodicPatchTractionSource.SuccessfulCall
