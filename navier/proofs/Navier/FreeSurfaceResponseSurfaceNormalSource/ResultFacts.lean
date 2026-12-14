import Navier.FreeSurfaceResponseSurfaceNormalSource.Funs

/-! Successful emitted Try continuations expose their actual successful input
calls. Refusal and outer failure cannot supply an output witness.
-/

open Aeneas Aeneas.Std Result

namespace Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem bind_success {α β : Type} (first : Result α) (next : α → Result β)
    (output : β) (actual : (first >>= next) = ok output) :
    ∃ input, first = ok input ∧ next input = ok output := by
  cases first <;> simp_all

def checkedBind {α β E : Type} (first : Result (core.result.Result α E))
    (next : α → Result (core.result.Result β E)) : Result (core.result.Result β E) := do
  let returned ← first
  let branch ← core.result.Result.Insts.CoreOpsTry.branch returned
  match branch with
  | core.ops.control_flow.ControlFlow.Continue value => next value
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      β (core.convert.FromSame E) residual

theorem checked_success {α β E : Type} (first : Result (core.result.Result α E))
    (next : α → Result (core.result.Result β E)) (output : β)
    (actual : checkedBind first next = ok (.Ok output)) :
    ∃ input, first = ok (.Ok input) ∧ next input = ok (.Ok output) := by
  unfold checkedBind at actual
  obtain ⟨returned, called, tail⟩ := bind_success first _ _ actual
  cases returned with
  | Ok input =>
    exact ⟨input, called, by simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using tail⟩
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail

theorem ok_or_success {T E : Type} (value : Option T) (error : E) (output : T)
    (actual : NavierFreeSurfaceResponseSurfaceNormalSource.core.option.Option.ok_or value error =
      ok (.Ok output)) : value = some output := by
  cases value <;> simp_all [NavierFreeSurfaceResponseSurfaceNormalSource.core.option.Option.ok_or]

theorem map_err_success {T E F O : Type} (mapper : core.ops.function.FnOnce O E F)
    (value : core.result.Result T E) (closure : O) (output : T)
    (actual : NavierFreeSurfaceResponseSurfaceNormalSource.core.result.Result.map_err mapper value closure =
      ok (.Ok output)) : value = .Ok output := by
  cases value with
  | Ok value => simpa only [NavierFreeSurfaceResponseSurfaceNormalSource.core.result.Result.map_err,
      Result.ok.injEq, core.result.Result.Ok.injEq] using actual
  | Err error =>
    cases called : mapper.call_once closure error <;>
      simp [NavierFreeSurfaceResponseSurfaceNormalSource.core.result.Result.map_err, called] at actual

end Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
