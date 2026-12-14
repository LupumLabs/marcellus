import Navier.FreeSurfaceGeometrySource.Arithmetic

/-! Inversion of the extractor's actual `Result`/`Try` lowering. These lemmas
only expose successful calls already present in an emitted function body. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true

namespace Navier.FreeSurfaceGeometrySource.Flow

open free_surface.geometry

theorem bind_success {α β : Type} {operation : Result α} {next : α → Result β}
    {returned : β} (called : (do let value ← operation; next value) = ok returned) :
    ∃ value, operation = ok value ∧ next value = ok returned := by
  cases operation with
  | fail error => simp at called
  | div => simp at called
  | ok value => exact ⟨value, rfl, by simpa using called⟩

theorem try_success {α β : Type}
    {operation : Result (core.result.Result α fixed.Capacity)}
    {next : α → Result (core.result.Result β fixed.Capacity)} {returned : β}
    (called : (do
      let result ← operation
      let branch ← core.result.Result.Insts.CoreOpsTry.branch result
      match branch with
      | core.ops.control_flow.ControlFlow.Continue value => next value
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          β (core.convert.FromSame fixed.Capacity) residual) = ok (.Ok returned)) :
    ∃ value, operation = ok (.Ok value) ∧ next value = ok (.Ok returned) := by
  cases operation with
  | fail error => simp at called
  | div => simp at called
  | ok result =>
    cases result with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
    | Ok value =>
      exact ⟨value, rfl, by simpa [core.result.Result.Insts.CoreOpsTry.branch] using called⟩

theorem checked_success {α : Type} {operation : Option α} {returned : α}
    (called : fixed.checked operation = ok (.Ok returned)) : operation = some returned := by
  cases operation with
  | none => simp [fixed.checked] at called
  | some value =>
    simp only [fixed.checked, Result.ok.injEq, core.result.Result.Ok.injEq] at called
    exact congrArg some called

theorem continued {α β : Type}
    {operation : Result (core.result.Result α fixed.Capacity)}
    {next : core.result.Result α fixed.Capacity →
      Result (core.result.Result β fixed.Capacity)} {returned : β}
    (called : (do let result ← operation; next result) = ok (.Ok returned))
    (error : ∀ failure, next (.Err failure) = ok (.Err failure)) :
    ∃ value, operation = ok (.Ok value) ∧ next (.Ok value) = ok (.Ok returned) := by
  obtain ⟨result, operationCall, tail⟩ := bind_success called
  cases result with
  | Err failure => rw [error failure] at tail; cases tail
  | Ok value => exact ⟨value, operationCall, tail⟩

theorem result_continued {α β ε δ : Type}
    {operation : Result (core.result.Result α ε)}
    {next : core.result.Result α ε → Result (core.result.Result β δ)} {returned : β}
    (called : (do let result ← operation; next result) = ok (.Ok returned))
    (error : ∀ failure, ∃ refusal, next (.Err failure) = ok (.Err refusal)) :
    ∃ value, operation = ok (.Ok value) ∧ next (.Ok value) = ok (.Ok returned) := by
  obtain ⟨result, operationCall, tail⟩ := bind_success called
  cases result with
  | Err failure =>
    obtain ⟨refusal, refusalCall⟩ := error failure
    rw [refusalCall] at tail
    cases tail
  | Ok value => exact ⟨value, operationCall, tail⟩

theorem state_continued {α β ε δ σ : Type}
    {operation : Result (core.result.Result α ε)}
    {next : core.result.Result α ε → Result (core.result.Result β δ × σ)}
    {returned : β} {state : σ}
    (called : (do let result ← operation; next result) = ok (.Ok returned, state))
    (error : ∀ failure, ∃ refusal refusedState, next (.Err failure) = ok (.Err refusal, refusedState)) :
    ∃ value, operation = ok (.Ok value) ∧ next (.Ok value) = ok (.Ok returned, state) := by
  obtain ⟨result, operationCall, tail⟩ := bind_success called
  cases result with
  | Err failure =>
    obtain ⟨refusal, refusedState, refusalCall⟩ := error failure
    rw [refusalCall] at tail
    cases tail
  | Ok value => exact ⟨value, operationCall, tail⟩

theorem action_continued {α β ε δ σ : Type}
    {operation : Result (core.result.Result α ε × σ)}
    {next : (core.result.Result α ε × σ) → Result (core.result.Result β δ × σ)}
    {returned : β} {state : σ}
    (called : (do let result ← operation; next result) = ok (.Ok returned, state))
    (error : ∀ failure priorState, ∃ refusal refusedState,
      next (.Err failure, priorState) = ok (.Err refusal, refusedState)) :
    ∃ value newState, operation = ok (.Ok value, newState) ∧
      next (.Ok value, newState) = ok (.Ok returned, state) := by
  obtain ⟨result, operationCall, tail⟩ := bind_success called
  rcases result with ⟨result, newState⟩
  cases result with
  | Err failure =>
    obtain ⟨refusal, refusedState, refusalCall⟩ := error failure newState
    rw [refusalCall] at tail
    cases tail
  | Ok value => exact ⟨value, newState, operationCall, tail⟩

theorem action_continued_into {α β ε δ σ τ : Type}
    {operation : Result (core.result.Result α ε × σ)}
    {next : (core.result.Result α ε × σ) → Result (core.result.Result β δ × τ)}
    {returned : β} {state : τ}
    (called : (do let result ← operation; next result) = ok (.Ok returned, state))
    (error : ∀ failure priorState, ∃ refusal refusedState,
      next (.Err failure, priorState) = ok (.Err refusal, refusedState)) :
    ∃ value newState, operation = ok (.Ok value, newState) ∧
      next (.Ok value, newState) = ok (.Ok returned, state) := by
  obtain ⟨result, operationCall, tail⟩ := bind_success called
  rcases result with ⟨result, newState⟩
  cases result with
  | Err failure =>
    obtain ⟨refusal, refusedState, refusalCall⟩ := error failure newState
    rw [refusalCall] at tail
    cases tail
  | Ok value => exact ⟨value, newState, operationCall, tail⟩

theorem result_cases {α β ε : Type}
    {operation : Result (core.result.Result α ε)}
    {next : core.result.Result α ε → Result β} {returned : β} {post : Prop}
    (called : (do let result ← operation; next result) = ok returned)
    (error : ∀ failure, operation = ok (.Err failure) → next (.Err failure) = ok returned → post)
    (success : ∀ value, operation = ok (.Ok value) → next (.Ok value) = ok returned → post) : post := by
  obtain ⟨result, operationCall, tail⟩ := bind_success called
  cases result with
  | Err failure => exact error failure operationCall tail
  | Ok value => exact success value operationCall tail

end Navier.FreeSurfaceGeometrySource.Flow
