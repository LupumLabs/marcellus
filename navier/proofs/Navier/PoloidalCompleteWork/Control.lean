import Navier.PoloidalCompleteWork.Meaning

/-! Inversion of actual extracted success. Inner refusal remains distinct from
outer extracted failure/divergence; no accepting branch is postulated. -/
namespace Navier.PoloidalCompleteWork.Control
open Aeneas Aeneas.Std Result
set_option autoImplicit false

theorem bind_success {α β : Type} (first : Result α) (next : α → Result β) (out : β)
    (actual : (do let value ← first; next value)=ok out) :
    ∃ value,first=ok value ∧ next value=ok out := by
  cases first with
  | fail error => cases actual
  | div => cases actual
  | ok value => exact ⟨value,rfl,actual⟩

theorem try_success {α β ε : Type} (first : Result (core.result.Result α ε))
    (next : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible ε) α →
      Result (core.result.Result β ε)) (out : β)
    (actual : (do
      let reply ← first
      let branch ← core.result.Result.Insts.CoreOpsTry.branch reply
      next branch)=ok (.Ok out))
    (refuses : ∀ error,next (.Break (.Err error))=ok (.Err error)) :
    ∃ value,first=ok (.Ok value) ∧ next (.Continue value)=ok (.Ok out) := by
  cases first with
  | fail error => cases actual
  | div => cases actual
  | ok reply =>
    cases reply with
    | Ok value => exact ⟨value,rfl,actual⟩
    | Err error =>
      change next (.Break (.Err error))=ok (.Ok out) at actual
      rw [refuses] at actual
      cases actual

end Navier.PoloidalCompleteWork.Control
