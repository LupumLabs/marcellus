import Navier.PoloidalCompleteWork.Control

/-! Composition of the emitted Rust `?` branches. A refusal is preserved and
only the successful branch supplies arithmetic facts to its continuation. -/
namespace Navier.PoloidalCompleteWork.Steps
open Aeneas Aeneas.Std Result WP
open Meaning
set_option autoImplicit false

theorem try_spec {α β : Type} (first : Result (core.result.Result α Refusal))
    (next : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Refusal) α →
      Result (core.result.Result β Refusal)) (P : α → Prop) (Q : β → Prop)
    (first_post : first ⦃ reply => ReplyMeaning P reply ⦄)
    (refuses : ∀ error,next (.Break (.Err error))=ok (.Err error))
    (continues : ∀ value,P value → next (.Continue value) ⦃ reply => ReplyMeaning Q reply ⦄) :
    (do
      let reply ← first
      let branch ← core.result.Result.Insts.CoreOpsTry.branch reply
      next branch) ⦃ reply => ReplyMeaning Q reply ⦄ := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists first_post
  rw [called,bind_tc_ok]
  cases reply with
  | Ok value =>
    simpa only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
      using continues value meaning
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,refuses,spec_ok,ReplyMeaning]

end Navier.PoloidalCompleteWork.Steps
