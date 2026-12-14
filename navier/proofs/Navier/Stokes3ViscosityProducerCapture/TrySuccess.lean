import Navier.Stokes3ViscosityProducerCapture.Successful

/-! A successful lowered Rust question-mark expression reaches its success continuation. -/

open Aeneas Aeneas.Std Result

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false

/-- The error conversion may fail, but an error residual cannot produce an Ok payload. -/
theorem try_successful {A B E F : Type} (convert : core.convert.From F E)
    (input : core.result.Result A E) (next : A → Result (core.result.Result B F)) (out : B)
    (called : (do
      let flow ← core.result.Result.Insts.CoreOpsTry.branch input
      match flow with
      | .Continue value => next value
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual B convert residual) = ok (.Ok out)) :
    ∃ value, input = .Ok value ∧ next value = ok (.Ok out) := by
  cases input with
  | Ok value =>
      refine ⟨value, rfl, ?_⟩
      simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using called
  | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
      cases h : convert.from error <;> simp only [h, bind_tc_ok, bind_tc_fail, bind_tc_div] at called <;> cases called

end Navier.Stokes3ViscosityProducerCapture
