import Max.BackwardEuler.GuardFaceEulerWordCaptureTrace
import Max.BackwardEuler.GuardFaceEulerWordCaptureRead

/-! # The exact guard-face flow bound for a Rust-admitted implicit Euler word

The success premise is the captured public verifier on the submitted borrowed
word. Its per-step tests determine the implicit Euler product in slice order,
and its terminal test supplies the read estimate transferred to the exact flow.
-/

namespace Max.GuardFaceEulerWordCapture

open Aeneas Aeneas.Std Result
open MaxGuardFaceEulerWordSource MaxGuardFaceEulerWordSource.guard_face_euler_word
open Max.SwitchedQuadraticReadCapture (bind_ok_iff)
open Max.RemeshingQuadraticEnvelope (eval run)
open Max.RemeshingQuadraticEnvelope.GuardFaceControls (model)
open Max.LossRelative (wordMap)
open Max.GuardFaceEuler (eulerStep)
open scoped NNReal

set_option autoImplicit false

/-- The profile checks and the traversal of all submitted steps, followed by
the native terminal comparison on the same endpoints. -/
structure CheckedWord (w : Word) : Prop where
  length_le : w.steps.val.length ≤ 64
  initial_positive : 0 < w.initial.denominator.val
  max_duration_positive : 0 < w.max_duration.denominator.val
  read_multiplier_positive : 0 < w.read_multiplier.denominator.val
  replay : ∃ terminal, EulerTrace w.max_duration w.initial w.steps.val terminal ∧
    check_read w.initial terminal w.read_multiplier = ok (.Ok ())

private theorem verified {w : Word} {out : Admitted} (h : verify w = ok (.Ok out)) :
    out.word = w ∧ CheckedWord w := by
  unfold verify at h
  obtain ⟨lengthBound, h⟩ := passed_guard h
  obtain ⟨initialDen, h⟩ := passed_guard h
  obtain ⟨durationDen, h⟩ := passed_guard h
  obtain ⟨readDen, h⟩ := passed_guard h
  obtain ⟨r, steps, h⟩ := bind_ok_iff.mp h
  cases r with
  | Err _ => cases h
  | Ok terminal =>
    obtain ⟨result, read, h⟩ := bind_ok_iff.mp h
    cases result with
    | Err _ => cases h
    | Ok _ =>
      cases h
      have hx := positive_u32 initialDen
      have hδ := positive_u32 durationDen
      refine ⟨rfl, ⟨?_, hx, hδ, positive_u32 readDen, terminal, trace_of_replay hδ hx steps, read⟩⟩
      simpa [UScalar.le_equiv, MAX_STEPS] using le_of_not_gt lengthBound

theorem checked_of_verify {w : Word} {out : Admitted} (h : verify w = ok (.Ok out)) :
    CheckedWord w := (verified h).2

/-- The admitted accessor returns the very word given to the public verifier. -/
theorem word_of_verify {w : Word} {out : Admitted} (h : verify w = ok (.Ok out)) :
    Admitted.impl.word out = ok w := congrArg ok (verified h).1

/-- Exact-flow read transfer at the submitted initial state with the submitted
chronological modes, durations, duration cap, and read multiplier. -/
theorem exact_read_le_of_verify {w : Word} {out : Admitted} (h : verify w = ok (.Ok out)) :
    let x := (decodeState w.initial).ofLp
    let ε := 2 * (decodeRatio w.max_duration : ℝ)
    let b := (decodeRatio w.read_multiplier : ℝ)
    let y := run model.apply (decodeWord w) x
    |model.read y - model.read x| ≤ (b + ε) * (Real.sqrt (1 + ε ^ 2) + ε) *
      Real.sqrt (eval model.gram x - eval model.gram y) := by
  have checked := checked_of_verify h
  obtain ⟨terminal, trace, read⟩ := checked.replay
  have bound := (terminal_checked checked.initial_positive (trace.terminal_positive checked.initial_positive)
    checked.read_multiplier_positive read).2
  rw [trace.terminal_eq] at bound
  exact GuardFaceEuler.exact_read_le_of_euler_read_le (decodeRatio w.max_duration) (decodeWord w)
    trace.duration_bound (decodeState w.initial) (decodeRatio w.read_multiplier).coe_nonneg bound

/-- info: 'Max.GuardFaceEulerWordCapture.exact_read_le_of_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_read_le_of_verify

end Max.GuardFaceEulerWordCapture
