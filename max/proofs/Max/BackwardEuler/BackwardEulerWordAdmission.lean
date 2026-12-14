import Max.BackwardEuler.BackwardEulerWordCaptureReplay

/-! # Squared-read caps at the terminal state of a Rust-admitted backward Euler word

The verifier checks shapes, denominators and the rational equations along the
submitted sequence. The PSD and exact-flow cap hypotheses refer to the matrices
decoded from those same packed numerators and headers.
-/

namespace Max.BackwardEulerWordCapture

open Aeneas Aeneas.Std Result
open MaxBackwardEulerWordSource.euler_word
open Max.GuardFaceEulerWordCapture (passed_guard positive_u32)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff usize_mul_of_ok)
open Max.LossRelative (exactFlow exactScheduleWord implicitEuler wordMap)
open Max.RemeshingProjectionPowers (drop)
open scoped InnerProductSpace NNReal

set_option autoImplicit false

/-- Public success binds both fields of the admission to the submitted word
and certifies all its consecutive Euler equations. -/
structure CheckedWord (w : Word) (out : Admitted) : Prop where
  word : out.word = w
  dimension_positive : 0 < dimension w
  dimension_le : dimension w ≤ 32
  steps_le : w.steps.val.length ≤ 64
  generator_shape : w.generators.val.length = w.steps.val.length * (dimension w * dimension w)
  endpoint_shape : w.endpoints.val.length = w.steps.val.length * dimension w
  initial_positive : 0 < w.initial.denominator.val
  terminal : out.terminal = stateAt w w.steps.val.length
  trace : EulerTrace (dimension w) w.initial (submittedSteps w) out.terminal

theorem checked_of_verify {w : Word} {out : Admitted} (h : verify w = ok (.Ok out)) :
    CheckedWord w out := by
  unfold verify at h
  obtain ⟨nonempty, h⟩ := passed_guard h
  obtain ⟨dimBound, h⟩ := passed_guard h
  obtain ⟨stepBound, h⟩ := passed_guard h
  obtain ⟨denominator, h⟩ := passed_guard h
  simp only [bind_ok_iff] at h
  obtain ⟨width, widthRun, generatorSize, generatorsRun, h⟩ := h
  obtain ⟨generatorGuard, h⟩ := passed_guard h
  obtain ⟨endpointSize, endpointsRun, h⟩ := bind_ok_iff.mp h
  obtain ⟨endpointGuard, h⟩ := passed_guard h
  obtain ⟨r, replay, h⟩ := bind_ok_iff.mp h
  cases r with
  | Err _ => cases h
  | Ok _ =>
    obtain ⟨terminal, last, h⟩ := bind_ok_iff.mp h
    cases h
    have gEq : w.generators.val.length = generatorSize.val := by simpa using generatorGuard
    have eEq : w.endpoints.val.length = endpointSize.val := by simpa using endpointGuard
    have widthValue : width.val = dimension w * dimension w := usize_mul_of_ok widthRun
    have generators := gEq.trans (usize_mul_of_ok generatorsRun)
    rw [widthValue] at generators
    have endpoints := eEq.trans (usize_mul_of_ok endpointsRun)
    have positive := positive_u32 denominator
    have endState := state_after_of_ok rfl last
    have bound : dimension w ≤ 32 := by
      simpa [UScalar.le_equiv, MAX_DIMENSION] using le_of_not_gt dimBound
    refine ⟨rfl, Nat.pos_of_ne_zero (fun zero => nonempty (UScalar.eq_of_val_eq zero)), bound, ?_,
      generators, endpoints, positive, endState, ?_⟩
    · simpa [UScalar.le_equiv, MAX_STEPS] using le_of_not_gt stepBound
    · rw [endState]
      exact trace_of_replay rfl bound widthValue generators endpoints positive replay

theorem word_of_verify {w : Word} {out : Admitted} (h : verify w = ok (.Ok out)) :
    Admitted.impl.word out = ok w := congrArg ok (checked_of_verify h).word

/-- The public terminal accessor returns the last submitted endpoint, or the
submitted initial state when the word is empty. -/
theorem terminal_of_verify {w : Word} {out : Admitted} (h : verify w = ok (.Ok out)) :
    Admitted.impl.terminal out = ok (((submittedSteps w).map Step.next).getLast?.getD w.initial) :=
  congrArg ok (checked_of_verify h).trace.terminal_eq_last

/-- For the submitted PSD matrices, a certified squared-read cap at the
submitted initial state for every exact duration of the same ordered matrices
holds at the admitted endpoint with exactly the same constant `c`. -/
theorem read_sq_le_of_verify {w : Word} {out : Admitted} (h : verify w = ok (.Ok out))
    (psd : ∀ L ∈ (decodeWord w).map Prod.fst, L.PosSemidef)
    (g : Coordinates (dimension w)) {c : ℝ} (hc : 0 ≤ c)
    (exactCap : ∀ u : List (LossMatrix (dimension w) × ℝ≥0),
      u.map Prod.fst = (decodeWord w).map Prod.fst →
      let x := decodeState (dimension w) w.initial
      let A := wordMap (fun k : LossMatrix (dimension w) × ℝ≥0 => exactFlow k.1 k.2) u
      ⟪g, A x - x⟫_ℝ ^ 2 ≤ c * drop A x) :
    let x := decodeState (dimension w) w.initial
    let y := decodeState (dimension w) out.terminal
    ⟪g, y - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
  dsimp only
  rw [(checked_of_verify h).trace.terminal_eq psd]
  exact word_read_sq_le (decodeWord w) psd g (decodeState _ w.initial) hc exactCap

/-- Successful Rust verification checks the submitted replay equations. The
caller supplies per-step convex-hull membership and a read cap for every exact
schedule in the closed windows. With PSD generators the same cap holds at the
admitted terminal state. -/
theorem read_sq_le_of_verify_bounded {w : Word} {out : Admitted} (h : verify w = ok (.Ok out))
    (psd : ∀ L ∈ (decodeWord w).map Prod.fst, L.PosSemidef)
    (g : Coordinates (dimension w)) {c : ℝ} (hc : 0 ≤ c)
    (H : Fin (decodeWord w).length → ℝ≥0)
    (stepMem : ∀ i : Fin (decodeWord w).length,
      let k := (decodeWord w).get i
      implicitEuler k.1 k.2 ∈ convexHull ℝ (exactFlow k.1 '' Set.Iic (H i)))
    (exactCap : ∀ t : (i : Fin (decodeWord w).length) → Set.Iic (H i),
      let x := decodeState (dimension w) w.initial
      let A := wordMap (fun k : LossMatrix (dimension w) × ℝ≥0 => exactFlow k.1 k.2)
        (exactScheduleWord (decodeWord w) fun i => (t i).1)
      ⟪g, A x - x⟫_ℝ ^ 2 ≤ c * drop A x) :
    let x := decodeState (dimension w) w.initial
    let y := decodeState (dimension w) out.terminal
    ⟪g, y - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
  dsimp only
  rw [(checked_of_verify h).trace.terminal_eq psd]
  exact LossRelative.implicitEuler_word_read_sq_le_of_bounded_exactCap id g
    (decodeState _ w.initial) hc (decodeWord w) H stepMem exactCap

/-- info: 'Max.BackwardEulerWordCapture.checked_of_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checked_of_verify

/-- info: 'Max.BackwardEulerWordCapture.read_sq_le_of_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms read_sq_le_of_verify

/-- info: 'Max.BackwardEulerWordCapture.read_sq_le_of_verify_bounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms read_sq_le_of_verify_bounded

end Max.BackwardEulerWordCapture
