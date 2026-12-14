import Max.Generated.GuardFaceEulerWordSource
import Max.BackwardEuler.GuardFaceEulerWordCaptureNative
import Max.BackwardEuler.GuardFaceEulerWordCaptureAlgebra

/-! # Decoding the borrowed guard-face Euler trace -/

namespace Max.GuardFaceEulerWordCapture

open Aeneas Aeneas.Std Result
open MaxGuardFaceEulerWordSource MaxGuardFaceEulerWordSource.guard_face_euler_word
open scoped NNReal

set_option autoImplicit false

def modeValue : guard_face_envelope_replay.Mode → Fin 2
  | .First => 0
  | .Second => 1

noncomputable def decodeState (s : State) : GuardFaceEuler.State :=
  stateValue (numerator s.numerators) s.denominator.val

noncomputable def decodeRatio (r : Ratio) : ℝ≥0 :=
  ratioValue r.numerator.val r.denominator.val

theorem decodeState_apply (s : State) (i : Fin 3) :
    (decodeState s).ofLp i = (((numerator s.numerators i : ℚ) / s.denominator.val : ℚ) : ℝ) := by
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  rfl

theorem decodeRatio_coe (r : Ratio) :
    (decodeRatio r : ℝ) = (((r.numerator.val : ℚ) / r.denominator.val : ℚ) : ℝ) := by
  simp only [Rat.cast_div, Rat.cast_natCast]
  rfl

noncomputable def decodeStep (s : Step) : GuardFaceEuler.Block :=
  (modeValue s.mode, decodeRatio s.duration)

/-- The borrowed slice is read in its submitted chronological order. -/
noncomputable def decodeWord (w : Word) : List GuardFaceEuler.Block :=
  w.steps.val.map decodeStep

end Max.GuardFaceEulerWordCapture
