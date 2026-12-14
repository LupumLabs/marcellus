import Max.BackwardEuler.BackwardEulerCapTransfer
import Max.BackwardEuler.GuardFaceEuler

/-! # The checked guard-face cap for every backward Euler word -/

namespace Max.GuardFaceEuler

open Max.LossRelative
open Max.RemeshingProjectionPowers (drop)
open Max.RemeshingQuadraticEnvelope.GuardFaceControls (model read_sq_le)
open scoped InnerProductSpace

set_option autoImplicit false

/-- The existing guard-face certificate supplies a squared-read cap of one for
all backward Euler words of both guard-face modes at arbitrary nonnegative durations. -/
theorem euler_read_sq_le (w : List Block) (x : State) :
    (model.read (wordMap eulerStep w x).ofLp - model.read x.ofLp) ^ 2 ≤
      drop (wordMap eulerStep w) x := by
  have input (u : List Block) :
      ⟪observable, wordMap exactStep u x - x⟫_ℝ ^ 2 ≤ 1 * drop (wordMap exactStep u) x := by
    have exactCap := read_sq_le u x.ofLp
    rw [← exact_word_apply u x, read_eq_inner, read_eq_inner, energy_eq_norm_sq, energy_eq_norm_sq]
      at exactCap
    simpa only [inner_sub_right, drop, one_mul] using exactCap
  have cap := implicitEuler_word_read_sq_le_of_exactCap lossMatrix lossMatrix_psd
    observable x zero_le_one w (fun u _ => input u)
  change ⟪observable, wordMap eulerStep w x - x⟫_ℝ ^ 2 ≤ 1 * drop (wordMap eulerStep w) x at cap
  simpa only [read_eq_inner, inner_sub_right, one_mul] using cap

/-- info: 'Max.GuardFaceEuler.euler_read_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms euler_read_sq_le

end Max.GuardFaceEuler
