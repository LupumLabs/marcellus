import Navier.Analysis.ShearMoments
import Navier.HomPolyCapture.Meaning.StrictRatio

/-! #. Strict outward endpoints for the first sign change -/

namespace Navier.HomPolyCapture.Meaning.ShearCrossover

open Navier.Shear.Nonlinear Navier.Shear.Nonlinear.Crossover Set

set_option autoImplicit false

def lower : StrictRatio :=
  ⟨272338, 10^6, 7302860031 * 495948127, 7302860031 * 495948127 + 3110823054^2⟩

def upper : StrictRatio :=
  ⟨7302992654 * 495948210, 7302992654 * 495948210 + 3110820658^2, 272342, 10^6⟩

private theorem fits : lower.Fits ∧ upper.Fits := by
  unfold StrictRatio.Fits
  repeat' first | rfl | constructor

theorem margins : lower.Accepted ∧ upper.Accepted := by
  rw [lower.accepted_iff fits.1, upper.accepted_iff fits.2]
  decide

variable {T : ℝ}

theorem bracket (p : LinearPeak T) :
    threshold (isolated T) (coupling T) ∈ Ioo (0.272338 : ℝ) 0.272342 := by
  obtain ⟨lo, hi⟩ := threshold_box p
  refine ⟨lt_of_lt_of_le ?_ lo, lt_of_le_of_lt hi ?_⟩
  · convert lower.bound fits.1 margins.1 (by decide) rfl using 1 <;> first | rfl | norm_num [lower]
  · convert upper.bound fits.2 margins.2 (by decide) rfl using 1 <;> first | rfl | norm_num [upper]

/-- Opposite quartic signs with the same isolated linear winner. -/
theorem reversal (p : LinearPeak T) :
    kappa (isolated T) (coupling T) (1/5) < 0 ∧ 0 < kappa (isolated T) (coupling T) (1/2) := by
  obtain ⟨lo, hi⟩ := bracket p
  have neg := (moment_signs p).1
  exact ⟨(fixed_sign neg (by norm_num)).1.mpr (by linarith only [lo]),
    (fixed_sign neg (by norm_num)).2.2.mpr (by linarith only [hi])⟩

end Navier.HomPolyCapture.Meaning.ShearCrossover

/-- info: 'Navier.HomPolyCapture.Meaning.ShearCrossover.margins' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearCrossover.margins

/-- info: 'Navier.HomPolyCapture.Meaning.ShearCrossover.bracket' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearCrossover.bracket

/-- info: 'Navier.HomPolyCapture.Meaning.ShearCrossover.reversal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearCrossover.reversal
