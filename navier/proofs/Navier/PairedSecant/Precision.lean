import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! The exact five-bit corner budget under the report's analytic premises. -/

namespace Navier.PairedSecant.Precision

/-- Widths divisible by eight meet the strict budget starting at the stated onset. -/
theorem first_corner_width {width : ℕ} (multiple : width % 8 = 0) :
    5929739223040000 < 961 * width ↔ 6170384207120 ≤ width := by omega

/-- The three inputs are normalized errors and the corrector, each oriented by
the sign of the nonzero corner parameter. -/
theorem rounded_corner_pos {width : ℕ} (onset : 6170384207120 ≤ width)
    {time corrector exactError roundedError : ℝ} (time_ge : 3 / 8 ≤ time)
    (margin : time / 1200 ≤ corrector) (unrounded : |exactError - corrector| ≤ 94 / Real.sqrt width)
    (rounding : |roundedError - exactError| ≤ 3 * time / 4096) : 0 < roundedError := by
  have width_ge : (6170384207120 : ℝ) ≤ width := by exact_mod_cast onset
  have width_pos : (0 : ℝ) < width := by linarith
  have sqrt_pos := Real.sqrt_pos.2 width_pos
  have sqrt_sq := Real.sq_sqrt width_pos.le
  have sqrt_gt : (94 / ((3 / 8) * (31 / 307200)) : ℝ) < Real.sqrt width := by
    by_contra! le
    have upper := sq_le_sq' (by linarith [sqrt_pos]) le
    nlinarith only [width_ge, sqrt_sq, upper]
  have budget : 94 / Real.sqrt width < (3 / 8) * (31 / 307200) := by
    rw [div_lt_iff₀ sqrt_pos]
    linarith only [sqrt_gt]
  have lowerExact := (abs_le.mp unrounded).1
  have lowerRounded := (abs_le.mp rounding).1
  linarith only [margin, time_ge, lowerExact, lowerRounded, budget]

end Navier.PairedSecant.Precision

/-- info: 'Navier.PairedSecant.Precision.rounded_corner_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.Precision.rounded_corner_pos
