import Navier.Analysis.ShearPolarization
import Navier.HomPolyCapture.Meaning.StrictRatio

/-! # Enclosures for the two second displacements in the transverse model -/

namespace Navier.HomPolyCapture.Meaning.ShearPolarization

open Navier.Shear.Nonlinear Navier.Shear.Nonlinear.Crossover Set

set_option autoImplicit false

def lossLo : StrictRatio := ⟨11401, 10^6, 280443 * 10^10, 495948210^2⟩
def lossHi : StrictRatio := ⟨280533 * 10^10, 495948127^2, 11406, 10^6⟩
def mixedLo : StrictRatio := ⟨136022, 10^5, 1591557974 * 10^10, 23592606130 * 495948210⟩
def mixedHi : StrictRatio := ⟨1591576834 * 10^10, 23592606129 * 495948127, 136024, 10^5⟩

private theorem fits : lossLo.Fits ∧ lossHi.Fits ∧ mixedLo.Fits ∧ mixedHi.Fits := by
  unfold StrictRatio.Fits
  repeat' first | rfl | constructor

theorem margins : lossLo.Accepted ∧ lossHi.Accepted ∧ mixedLo.Accepted ∧ mixedHi.Accepted := by
  rw [lossLo.accepted_iff fits.1, lossHi.accepted_iff fits.2.1,
    mixedLo.accepted_iff fits.2.2.1, mixedHi.accepted_iff fits.2.2.2]
  decide

private theorem ratio {x y lo hi a b : ℝ} {l u : StrictRatio}
    (hx : x * 10^10 ∈ Icc a b) (hy : y * 10^20 ∈ Icc (u.den : ℝ) l.scale)
    (la : (l.units : ℝ) = a * 10^10) (ub : (u.num : ℝ) = b * 10^10)
    (hl : lo = (l.num : ℝ) / l.den) (hu : hi = (u.units : ℝ) / u.scale)
    (fl : l.Fits) (fu : u.Fits) (al : l.Accepted) (au : u.Accepted)
    (sl : 0 < l.scale) (su : 0 < u.scale) : x / y ∈ Ioo lo hi := by
  have low := l.bound fl al sl hl
  have high := u.bound fu au su rfl
  have pos : (0 : ℝ) < l.scale := by positivity
  have dp : (0 : ℝ) < u.den := by
    exact_mod_cast (show 0 < u.den from Nat.pos_of_ne_zero fun hz => by
      have := (u.accepted_iff fu).mp au
      simp [hz] at this)
  have yp : 0 < y := by linarith only [dp, hy.1]
  have lp : 0 ≤ lo := by rw [hl]; positivity
  have up : 0 ≤ hi := by rw [hu]; positivity
  rw [← hu, div_lt_iff₀ dp] at high
  rw [lt_div_iff₀ pos] at low
  rw [mem_Ioo, lt_div_iff₀ yp, div_lt_iff₀ yp]
  exact ⟨by linarith only [low, la, hx.1, mul_le_mul_of_nonneg_left hy.2 lp],
    by linarith only [high, ub, hx.2, mul_le_mul_of_nonneg_left hy.1 up]⟩

variable {T : ℝ}

theorem moments (p : LinearPeak T) :
    -secondIsolated T ∈ Ioo (0.011401 : ℝ) 0.011406 ∧
    mixedMoment T ∈ Ioo (1.36022 : ℝ) 1.36024 := by
  obtain ⟨bl, bu⟩ := second_gain_box p
  have bp : 0 ≤ secondGain T * 10^10 := by linarith only [bl]
  have gl : 23592606129 ≤ G T * 10^10 := by linarith only [p.height.1]
  have gu : G T * 10^10 ≤ 23592606130 := by linarith only [p.height.2]
  rw [secondIsolated, ← neg_div, mixedMoment]
  constructor
  · refine ratio (second_loss_box p) ?_ ?_ ?_ ?_ ?_ fits.1 fits.2.1 margins.1 margins.2.1
      (by decide) (by decide)
    · norm_num [lossLo, lossHi]
      constructor <;> linarith only [pow_le_pow_left₀ (by norm_num) bl 2, pow_le_pow_left₀ bp bu 2]
    all_goals norm_num [lossLo, lossHi]
  · refine ratio (mixed_numerator_box p) ?_ ?_ ?_ ?_ ?_ fits.2.2.1 fits.2.2.2
      margins.2.2.1 margins.2.2.2 (by decide) (by decide)
    · norm_num [mixedLo, mixedHi]
      constructor <;> linarith only [mul_le_mul gl bl (by norm_num) (by linarith only [gl]),
        mul_le_mul gu bu bp (by norm_num)]
    all_goals norm_num [mixedLo, mixedHi]

/-- These intervals bound coefficients of the specified score. Applying
them to a physical transition requires the corresponding remainder law. -/
theorem displacements (p : LinearPeak T) :
    mixingSlope T ∈ Ioo (1.38302 : ℝ) 1.38306 ∧
    mixingSlope T + secondIsolated T / 4 ∈ Ioo (1.38017 : ℝ) 1.38021 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := moments p
  unfold mixingSlope
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end Navier.HomPolyCapture.Meaning.ShearPolarization

/-- info: 'Navier.HomPolyCapture.Meaning.ShearPolarization.margins' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearPolarization.margins

/-- info: 'Navier.HomPolyCapture.Meaning.ShearPolarization.moments' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearPolarization.moments

/-- info: 'Navier.HomPolyCapture.Meaning.ShearPolarization.displacements' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearPolarization.displacements
