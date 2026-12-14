import Navier.Analysis.ShearQuartic
import Navier.Analysis.ShearFixedWeight
import Navier.Analysis.ShearCrossover

/-!
#. Enclose the calibrated threshold without dividing by small gains

The signed polynomial is the proposed difference of the two quadratic
output numerators. Its Fourier derivation is replayed independently in Rust.
Both outputs have the same normalizer G₁ √G₂.
-/

namespace Navier.Shear.Nonlinear.Crossover

open Real Set Polynomial

set_option autoImplicit false

def mismatchPositive : List Term :=
  [⟨4, 0, 72, 1⟩, ⟨6, 0, 1467, 5⟩, ⟨9, 0, 17847, 308⟩, ⟨10, 0, 456, 5⟩,
   ⟨12, 0, 115614, 385⟩, ⟨15, 0, 2841, 1540⟩, ⟨16, 0, 228, 35⟩, ⟨18, 0, 123, 35⟩,
   ⟨20, 0, 3, 275⟩, ⟨25, 0, 3, 100⟩, ⟨26, 0, 3, 275⟩, ⟨31, 0, 3, 100⟩]

def mismatchNegative : List Term :=
  [⟨5, 0, 252, 1⟩, ⟨7, 0, 567, 5⟩, ⟨8, 0, 375, 14⟩, ⟨11, 0, 2406, 7⟩,
   ⟨13, 0, 573, 10⟩, ⟨14, 0, 30, 1⟩, ⟨19, 0, 123, 35⟩, ⟨23, 0, 6, 275⟩, ⟨28, 0, 3, 50⟩]

def gainPositive : List Term := [⟨8, 0, 36, 1⟩, ⟨10, 0, 39, 1⟩, ⟨16, 0, 2, 1⟩]
def gainNegative : List Term := [⟨9, 0, 72, 1⟩, ⟨13, 0, 4, 1⟩]

noncomputable section

def mismatch (t : ℝ) :=
  eval mismatchPositive (exp (-t)) t - eval mismatchNegative (exp (-t)) t

def secondGain (t : ℝ) :=
  eval gainPositive (exp (-t)) t - eval gainNegative (exp (-t)) t

/-- The second vertical roll costs twice its squared vertical component. -/
theorem second_gain_row (t : ℝ) :
    let x := exp (-t)
    secondGain t = (x^5)^2 + (6 * (x^4 - x^5))^2 + (2 * (x^5 - x^8))^2 / 2 := by
  norm_num [secondGain, gainPositive, gainNegative, eval, Term.eval]
  ring

def isolated (t : ℝ) := numerator t / G t ^ 2

def coupling (t : ℝ) := mismatch t / (G t * √(secondGain t))

variable {T : ℝ}

theorem mismatch_box (p : LinearPeak T) :
    mismatch T * 10^10 ∈ Icc (3110820658 : ℝ) 3110823054 := by
  exact_mod_cast p.enclose_difference mismatchPositive mismatchNegative 3110820658 3110823054
    (by decide) (by decide)

theorem second_gain_box (p : LinearPeak T) :
    secondGain T * 10^10 ∈ Icc (495948127 : ℝ) 495948210 := by
  exact_mod_cast p.enclose_difference gainPositive gainNegative 495948127 495948210
    (by decide) (by decide)

theorem moment_signs (p : LinearPeak T) : isolated T < 0 ∧ 0 < coupling T := by
  have hg : 0 < G T := by linarith only [p.height.1]
  have hb : 0 < secondGain T := by linarith only [(second_gain_box p).1]
  have hm : 0 < mismatch T := by linarith only [(mismatch_box p).1]
  exact ⟨div_neg_of_neg_of_pos (by linarith only [p.loss_box.1]) (by positivity),
    div_pos hm (by positivity)⟩

private theorem ratio_mono {a b x y : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hab : a ≤ b) (hxy : x ≤ y) : a / (a + y^2) ≤ b / (b + x^2) := by
  have hb := ha.trans_le hab
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul hab (pow_le_pow_left₀ hx.le hxy 2) (sq_nonneg x) hb.le]

theorem threshold_box (p : LinearPeak T) :
    threshold (isolated T) (coupling T) ∈
      Icc (7302860031 * 495948127 / (7302860031 * 495948127 + 3110823054^2) : ℝ)
        (7302992654 * 495948210 / (7302992654 * 495948210 + 3110820658^2)) := by
  let a := -numerator T * 10^10 * (secondGain T * 10^10)
  let x := mismatch T * 10^10
  obtain ⟨bl, bu⟩ := second_gain_box p
  obtain ⟨ml, mu⟩ := mismatch_box p
  have al : 7302860031 * 495948127 ≤ a :=
    mul_le_mul p.loss_box.1 bl (by norm_num) (by linarith only [p.loss_box.1])
  have au : a ≤ 7302992654 * 495948210 :=
    mul_le_mul p.loss_box.2 bu (by linarith only [bl]) (by norm_num)
  have eq : threshold (isolated T) (coupling T) = a / (a + x^2) := by
    have hg : 0 < G T := by linarith only [p.height.1]
    have hb : 0 < secondGain T := by linarith only [bl]
    unfold threshold isolated coupling a x
    rw [div_pow, mul_pow, Real.sq_sqrt hb.le]
    field_simp
    ring
  rw [eq]
  exact ⟨ratio_mono (by norm_num) (by linarith only [ml] : 0 < x) al mu,
    ratio_mono (by linarith only [al]) (by norm_num) au ml⟩

end
end Navier.Shear.Nonlinear.Crossover

/-- info: 'Navier.Shear.Nonlinear.Crossover.second_gain_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.second_gain_row

/-- info: 'Navier.Shear.Nonlinear.Crossover.moment_signs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.moment_signs

/-- info: 'Navier.Shear.Nonlinear.Crossover.threshold_box' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.threshold_box

/-- info: 'Navier.Shear.Nonlinear.Crossover.second_gain_box' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.second_gain_box
