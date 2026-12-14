import Navier.FreeSurfaceResponseVerticalEnstrophy.DepthGram
import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.Evaluation

/-! The returned representation uses a shared binary exponent and the odd
part of the Gram denominator. These algebraic steps normalize it to the
original-word energy formula after the source arithmetic has been valuated. -/

open Aeneas Aeneas.Std Result NavierVerticalEnstrophySource

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Source

open Navier.FreeSurfaceResponse (wordValue)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.vertical_enstrophy
open SharedArithmetic
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The numerical value of a returned register and exponent with the captured odd denominator. -/
def ratioValue (numerator : ModalRegister) (power : I32) : ℝ :=
  (natDenote numerator : ℝ) * (2 : ℝ)^power.val / 8442559125

private theorem ratio_power (output form physical : ℤ)
    (powerValue : output = form + physical - 10 - 1) :
    (2 : ℝ)^output = (2 : ℝ)^form * (2 : ℝ)^physical / 2048 := by
  have nz : (2 : ℝ) ≠ 0 := by norm_num
  rw [powerValue, zpow_sub₀ nz, zpow_sub₀ nz, zpow_add₀ nz]
  norm_num
  ring

theorem modal_ratio_eq (input : Rows) (mode : Fin 3) (theta : ℝ)
    (numerator : ModalRegister) (power : I32) (formPower : ℤ)
    (physical : kernel.PhysicalScale) (cosine sine : PhaseForm)
    (powerValue : power.val = formPower + physical.exponent.val - 10 - 1)
    (numeratorValue : (natDenote numerator : ℤ) = (intDenote cosine + intDenote sine) *
      integerWaveSquare (input mode 0)^2 * (natDenote physical.mantissa : ℤ))
    (physicalValue : (natDenote physical.mantissa : ℝ) * (2 : ℝ)^physical.exponent.val =
      wordValue (entry (input 0 0).«parameters» (0 : Fin 6)).val *
        wordValue (entry (input 0 0).«parameters» (5 : Fin 6)).val^4)
    (cosineValue : (intDenote cosine : ℝ) * (2 : ℝ)^formPower = phaseGramSum (input mode 0) theta)
    (sineValue : (intDenote sine : ℝ) * (2 : ℝ)^formPower = phaseGramSum (input mode 1) theta) :
    ratioValue numerator power = modeFormula input mode theta := by
  have casted : (natDenote numerator : ℝ) = ((intDenote cosine : ℝ) + (intDenote sine : ℝ)) *
      (integerWaveSquare (input mode 0) : ℝ)^2 * (natDenote physical.mantissa : ℝ) := by
    exact_mod_cast numeratorValue
  rw [ratioValue, casted, ratio_power _ _ _ powerValue, modeFormula, modeGramSum, Fin.sum_univ_two]
  rw [← physicalValue, ← cosineValue, ← sineValue]
  ring

theorem total_ratio_eq (output : kernel.Components)
    (total : natDenote output.total = ∑ mode : Fin 3, natDenote (entry output.modes mode)) :
    ratioValue output.total output.binary_exponent =
      ∑ mode : Fin 3, ratioValue (entry output.modes mode) output.binary_exponent := by
  simp only [ratioValue, total, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]

end
end Navier.FreeSurfaceResponseVerticalEnstrophy.Source
