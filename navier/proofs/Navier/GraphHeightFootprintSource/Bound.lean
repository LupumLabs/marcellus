import Navier.GraphHeightFootprintSource.Footprint
import Mathlib.Analysis.Real.Pi.Bounds

/-! The rational endpoints and reciprocals used by the executing footprint average. -/

open Aeneas Aeneas.Std

namespace NavierHeightFootprintSource

set_option autoImplicit false
set_option warningAsError true

def piLower : ℚ := (PI_LOWER_NUMERATOR.val : ℚ) / (PI_DENOMINATOR.val : ℚ)
def piUpper : ℚ := (PI_UPPER_NUMERATOR.val : ℚ) / (PI_DENOMINATOR.val : ℚ)

theorem piLower_pos : 0 < piLower := by
  norm_num [piLower, PI_LOWER_NUMERATOR, PI_DENOMINATOR]

theorem pi_lower_lt : (piLower : ℝ) < Real.pi := by
  convert Real.pi_gt_d20 using 1; norm_num [piLower, PI_LOWER_NUMERATOR, PI_DENOMINATOR]

theorem pi_lt_upper : Real.pi < (piUpper : ℝ) := by
  convert Real.pi_lt_d20 using 1; norm_num [piUpper, PI_UPPER_NUMERATOR, PI_DENOMINATOR]

def reciprocalPiLower : ℚ := piUpper⁻¹
def reciprocalPiUpper : ℚ := piLower⁻¹

theorem reciprocalPi_bracket :
    0 ≤ (reciprocalPiLower : ℝ) ∧
      (reciprocalPiLower : ℝ) ≤ Real.pi⁻¹ ∧ Real.pi⁻¹ ≤ (reciprocalPiUpper : ℝ) := by
  simp only [reciprocalPiLower, reciprocalPiUpper, Rat.cast_inv]
  have lowerPositive : (0 : ℝ) < (piLower : ℝ) := by exact_mod_cast piLower_pos
  exact ⟨(inv_pos.mpr (Real.pi_pos.trans pi_lt_upper)).le,
    inv_anti₀ Real.pi_pos pi_lt_upper.le, inv_anti₀ lowerPositive pi_lower_lt.le⟩

end NavierHeightFootprintSource
