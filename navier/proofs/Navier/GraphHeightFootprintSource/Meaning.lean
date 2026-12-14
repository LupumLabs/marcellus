import Navier.GraphHeightFootprintSource.Axis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! The emitted multiplier is the normalized cosine window along one axis. -/

open Aeneas Aeneas.Std Result

namespace NavierHeightFootprintSource

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def AxisData.multiplier (out : AxisData) : ℝ :=
  ((out.2.1.val : ℝ) + (out.2.2.1.val : ℝ) * Real.sqrt 2) /
    ((out.2.2.2.val : ℝ) * Real.pi ^ out.1.val)

private theorem residueNumerator_denotes (n : ℤ) :
    ((residueNumerator (n % 8)).1 : ℝ) + ((residueNumerator (n % 8)).2 : ℝ) * Real.sqrt 2 =
      4 * Real.sin ((n : ℝ) * Real.pi / 4) := by
  have reduced : (n : ℝ) * Real.pi / 4 =
      ((n % 8 : ℤ) : ℝ) * Real.pi / 4 + ((n / 8 : ℤ) : ℝ) * (2 * Real.pi) := by
    have partition : n % 8 + 8 * (n / 8) = n := Int.emod_add_mul_ediv _ _
    have cast : ((n % 8 : ℤ) : ℝ) + 8 * ((n / 8 : ℤ) : ℝ) = (n : ℝ) := by
      exact_mod_cast partition
    linear_combination (Real.pi / 4) * cast.symm
  rw [reduced, Real.sin_add_int_mul_two_pi]
  have residueNonneg : 0 ≤ n % 8 := Int.emod_nonneg _ (by decide)
  have residueSmall : n % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  interval_cases h : n % 8 <;> norm_num [residueNumerator, Real.sin_pi_div_four]
  · ring
  · rw [show (2 : ℝ) * Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  · rw [show (3 : ℝ) * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
    ring
  · rw [show (5 : ℝ) * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_four]
    ring
  · rw [show (6 : ℝ) * Real.pi / 4 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
    ring
  · rw [show (7 : ℝ) * Real.pi / 4 = (Real.pi - Real.pi / 4) + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_sub, Real.sin_pi_div_four]
    ring

private theorem sinc_natAbs (n : ℤ) :
    Real.sinc ((n.natAbs : ℝ) * Real.pi / 4) = Real.sinc ((n : ℝ) * Real.pi / 4) := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  by_cases nonneg : 0 ≤ (n : ℝ)
  · rw [abs_of_nonneg nonneg]
  · rw [abs_of_neg (lt_of_not_ge nonneg), neg_mul, neg_div, Real.sinc_neg]

/-- Total on signed 32-bit inputs, including the minimum. The positive divisor
and the power follow from the integer branch taken by the emitted implementation. -/
theorem axis_weight_spec (index : Std.I32) :
    ∃ out : AxisData, axis_weight index = ok out ∧ 0 < out.2.2.2.val ∧ out.1.val ≤ 1 ∧
      out.multiplier = Real.sinc ((index.val : ℝ) * Real.pi / 4) := by
  obtain ⟨out, called, data⟩ := axis_weight_data index
  refine ⟨out, called, ?_⟩
  by_cases zero : index.val = 0
  · rw [if_pos zero] at data
    subst out
    norm_num [AxisData.multiplier, zero]
  · rw [if_neg zero] at data
    obtain ⟨power, divisor, numerator⟩ := data
    have positive : 0 < out.2.2.2.val := by omega
    refine ⟨positive, power.le, ?_⟩
    have magnitude : 0 < (index.val.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr zero)
    have numeratorValue := residueNumerator_denotes (index.val.natAbs : ℤ)
    rw [← numerator, Int.cast_natCast] at numeratorValue
    rw [AxisData.multiplier, power, pow_one, numeratorValue, divisor, Int.cast_natCast,
      ← sinc_natAbs, Real.sinc_of_ne_zero (by positivity)]
    ring

/-- Read the descriptor established by total execution of the emitted function. -/
def axisData (index : Std.I32) : AxisData :=
  Classical.choose (axis_weight_spec index)

theorem axisData_properties (index : Std.I32) :
    axis_weight index = ok (axisData index) ∧ 0 < (axisData index).2.2.2.val ∧
      (axisData index).1.val ≤ 1 ∧
      (axisData index).multiplier = Real.sinc ((index.val : ℝ) * Real.pi / 4) :=
  Classical.choose_spec (axis_weight_spec index)

theorem axisData_eq_of_call {index : Std.I32} {out : AxisData}
    (called : axis_weight index = ok out) : axisData index = out :=
  Result.ok.inj ((axisData_properties index).1.symm.trans called)

end
end NavierHeightFootprintSource
