import Navier.FreeSurfaceGeometrySource.Flow

/-! Successful source magnitude is the exact maximum of endpoint magnitudes.
Signed-minimum negation is refused by checked subtraction, not wrapped. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Magnitude

open free_surface.geometry Arithmetic Flow

private theorem maximum_return {first second returned : I128}
    (called : (do let value ← fixed.maximum first second; ok (.Ok value)) =
      (ok (.Ok returned) : Result (core.result.Result I128 fixed.Capacity))) :
    returned.val = max first.val second.val := by
  obtain ⟨value, valueCall, valueMeaning⟩ := maximum_value first second
  simp only [valueCall, bind_tc_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at called
  cases called
  exact valueMeaning

theorem magnitude_value {interval : Interval} {returned : I128}
    (called : fixed.Enclosure.magnitude interval = ok (.Ok returned)) :
    returned.val = max |interval.lower.val| |interval.upper.val| := by
  by_cases lowerNegative : interval.lower < 0#i128
  · have lowerSign : interval.lower.val < 0 := by scalar_tac
    cases lowerCall : I128.checked_sub 0#i128 interval.lower with
    | none =>
      simp [fixed.Enclosure.magnitude, lowerNegative, lowerCall, lift, fixed.checked,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
    | some lower =>
      have lowerValue := checked_sub_value lowerCall
      norm_num at lowerValue
      by_cases upperNegative : interval.upper < 0#i128
      · have upperSign : interval.upper.val < 0 := by scalar_tac
        cases upperCall : I128.checked_sub 0#i128 interval.upper with
        | none =>
          simp [fixed.Enclosure.magnitude, lowerNegative, lowerCall,
            upperNegative, upperCall, lift, fixed.checked,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
        | some upper =>
          have upperValue := checked_sub_value upperCall
          norm_num at upperValue
          simp only [fixed.Enclosure.magnitude, if_pos lowerNegative, lowerCall,
            if_pos upperNegative, upperCall, lift, fixed.checked, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry.branch] at called
          have meaning := maximum_return called
          simpa only [lowerValue, upperValue, abs_of_neg lowerSign, abs_of_neg upperSign] using meaning
      · have upperSign : 0 ≤ interval.upper.val := by scalar_tac
        simp only [fixed.Enclosure.magnitude, if_pos lowerNegative, lowerCall,
          if_neg upperNegative, lift, fixed.checked, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch] at called
        have meaning := maximum_return called
        simpa only [lowerValue, abs_of_neg lowerSign, abs_of_nonneg upperSign] using meaning
  · have lowerSign : 0 ≤ interval.lower.val := by scalar_tac
    by_cases upperNegative : interval.upper < 0#i128
    · have upperSign : interval.upper.val < 0 := by scalar_tac
      cases upperCall : I128.checked_sub 0#i128 interval.upper with
      | none =>
        simp [fixed.Enclosure.magnitude, lowerNegative, upperNegative,
          upperCall, lift, fixed.checked,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
      | some upper =>
        have upperValue := checked_sub_value upperCall
        norm_num at upperValue
        simp only [fixed.Enclosure.magnitude, if_neg lowerNegative, if_pos upperNegative,
          upperCall, lift, fixed.checked, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch] at called
        have meaning := maximum_return called
        simpa only [upperValue, abs_of_nonneg lowerSign, abs_of_neg upperSign] using meaning
    · have upperSign : 0 ≤ interval.upper.val := by scalar_tac
      simp only [fixed.Enclosure.magnitude, if_neg lowerNegative, if_neg upperNegative] at called
      have meaning := maximum_return called
      simpa only [abs_of_nonneg lowerSign, abs_of_nonneg upperSign] using meaning

theorem magnitude_bounds {interval : Interval} {returned : I128} {value : ℝ}
    (inside : Contains interval value)
    (called : fixed.Enclosure.magnitude interval = ok (.Ok returned)) :
    0 ≤ returned.val ∧ |value| * scale ≤ returned.val := by
  have meaning := magnitude_value called
  have lowerBound : |interval.lower.val| ≤ returned.val := by rw [meaning]; exact le_max_left _ _
  have upperBound : |interval.upper.val| ≤ returned.val := by rw [meaning]; exact le_max_right _ _
  have lower := (abs_le.mp lowerBound).1
  have upper := (abs_le.mp upperBound).2
  have realLower : -(returned.val : ℝ) ≤ interval.lower.val := by exact_mod_cast lower
  have realUpper : (interval.upper.val : ℝ) ≤ returned.val := by exact_mod_cast upper
  refine ⟨(abs_nonneg _).trans lowerBound, ?_⟩
  rw [← abs_of_pos scale_pos, ← abs_mul]
  exact abs_le.mpr ⟨realLower.trans inside.1, inside.2.trans realUpper⟩

#print axioms magnitude_value
#print axioms magnitude_bounds

end Navier.FreeSurfaceGeometrySource.Magnitude
