import Navier.Stokes3RowIntervalCapture.Funs
import Mathlib.Tactic

/-! Signed division with a positive divisor for the emitted row interval operations. -/

open Aeneas Aeneas.Std Result NavierStokes3RowIntervalCapture
open Aeneas.Std.WP

namespace Navier.Stokes3RowIntervalCapture

set_option autoImplicit false

open cartesian.stokes3.certificate.observation.row

private theorem zero_value : (0#i128).val = 0 := by decide
private theorem one_value : (1#i128).val = 1 := by decide

private theorem truncated_division (x d : Std.I128) (positive : 0 < d.val) :
    ∃ q r : Std.I128, x / d = ok q ∧ x % d = ok r ∧
      q.val = x.val.tdiv d.val ∧ r.val = x.val.tmod d.val := by
  obtain ⟨q, divided, quotient⟩ := IScalar.div_spec (x := x) (y := d)
    positive.ne' (by omega)
  obtain ⟨r, remainder, remainderValue⟩ :=
    spec_imp_exists (Std.I128.rem_spec x (y := d) positive.ne')
  exact ⟨q, r, divided, remainder, quotient, remainderValue⟩

/-- The actual emitted floor, with a correction only on a negative remainder. -/
theorem floor_div_total (x d : Std.I128) (positive : 0 < d.val) :
    ∃ out : Std.I128, kernel.floor_div x d = ok out ∧
      out.val * d.val ≤ x.val ∧ x.val < (out.val + 1) * d.val := by
  obtain ⟨q, r, divided, remainder, quotient, remainderValue⟩ :=
    truncated_division x d positive
  have identity : q.val * d.val + r.val = x.val := by
    rw [quotient, remainderValue]
    exact Int.tdiv_mul_add_tmod _ _
  by_cases negative : r.val < 0
  · have xNegative : x.val < 0 := by
      by_contra! xNonnegative
      exact (not_le_of_gt negative) (remainderValue ▸ Int.tmod_nonneg _ xNonnegative)
    have qNonpositive : q.val ≤ 0 := by
      rw [quotient]
      simpa only [Int.zero_tdiv] using (Int.tdiv_le_tdiv positive xNegative.le)
    have product : q.val * d.val ≤ q.val := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonpos_left (show 1 ≤ d.val by omega) qNonpositive)
    have lower : Std.I128.min ≤ q.val - (1#i128).val := by
      have xMin : Std.I128.min ≤ x.val := by scalar_tac
      rw [one_value]
      omega
    have upper : q.val - (1#i128).val ≤ Std.I128.max := by
      have qMax : q.val ≤ Std.I128.max := by scalar_tac
      rw [one_value]
      omega
    obtain ⟨out, corrected, value⟩ :=
      spec_imp_exists (Std.I128.sub_spec (x := q) (y := 1#i128) lower upper)
    have outValue : out.val = q.val - 1 := by simpa only [one_value] using value
    have remainderLower : -d.val < r.val := by
      rw [remainderValue]
      exact Int.lt_tmod_of_pos _ positive
    have branch : r < 0#i128 := by
      change r.val < (0#i128).val
      rwa [zero_value]
    refine ⟨out, by simp only [kernel.floor_div, divided, remainder, corrected, bind_tc_ok,
      if_pos branch], ?_, ?_⟩
    · rw [outValue, sub_mul, one_mul]
      omega
    · rw [outValue]
      simp only [sub_add_cancel]
      omega
  · have remainderUpper : r.val < d.val := by
      rw [remainderValue]
      exact Int.tmod_lt_of_pos _ positive
    have branch : ¬ r < 0#i128 := by
      change ¬ r.val < (0#i128).val
      rwa [zero_value]
    refine ⟨q, by simp only [kernel.floor_div, divided, remainder, bind_tc_ok, if_neg branch],
      by omega, ?_⟩
    rw [add_mul, one_mul]
    omega

/-- The actual emitted ceil, with a correction only on a positive remainder. -/
theorem ceil_div_total (x d : Std.I128) (positive : 0 < d.val) :
    ∃ out : Std.I128, kernel.ceil_div x d = ok out ∧
      (out.val - 1) * d.val < x.val ∧ x.val ≤ out.val * d.val := by
  obtain ⟨q, r, divided, remainder, quotient, remainderValue⟩ :=
    truncated_division x d positive
  have identity : q.val * d.val + r.val = x.val := by
    rw [quotient, remainderValue]
    exact Int.tdiv_mul_add_tmod _ _
  by_cases remainderPositive : 0 < r.val
  · have xPositive : 0 < x.val := by
      by_contra! xNonpositive
      have opposite := Int.tmod_nonneg d.val (by omega : 0 ≤ -x.val)
      rw [Int.neg_tmod, ← remainderValue] at opposite
      omega
    have qNonnegative : 0 ≤ q.val := by
      rw [quotient]
      exact Int.tdiv_nonneg xPositive.le positive.le
    have product : q.val ≤ q.val * d.val := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (show 1 ≤ d.val by omega) qNonnegative)
    have lower : Std.I128.min ≤ q.val + (1#i128).val := by
      have qMin : Std.I128.min ≤ q.val := by scalar_tac
      rw [one_value]
      omega
    have upper : q.val + (1#i128).val ≤ Std.I128.max := by
      have xMax : x.val ≤ Std.I128.max := by scalar_tac
      rw [one_value]
      omega
    obtain ⟨out, corrected, value⟩ :=
      spec_imp_exists (Std.I128.add_spec (x := q) (y := 1#i128) lower upper)
    have outValue : out.val = q.val + 1 := by simpa only [one_value] using value
    have remainderUpper : r.val < d.val := by
      rw [remainderValue]
      exact Int.tmod_lt_of_pos _ positive
    have branch : 0#i128 < r := by
      change (0#i128).val < r.val
      rwa [zero_value]
    refine ⟨out, by simp only [kernel.ceil_div, divided, remainder, corrected, bind_tc_ok,
      if_pos branch], ?_, ?_⟩
    · rw [outValue, add_sub_cancel_right]
      omega
    · rw [outValue, add_mul, one_mul]
      omega
  · have remainderLower : -d.val < r.val := by
      rw [remainderValue]
      exact Int.lt_tmod_of_pos _ positive
    have branch : ¬ 0#i128 < r := by
      change ¬ (0#i128).val < r.val
      rwa [zero_value]
    refine ⟨q, by simp only [kernel.ceil_div, divided, remainder, bind_tc_ok, if_neg branch],
      ?_, by omega⟩
    rw [sub_mul, one_mul]
    omega

/-- info: 'Navier.Stokes3RowIntervalCapture.floor_div_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms floor_div_total

/-- info: 'Navier.Stokes3RowIntervalCapture.ceil_div_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceil_div_total

end Navier.Stokes3RowIntervalCapture
