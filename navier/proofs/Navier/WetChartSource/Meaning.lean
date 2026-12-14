import Navier.WetChartSource.ChartMoment
import Mathlib.Tactic

/-! The extracted integer call supplies the signed Radau moment correction. -/

namespace NavierWetChartSource

open Aeneas Aeneas.Std Result WP

set_option autoImplicit false
set_option warningAsError true

private theorem power_call (degree : U32) (limit : degree.val ≤ 10) :
    ∃ result, radau_excess_loop degree 1#u32 0#u32 = ok result ∧ result.val = 3 ^ degree.val := by
  apply spec_imp_exists
  unfold radau_excess_loop
  apply loop.spec_decr_nat
    (measure := fun a : U32 × U32 => degree.val - a.2.val)
    (inv := fun a : U32 × U32 => a.2.val ≤ degree.val ∧ a.1.val = 3 ^ a.2.val)
  · rintro ⟨power, exponent⟩ ⟨reached, value⟩
    by_cases more : exponent < degree
    · have below : exponent.val < degree.val := by scalar_tac
      have bound : power.val ≤ 59049 := value.trans_le
        (Nat.pow_le_pow_right (by decide) (reached.trans limit))
      obtain ⟨nextPower, multiplied, nextValue⟩ := spec_imp_exists
        (U32.mul_spec (x := power) (y := 3#u32) (by scalar_tac))
      obtain ⟨nextExponent, incremented, nextIndex⟩ := spec_imp_exists
        (U32.add_spec (x := exponent) (y := 1#u32) (by scalar_tac))
      change nextExponent.val = exponent.val + 1 at nextIndex
      change nextPower.val = power.val * 3 at nextValue
      have powerEq : nextPower.val = 3 ^ nextExponent.val := by
        rw [nextIndex, pow_succ, ← value, nextValue]
      simpa only [radau_excess_loop.body, if_pos more, multiplied, incremented, bind_tc_ok, spec_ok]
        using (show (nextExponent.val ≤ degree.val ∧ nextPower.val = 3 ^ nextExponent.val) ∧
            degree.val - nextExponent.val < degree.val - exponent.val from
          ⟨⟨by omega, powerEq⟩, by omega⟩)
    · have eq : exponent.val = degree.val := by scalar_tac
      simpa only [radau_excess_loop.body, if_neg more, spec_ok, eq] using value
  · exact ⟨Nat.zero_le _, rfl⟩

/-- The call refuses a temporal degree outside the admitted slab profile. -/
theorem radau_excess_reject (degree : U32) (outside : 10 < degree.val) :
    radau_excess degree = ok none := by
  have word : 10#u32 < degree := by scalar_tac
  simp only [radau_excess, if_pos word]

private theorem high_degree_words (degree : U32) (low : 3 ≤ degree.val) (limit : degree.val ≤ 10) :
    ∃ numerator denominator, radau_excess degree = ok (some (numerator, denominator)) ∧
      numerator.val = 3 * (degree.val + 1) + (degree.val - 3) * 3 ^ degree.val ∧
      denominator.val = 4 * (degree.val + 1) * 3 ^ degree.val := by
  obtain ⟨power, computed, powerValue⟩ := power_call degree limit
  have powerBound : power.val ≤ 59049 :=
    powerValue.trans_le (Nat.pow_le_pow_right (by decide) limit)
  obtain ⟨divisor, counted, divisorValue⟩ := spec_imp_exists
    (U32.add_spec (x := degree) (y := 1#u32) (by scalar_tac))
  obtain ⟨triple, tripled, tripleValue⟩ := spec_imp_exists
    (U32.mul_spec (x := 3#u32) (y := divisor) (by scalar_tac))
  obtain ⟨excess, subtracted, excessValue, _⟩ := spec_imp_exists
    (U32.sub_spec (x := degree) (y := 3#u32) (by scalar_tac))
  have exceedBound : excess.val ≤ 7 := by scalar_tac
  have productBound : excess.val * power.val ≤ 7 * 59049 :=
    Nat.mul_le_mul exceedBound powerBound
  obtain ⟨term, multiplied, termValue⟩ := spec_imp_exists
    (U32.mul_spec (x := excess) (y := power) (by scalar_tac))
  obtain ⟨numerator, added, numeratorValue⟩ := spec_imp_exists
    (U32.add_spec (x := triple) (y := term) (by scalar_tac))
  obtain ⟨quadruple, quadrupled, quadrupleValue⟩ := spec_imp_exists
    (U32.mul_spec (x := 4#u32) (y := divisor) (by scalar_tac))
  have denominatorBound : quadruple.val * power.val ≤ 44 * 59049 :=
    Nat.mul_le_mul (by scalar_tac) powerBound
  obtain ⟨denominator, formed, denominatorValue⟩ := spec_imp_exists
    (U32.mul_spec (x := quadruple) (y := power) (by scalar_tac))
  have allowed : ¬ 10#u32 < degree := by scalar_tac
  have higher : ¬ degree ≤ 2#u32 := by scalar_tac
  refine ⟨numerator, denominator, ?_, ?_, ?_⟩
  · simp only [radau_excess, if_neg allowed, if_neg higher, computed, counted, tripled,
      subtracted, multiplied, added, quadrupled, formed, bind_tc_ok]
  · simpa [tripleValue, divisorValue, termValue, excessValue, powerValue] using numeratorValue
  · simpa [quadrupleValue, divisorValue, powerValue] using denominatorValue

noncomputable section

/-- Radau samples minus the exact normalized integral of the monomial. -/
def excessMoment (n : ℕ) : ℝ :=
  (3 / 4) * (1 / 3) ^ n + 1 / 4 - 1 / (n + 1)

theorem excessMoment_cubic : excessMoment 3 = 1 / 36 := by
  norm_num [excessMoment]

/-- Every admitted call succeeds with a positive denominator and exactly
the moment needed by the signed affine sweep. -/
theorem radau_excess_sound (degree : U32) (limit : degree.val ≤ 10) :
    ∃ n d, radau_excess degree = ok (some (n, d)) ∧ 0 < d.val ∧
      (n.val : ℝ) / (d.val : ℝ) = excessMoment degree.val := by
  have allowed : ¬ 10#u32 < degree := by scalar_tac
  by_cases small : degree ≤ 2#u32
  · refine ⟨0#u32, 1#u32, by simp [radau_excess, allowed, small], by decide, ?_⟩
    have bound : degree.val ≤ 2 := by scalar_tac
    interval_cases degree.val <;> norm_num [excessMoment]
  · have low : 3 ≤ degree.val := by scalar_tac
    obtain ⟨n, d, called, numerator, denominator⟩ := high_degree_words degree low limit
    refine ⟨n, d, called, by rw [denominator]; positivity, ?_⟩
    rw [numerator, denominator]
    push_cast [Nat.cast_sub low]
    unfold excessMoment
    rw [div_pow, one_pow]
    have power : (3 : ℝ) ^ degree.val ≠ 0 := by positivity
    have divisor : (degree.val : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

end
end NavierWetChartSource
