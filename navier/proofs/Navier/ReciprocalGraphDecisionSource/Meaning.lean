import Navier.ReciprocalGraphDecisionSource.Decision
import Mathlib.Tactic

/-! Exact signed endpoints and Radau coefficients from the translated module. -/

namespace NavierReciprocalGraphDecisionSource

open Aeneas Aeneas.Std Result WP
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

def outcome (lower upper tolerance : ℤ) : GraphHeightToleranceDecision :=
  if upper < lower ∨ tolerance < 0 then .Invalid
  else if -tolerance ≤ lower ∧ upper ≤ tolerance then .WithinTolerance
  else if tolerance < lower ∨ upper < -tolerance then .ExceedsTolerance
  else .Inconclusive

/-- The comparison is total on signed 64-bit inputs. The negation is reached
only on the nonnegative half of the input range. -/
theorem classify_eq (lower upper tolerance : Std.I64) :
    classify lower upper tolerance = ok (outcome lower.val upper.val tolerance.val) := by
  by_cases order : upper < lower
  · have values : upper.val < lower.val := by scalar_tac
    simp [classify, outcome, order, values]
  by_cases nonnegative : tolerance < 0#i64
  · have values : tolerance.val < 0 := by scalar_tac
    simp [classify, outcome, order, nonnegative, values]
  have ordered : lower.val ≤ upper.val := by scalar_tac
  have nonneg : 0 ≤ tolerance.val := by scalar_tac
  have notMin : tolerance ≠ IScalar.min .I64 := by scalar_tac
  obtain ⟨negative, computed, value⟩ := spec_imp_exists (IScalar.neg_step tolerance notMin)
  unfold classify
  simp only [if_neg order, if_neg nonnegative, HNeg.hNeg, computed, bind_tc_ok]
  have lc : negative ≤ lower ↔ -tolerance.val ≤ lower.val := by scalar_tac
  have uc : upper ≤ tolerance ↔ upper.val ≤ tolerance.val := by scalar_tac
  have lo : lower > tolerance ↔ tolerance.val < lower.val := by scalar_tac
  have hi : upper < negative ↔ upper.val < -tolerance.val := by scalar_tac
  rw [if_congr lc rfl rfl]
  simp only [uc, lo, hi, outcome, not_lt_of_ge ordered, not_lt_of_ge nonneg, or_false]
  split_ifs <;> simp_all <;> omega

noncomputable section

/-- Exact metres represented by a signed integer number of femtometres. -/
def metres (word : Std.I64) : ℝ := (word.val : ℝ) / 1000000000000000

theorem tolerance_metres : metres HEIGHT_TOLERANCE_FM = (1 / 10000000 : ℝ) := by
  norm_num [metres, HEIGHT_TOLERANCE_FM]

def inverseCoefficient (j k : Fin 2) : ℝ :=
  let row := RADAU_INVERSE_NUMERATORS.val[j.val]'(by simpa using j.isLt)
  (row.val[k.val]'(by simpa using k.isLt)).val / (RADAU_INVERSE_DENOMINATOR.val : ℝ)

def weight (j : Fin 2) : ℝ :=
  (RADAU_WEIGHT_NUMERATORS.val[j.val]'(by simpa using j.isLt)).val /
    (RADAU_WEIGHT_DENOMINATOR.val : ℝ)

theorem inverse_words :
    inverseCoefficient 0 0 = 3 / 2 ∧ inverseCoefficient 0 1 = 1 / 2 ∧
    inverseCoefficient 1 0 = -9 / 2 ∧ inverseCoefficient 1 1 = 5 / 2 := by
  norm_num [inverseCoefficient, RADAU_INVERSE_NUMERATORS, RADAU_INVERSE_DENOMINATOR,
    Aeneas.Std.Array.make]

theorem weight_words : weight 0 = 3 / 4 ∧ weight 1 = 1 / 4 := by
  norm_num [weight, RADAU_WEIGHT_NUMERATORS, RADAU_WEIGHT_DENOMINATOR, Aeneas.Std.Array.make]

def radauCoefficient (j k : Fin 2) : ℝ :=
  ![![5 / 12, -1 / 12], ![3 / 4, 1 / 4]] j k

theorem inverse_is_radau_inverse (j k : Fin 2) :
    (∑ i : Fin 2, inverseCoefficient j i * radauCoefficient i k) =
      if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;>
    norm_num [radauCoefficient, Fin.sum_univ_two, inverse_words.1, inverse_words.2.1,
      inverse_words.2.2.1, inverse_words.2.2.2]

end
end NavierReciprocalGraphDecisionSource
