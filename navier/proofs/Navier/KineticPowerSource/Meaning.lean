import Navier.KineticPowerSource.PowerDecision
import Mathlib.Tactic

/-! The executed signed power decision and the real quantities its input words enclose. -/

namespace NavierKineticPowerSource

open Aeneas Aeneas.Std Result WP

set_option autoImplicit false
set_option warningAsError true

def outcome (lower upper cap tolerance : ℤ) : Option PowerDecision :=
  if upper < lower ∨ cap < 0 ∨ tolerance < 0 then none
  else if cap < lower ∨ upper < -cap then none
  else if cap ≤ tolerance then some .WithinByRms
  else if -tolerance ≤ lower ∧ upper ≤ tolerance then some .WithinBySignedWork
  else if tolerance < lower ∨ upper < -tolerance then some .Exceeds
  else some .Inconclusive

/-- The signed 64-bit implementation is total. Both negations are reached
only with a nonnegative operand. -/
theorem classify_eq (lower upper cap tolerance : Std.I64) :
    classify lower upper cap tolerance = ok (outcome lower.val upper.val cap.val tolerance.val) := by
  by_cases order : upper < lower
  · have words : upper.val < lower.val := by scalar_tac
    simp [classify, outcome, order, words]
  by_cases capNegative : cap < 0#i64
  · have words : cap.val < 0 := by scalar_tac
    simp [classify, outcome, order, capNegative, words]
  by_cases toleranceNegative : tolerance < 0#i64
  · have words : tolerance.val < 0 := by scalar_tac
    simp [classify, outcome, order, capNegative, toleranceNegative, words]
  have orderWords : ¬ upper.val < lower.val := by scalar_tac
  have capWords : ¬ cap.val < 0 := by scalar_tac
  have toleranceWords : ¬ tolerance.val < 0 := by scalar_tac
  by_cases aboveCap : cap < lower
  · have words : cap.val < lower.val := by scalar_tac
    simp [classify, outcome, order, capNegative, toleranceNegative, aboveCap,
      orderWords, capWords, toleranceWords, words]
  have aboveCapWords : ¬ cap.val < lower.val := by scalar_tac
  have capNotMin : cap ≠ IScalar.min .I64 := by scalar_tac
  have toleranceNotMin : tolerance ≠ IScalar.min .I64 := by scalar_tac
  obtain ⟨negativeCap, computedCap, valueCap⟩ := spec_imp_exists (IScalar.neg_step cap capNotMin)
  obtain ⟨negativeTolerance, computedTolerance, valueTolerance⟩ :=
    spec_imp_exists (IScalar.neg_step tolerance toleranceNotMin)
  have belowCap : upper < negativeCap ↔ upper.val < -cap.val := by scalar_tac
  have capFits : cap ≤ tolerance ↔ cap.val ≤ tolerance.val := by scalar_tac
  have lowerFits : negativeTolerance ≤ lower ↔ -tolerance.val ≤ lower.val := by scalar_tac
  have upperFits : upper ≤ tolerance ↔ upper.val ≤ tolerance.val := by scalar_tac
  have lowerExceeds : tolerance < lower ↔ tolerance.val < lower.val := by scalar_tac
  have upperExceeds : upper < negativeTolerance ↔ upper.val < -tolerance.val := by scalar_tac
  simp only [classify, if_neg order, if_neg capNegative, if_neg toleranceNegative, if_neg aboveCap,
    HNeg.hNeg, computedCap, computedTolerance, bind_tc_ok, belowCap, capFits, lowerFits, upperFits,
    lowerExceeds, upperExceeds, outcome, orderWords, capWords, toleranceWords, aboveCapWords,
    or_false, false_or]
  split_ifs <;> simp_all <;> omega

noncomputable section

/-- One signed input word on the picowatt per square metre grid. -/
def wattsPerSquareMetre (word : ℤ) : ℝ := (word : ℝ) / 1000000000000

theorem wattsPerSquareMetre_le {x y : ℤ} :
    wattsPerSquareMetre x ≤ wattsPerSquareMetre y ↔ x ≤ y := by
  unfold wattsPerSquareMetre
  rw [div_le_div_iff_of_pos_right (by norm_num)]
  exact Int.cast_le

theorem wattsPerSquareMetre_lt {x y : ℤ} :
    wattsPerSquareMetre x < wattsPerSquareMetre y ↔ x < y := by
  simpa only [not_le] using not_congr (wattsPerSquareMetre_le (x := y) (y := x))

@[simp] theorem wattsPerSquareMetre_zero : wattsPerSquareMetre 0 = 0 := by
  simp [wattsPerSquareMetre]

@[simp] theorem wattsPerSquareMetre_neg (x : ℤ) : wattsPerSquareMetre (-x) = -wattsPerSquareMetre x := by
  simp [wattsPerSquareMetre, neg_div]

theorem tolerance_wattsPerSquareMetre :
    wattsPerSquareMetre POWER_TOLERANCE_PW_M2.val = (15 / 100000000 : ℝ) := by
  norm_num [wattsPerSquareMetre, POWER_TOLERANCE_PW_M2]

/-- Either passing branch bounds the physical magnitude. A strict failure
excludes the closed tolerance band. Inconclusive supplies only the signed
interval overlap and the failure of both passing criteria. -/
def DecisionSound (answer : PowerDecision) (lower upper cap tolerance power : ℝ) : Prop :=
  match answer with
  | .WithinByRms => cap ≤ tolerance ∧ |power| ≤ tolerance
  | .WithinBySignedWork =>
    tolerance < cap ∧ -tolerance ≤ lower ∧ upper ≤ tolerance ∧ |power| ≤ tolerance
  | .Exceeds => tolerance < |power|
  | .Inconclusive =>
    tolerance < cap ∧ (lower < -tolerance ∨ tolerance < upper) ∧ lower ≤ tolerance ∧ -tolerance ≤ upper

/-- An enclosing signed interval and a valid cap on the same physical power
cannot be rejected. Every returned answer has its stated physical meaning. -/
theorem classify_sound (lower upper cap tolerance : Std.I64) {power : ℝ}
    (lowerBound : wattsPerSquareMetre lower.val ≤ power)
    (upperBound : power ≤ wattsPerSquareMetre upper.val)
    (magnitude : |power| ≤ wattsPerSquareMetre cap.val)
    (toleranceNonnegative : 0 ≤ tolerance.val) :
    ∃ answer, classify lower upper cap tolerance = ok (some answer) ∧
      DecisionSound answer (wattsPerSquareMetre lower.val) (wattsPerSquareMetre upper.val)
        (wattsPerSquareMetre cap.val) (wattsPerSquareMetre tolerance.val) power := by
  have ordered := wattsPerSquareMetre_le.mp (lowerBound.trans upperBound)
  have capNonnegative : 0 ≤ cap.val := wattsPerSquareMetre_le.mp (by
    simpa only [wattsPerSquareMetre_zero] using (abs_nonneg power).trans magnitude)
  have withinCap := abs_le.mp magnitude
  have lowerCap := wattsPerSquareMetre_le.mp (lowerBound.trans withinCap.2)
  have upperCap : -cap.val ≤ upper.val := wattsPerSquareMetre_le.mp (by
    simpa only [wattsPerSquareMetre_neg] using withinCap.1.trans upperBound)
  simp only [classify_eq, outcome, not_lt_of_ge ordered, not_lt_of_ge capNonnegative,
    not_lt_of_ge toleranceNonnegative, not_lt_of_ge lowerCap, not_lt_of_ge upperCap, or_self, if_false]
  by_cases capFits : cap.val ≤ tolerance.val
  · have fits := wattsPerSquareMetre_le.mpr capFits
    exact ⟨.WithinByRms, by simp only [if_pos capFits], fits, magnitude.trans fits⟩
  have capLarge := wattsPerSquareMetre_lt.mpr (lt_of_not_ge capFits)
  by_cases signedFits : -tolerance.val ≤ lower.val ∧ upper.val ≤ tolerance.val
  · have low : -wattsPerSquareMetre tolerance.val ≤ wattsPerSquareMetre lower.val := by
      simpa only [wattsPerSquareMetre_neg] using wattsPerSquareMetre_le.mpr signedFits.1
    have high := wattsPerSquareMetre_le.mpr signedFits.2
    exact ⟨.WithinBySignedWork, by simp only [if_neg capFits, if_pos signedFits],
      capLarge, low, high, abs_le.mpr ⟨low.trans lowerBound, upperBound.trans high⟩⟩
  by_cases exceeds : tolerance.val < lower.val ∨ upper.val < -tolerance.val
  · refine ⟨.Exceeds, by simp only [if_neg capFits, if_neg signedFits, if_pos exceeds], ?_⟩
    rcases exceeds with high | low
    · exact (wattsPerSquareMetre_lt.mpr high).trans_le (lowerBound.trans (le_abs_self power))
    · have below : power < -wattsPerSquareMetre tolerance.val := by
        simpa only [wattsPerSquareMetre_neg] using upperBound.trans_lt (wattsPerSquareMetre_lt.mpr low)
      exact (lt_neg.mp below).trans_le (neg_le_abs power)
  · refine ⟨.Inconclusive, by simp only [if_neg capFits, if_neg signedFits, if_neg exceeds], capLarge,
      ?_, wattsPerSquareMetre_le.mpr (le_of_not_gt fun h => exceeds (Or.inl h)), ?_⟩
    · rw [not_and_or, not_le, not_le] at signedFits
      simpa only [wattsPerSquareMetre_neg] using signedFits.imp
        wattsPerSquareMetre_lt.mpr wattsPerSquareMetre_lt.mpr
    · simpa only [wattsPerSquareMetre_neg] using wattsPerSquareMetre_le.mpr
        (le_of_not_gt fun h => exceeds (Or.inr h))

end
end NavierKineticPowerSource
