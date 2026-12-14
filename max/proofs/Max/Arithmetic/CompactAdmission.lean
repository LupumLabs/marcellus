import Max.Arithmetic.CompactBinary64

/-! Conditional exact-magnitude contract for the measured compact sum. -/

namespace Max.CompactAdmission

open Aeneas Aeneas.Std Result Max.CompactBinary64

/-- The high word is nearest to the exact sum of the two words among finite
binary64 values. Either choice at an exact midpoint suffices for the comparison. -/
def RoundedHigh (high low : U64) : Prop :=
  ∀ word, FiniteWord word →
    |valueUnits low| ≤ |valueUnits high + valueUnits low - valueUnits word|

private theorem closestMagnitude (x high threshold : Int)
    (nearPos : |x - high| ≤ |x - threshold|) (nearNeg : |x - high| ≤ |x + threshold|) :
    abs (|x| - |high|) ≤ abs (|x| - threshold) := by
  refine (abs_abs_sub_abs_le_abs_sub x high).trans ?_
  by_cases x0 : 0 ≤ x
  · rw [abs_of_nonneg x0]
    exact nearPos
  · rw [abs_of_nonpos (le_of_not_ge x0), show -x - threshold = -(x + threshold) by omega, abs_neg]
    exact nearNeg

private theorem sameSideOfThreshold (x high threshold : Int)
    (nearest : |x - high| ≤ |x - threshold|) (distinct : high ≠ threshold) :
    (threshold < x ↔ threshold < high) := by
  rcases lt_or_gt_of_ne distinct with below | above
  · have notPast : ¬ threshold < x := by
      intro hx
      rw [abs_of_nonneg (by omega : 0 ≤ x - high),
        abs_of_nonneg (by omega : 0 ≤ x - threshold)] at nearest
      omega
    omega
  · have past : threshold < x := by
      by_contra! hx
      rw [abs_of_nonpos (by omega : x - high ≤ 0),
        abs_of_nonpos (by omega : x - threshold ≤ 0)] at nearest
      omega
    omega

private theorem nearestNonnegative (x high : Int) (highPos : 0 < high)
    (nearest : |x - high| ≤ |x + high|) : 0 ≤ x := by
  by_contra! xNeg
  rw [abs_of_nonpos (by omega : x - high ≤ 0)] at nearest
  have nearer : |x + high| < -(x - high) := abs_lt.mpr ⟨by omega, by omega⟩
  omega

private theorem remainderAtTie (high low : U64) (highFinite : FiniteWord high)
    (lowFinite : FiniteWord low) (rounded : RoundedHigh high low) :
    |valueUnits high| < |valueUnits high + valueUnits low| ↔
      magnitudeCode low ≠ 0 ∧ isNegative high = isNegative low := by
  let h := valueUnits high
  let r := valueUnits low
  have nearest : |h + r - h| ≤ |h + r + h| := by
    have near := rounded (opposite high) ((finite_opposite high).mpr highFinite)
    rw [valueUnits_opposite, sub_neg_eq_add] at near
    rw [show h + r - h = r by omega]
    exact near
  change |h| < |h + r| ↔ _
  rcases lt_trichotomy h 0 with hNeg | hZero | hPos
  · have nearOpp : |-(h + r) - (-h)| ≤ |-(h + r) + (-h)| := by
      rw [show -(h + r) - (-h) = -(h + r - h) by omega,
        show -(h + r) + (-h) = -(h + r + h) by omega, abs_neg, abs_neg]
      exact nearest
    have sumNonpos : h + r ≤ 0 := by
      have := nearestNonnegative (-(h + r)) (-h) (by omega) nearOpp
      omega
    have signHigh := ((valueUnits_neg_iff high).mp hNeg).2
    rw [abs_of_nonpos hNeg.le, abs_of_nonpos sumNonpos, show -h < -(h+r) ↔ r < 0 by omega]
    change valueUnits low < 0 ↔ _
    rw [valueUnits_neg_iff, signHigh, eq_comm (a := true)]
  · have comparison := rounded low lowFinite
    change |r| ≤ |h + r - r| at comparison
    have rZero : r = 0 := abs_nonpos_iff.mp (by simpa [hZero] using comparison)
    have codeZero := (valueUnits_zero_iff low).mp rZero
    simp [hZero, rZero, codeZero]
  · have sumNonneg := nearestNonnegative (h + r) h hPos nearest
    have signHigh := ((valueUnits_pos_iff high).mp hPos).2
    rw [abs_of_nonneg hPos.le, abs_of_nonneg sumNonneg, show h < h+r ↔ 0 < r by omega]
    change 0 < valueUnits low ↔ _
    rw [valueUnits_pos_iff, signHigh, eq_comm (a := false)]

/-- The extracted compact comparison returns true exactly above the tolerance.
The word values are scaled by the same positive binary64 subnormal unit. -/
theorem comparison (high low tolerance : U64) (highFinite : FiniteWord high)
    (lowFinite : FiniteWord low) (tolFinite : FiniteWord tolerance)
    (tolNonnegative : 0 ≤ valueUnits tolerance) (rounded : RoundedHigh high low) :
    MaxCompactSource.sum.compact.exceeds high low tolerance =
      ok (decide (valueUnits tolerance < |valueUnits high + valueUnits low|)) := by
  rw [execution]
  apply congrArg Result.ok
  rw [decide_eq_decide]
  rw [← abs_lt_iff_code_lt, ← abs_eq_iff_code_eq, abs_of_nonneg tolNonnegative]
  by_cases tie : |valueUnits high| = valueUnits tolerance
  · simp only [tie, lt_irrefl, false_or, true_and]
    rw [← tie]
    exact (remainderAtTie high low highFinite lowFinite rounded).symm
  · simp only [tie, false_and, or_false]
    let total := valueUnits high + valueUnits low
    have nearPos := rounded tolerance tolFinite
    have nearNeg := rounded (opposite tolerance) ((finite_opposite tolerance).mpr tolFinite)
    rw [valueUnits_opposite, sub_neg_eq_add] at nearNeg
    have near : abs (|total| - |valueUnits high|) ≤ abs (|total| - valueUnits tolerance) :=
      closestMagnitude total (valueUnits high) (valueUnits tolerance)
        (by simpa [total] using nearPos) (by simpa [total] using nearNeg)
    exact (sameSideOfThreshold |total| |valueUnits high| (valueUnits tolerance) near tie).symm

/-- Equality of magnitudes passes exactly when a nonzero low word does not
extend the magnitude. The sign of a zero word has no effect. -/
theorem admitsAtTie (high low tolerance : U64) (tie : magnitudeCode high = magnitudeCode tolerance) :
    MaxCompactSource.sum.compact.exceeds high low tolerance = ok false ↔
      magnitudeCode low = 0 ∨ isNegative high ≠ isNegative low := by
  rw [execution]
  by_cases zero : magnitudeCode low = 0 <;> simp [tie, zero]

theorem admits_iff (high low tolerance : U64) (highFinite : FiniteWord high)
    (lowFinite : FiniteWord low) (tolFinite : FiniteWord tolerance)
    (tolNonnegative : 0 ≤ valueUnits tolerance) (rounded : RoundedHigh high low) :
    MaxCompactSource.sum.compact.exceeds high low tolerance = ok false ↔
      |valueUnits high + valueUnits low| ≤ valueUnits tolerance := by
  rw [comparison high low tolerance highFinite lowFinite tolFinite tolNonnegative rounded]
  simp

end Max.CompactAdmission

/-- info: 'Max.CompactAdmission.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CompactAdmission.comparison

/-- info: 'Max.CompactAdmission.admits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CompactAdmission.admits_iff
