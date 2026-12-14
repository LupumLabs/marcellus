import Max.Arithmetic.CompactAdmission

namespace Max.CompactRegressions

open Aeneas Aeneas.Std Result Max.CompactBinary64 Max.CompactAdmission
open MaxCompactSource.sum.compact (exceeds)

private def plusOne : U64 := 4607182418800017408#u64
private def minusOne : U64 := opposite plusOne
private def outwardHalf : U64 := 4368491638549381120#u64
private def inwardHalf : U64 := 4363988038922010624#u64
private def negativeZero : U64 := 9223372036854775808#u64

theorem signedTies :
    exceeds plusOne outwardHalf plusOne = ok true ∧
    exceeds minusOne (opposite outwardHalf) plusOne = ok true ∧
    exceeds plusOne (opposite inwardHalf) plusOne = ok false ∧
    exceeds minusOne inwardHalf plusOne = ok false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem signedZeros :
    valueUnits negativeZero = 0 ∧
    exceeds 0#u64 negativeZero negativeZero = ok false ∧
    exceeds negativeZero 0#u64 negativeZero = ok false ∧
    exceeds negativeZero negativeZero 0#u64 = ok false ∧
    exceeds 1#u64 0#u64 negativeZero = ok true ∧
    exceeds (opposite 1#u64) negativeZero negativeZero = ok true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- At the first binade of two-unit spacing, these consecutive codes have
-- values 2^53 and 2^53 + 2 in minimum-subnormal units.
private def firstGap : U64 := 9007199254740992#u64
private def nextWord : U64 := 9007199254740993#u64
private def oneUnit : U64 := 1#u64

private theorem noWordAtFirstMidpoint (word : U64) : valueUnits word ≠ 9007199254740993 := by
  intro equality
  have above : |valueUnits firstGap| < |valueUnits word| := by rw [equality]; decide
  have below : |valueUnits word| < |valueUnits nextWord| := by rw [equality]; decide
  have aboveCode := (abs_lt_iff_code_lt _ _).mp above
  have belowCode := (abs_lt_iff_code_lt _ _).mp below
  change 9007199254740992 < magnitudeCode word at aboveCode
  change magnitudeCode word < 9007199254740993 at belowCode
  omega

theorem firstGapHighIsNearest : RoundedHigh firstGap oneUnit := by
  intro word _
  change 1 ≤ |9007199254740993 - valueUnits word|
  by_contra! smaller
  have isZero := abs_nonpos_iff.mp (show |9007199254740993 - valueUnits word| ≤ 0 by omega)
  exact noWordAtFirstMidpoint word (by omega)

/-- Comparing the rounded diagnostic would admit a residual one subnormal
unit above its tolerance. The extracted decision refuses it. -/
theorem roundedDiagnosticFalsePositive :
    |valueUnits firstGap| ≤ valueUnits firstGap ∧
    valueUnits firstGap < |valueUnits firstGap + valueUnits oneUnit| ∧
    exceeds firstGap oneUnit firstGap = ok true := by
  exact ⟨by decide, by decide, rfl⟩

end Max.CompactRegressions

/-- info: 'Max.CompactRegressions.roundedDiagnosticFalsePositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CompactRegressions.roundedDiagnosticFalsePositive
