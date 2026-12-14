import Navier.Arithmetic.MomentumAssembly
import Mathlib.Data.Bool.Basic
import Mathlib.Tactic.FieldSimp

/-! The exact three-term clock numerator and its four-term magnitude test. -/

namespace Navier.RadauClockDiscrepancyCapture

open Aeneas Aeneas.Std Result WP
open NavierArithmeticSource reference.triple
open Navier.SourceProofs
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.SourceProofs.Arithmetic.TripleRow
open Navier.SourceProofs.Arithmetic.MomentumAssembly (tripleTerm tripleTerm_rational)

set_option autoImplicit false
set_option exponentiation.threshold 8192
set_option maxHeartbeats 4000000

noncomputable section

abbrev oneWord := NavierArithmeticSource.reference.momentum.ONE
abbrev threeWord : U64 := 4613937818241073152#u64

abbrev ValidDivisor (d : U64) : Prop := d = 1#u64 ∨ d = 3#u64

def factorWord (d : U64) : U64 := if d = 1#u64 then oneWord else threeWord

private theorem rational_three : rationalWord threeWord = 3 := by
  have sign : threeWord.val / 2 ^ 63 = 0 := by decide
  have exponent : Word.exponent threeWord = 1024 := by decide
  have fraction : Word.fraction threeWord = 2 ^ 51 := by decide
  have magnitude : Word.magnitude threeWord = 3 * 2 ^ 1074 := by
    simp only [Word.magnitude, exponent, fraction, show (1024 : Nat) ≠ 0 by decide, ↓reduceIte]
    change (2 ^ 52 + 2 ^ 51) * 2 ^ 1023 = 3 * 2 ^ 1074
    rw [show (1074 : Nat) = 51 + 1023 by decide, pow_add, ← mul_assoc]
    norm_num
  rw [rationalWord, signedWord, if_pos sign, magnitude]
  change ((3 * 2 ^ 1074 : ℤ) : ℚ) / 2 ^ 1074 = 3
  rw [Int.cast_mul, Int.cast_pow]
  exact mul_div_cancel_right₀ _ (show (2 : ℚ) ^ (1074 : Nat) ≠ 0 by positivity)

theorem divisor_positive (d : U64) (valid : ValidDivisor d) : (0 : ℚ) < d.val := by
  rcases valid with rfl | rfl <;> norm_num

theorem factor_rational (d : U64) (valid : ValidDivisor d) : rationalWord (factorWord d) = (d.val : ℚ) := by
  rcases valid with rfl | rfl
  · simpa [factorWord] using MomentumAssembly.one_rational
  · simpa [factorWord, show (3#u64 : U64) ≠ 1#u64 by decide] using rational_three

def seconds (timestamp source dt : U64) (d : U64) : ℚ :=
  rationalWord timestamp - rationalWord source - rationalWord dt / (d.val : ℚ)

def termSum (terms : Slice Term) : ℚ := (terms.val.map rationalTerm).sum

def differenceTerms (timestamp source dt : U64) (d : U64) : Array Term 3#usize :=
  Array.make 3#usize
    [tripleTerm false timestamp (factorWord d) oneWord,
     tripleTerm true source (factorWord d) oneWord,
     tripleTerm true dt oneWord oneWord]

def limitTerms (timestamp source dt : U64) (d limit : U64) (negative : Bool) : Array Term 4#usize :=
  Array.make 4#usize
    [tripleTerm negative timestamp (factorWord d) oneWord,
     tripleTerm (!negative) source (factorWord d) oneWord,
     tripleTerm (!negative) dt oneWord oneWord,
     tripleTerm true limit (factorWord d) oneWord]

theorem difference_term_sum (timestamp source dt : U64) (d : U64) (valid : ValidDivisor d) :
    termSum (differenceTerms timestamp source dt d).to_slice = (d.val : ℚ) * seconds timestamp source dt d := by
  simp only [termSum, differenceTerms, Std.Array.to_slice, Std.Array.make, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, tripleTerm_rational, MomentumAssembly.one_rational, mul_one,
    factor_rational d valid, Bool.false_eq_true, ↓reduceIte, add_zero]
  unfold seconds
  field_simp [(divisor_positive d valid).ne']
  ring

private theorem orientation (z : ℚ) (negative : Bool) (classified : negative = decide (z < 0)) :
    (if negative then -z else z) = |z| := by
  rw [classified]
  by_cases below : z < 0
  · simp [below, abs_of_neg below]
  · simp [below, abs_of_nonneg (le_of_not_gt below)]

theorem limit_term_sum (timestamp source dt : U64) (d limit : U64) (valid : ValidDivisor d)
    (negative : Bool) (classified : negative = decide (seconds timestamp source dt d < 0)) :
    termSum (limitTerms timestamp source dt d limit negative).to_slice =
      (d.val : ℚ) * (|seconds timestamp source dt d| - rationalWord limit) := by
  have directed := orientation (seconds timestamp source dt d) negative classified
  rw [← directed]
  cases negative <;>
    simp only [termSum, limitTerms, Std.Array.to_slice, Std.Array.make, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, tripleTerm_rational, MomentumAssembly.one_rational, mul_one,
      factor_rational d valid, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
  all_goals
    unfold seconds
    field_simp [(divisor_positive d valid).ne']
    ring

/-- The checked signed row and exact zero provider report the sign and zero
of the original signed physical sum. -/
theorem row_flags (terms : Slice Term) (row : Row)
    (actual : evaluate terms = ok (.Ok row)) :
    row.negative = decide (termSum terms < 0) ∧
    reference.Register.is_zero row.numerator = ok (decide (termSum terms = 0)) := by
  have meaning := successful_exact terms row actual
  have lattice : ((wordValue terms : ℤ) : ℚ) / 2 ^ 3222 = termSum terms := value_denotes terms
  have positive : (0 : ℚ) < 2 ^ (3222 : Nat) := by positivity
  have sign : wordValue terms < 0 ↔ termSum terms < 0 := by
    rw [← lattice, div_lt_iff₀ positive, zero_mul]
    exact_mod_cast Iff.rfl
  have zero : wordValue terms = 0 ↔ termSum terms = 0 := by
    rw [← lattice, div_eq_iff positive.ne', zero_mul]
    exact_mod_cast Iff.rfl
  obtain ⟨seen, tested, exactZero⟩ := spec_imp_exists (is_zero_spec row.numerator)
  rw [meaning.2.2.1, Int.natAbs_eq_zero, zero] at exactZero
  refine ⟨meaning.2.2.2.2.1.trans ?_, ?_⟩
  · by_cases below : termSum terms < 0
    · simp [below, sign.mpr below]
    · have notBelow : ¬wordValue terms < 0 := fun h => below (sign.mp h)
      simp [below, notBelow]
  · rw [tested]
    cases seen <;> simp_all

theorem flags_strictly_positive (z : ℚ) :
    (!decide (z < 0) && !decide (z = 0)) = decide (0 < z) := by
  by_cases below : z < 0
  · have above : ¬0 < z := not_lt_of_gt below
    simp [below, above]
  · by_cases zero : z = 0
    · simp [zero]
    · have above := lt_of_le_of_ne (le_of_not_gt below) (Ne.symm zero)
      simp [below, zero, above]

end
end Navier.RadauClockDiscrepancyCapture

/-- info: 'Navier.RadauClockDiscrepancyCapture.difference_term_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockDiscrepancyCapture.difference_term_sum

/-- info: 'Navier.RadauClockDiscrepancyCapture.limit_term_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockDiscrepancyCapture.limit_term_sum

/-- info: 'Navier.RadauClockDiscrepancyCapture.row_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockDiscrepancyCapture.row_flags
