import Navier.Arithmetic.UpperBoundWrappers

/-! Admission, cancellation and integer-ceiling boundaries for actual source calls. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Arithmetic.UpperBoundWrappers
open Navier.SourceProofs.Handoff.Rounding

namespace Navier.SourceProofs.Arithmetic.UpperBoundWrappers.Regressions

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

theorem signed_zero :
    reference.observation.upper.UpperBound.from_bits 0x8000000000000000#u64 = ok (.Ok ⟨0#u64⟩) := by
  have clear : unsigned 0x8000000000000000#u64 = 0#u64 := by decide
  simpa only [clear] using from_bits_admitted 0x8000000000000000#u64
    (by norm_num [Word.Admitted, Word.exponent, Word.fraction])

theorem negative_one :
    reference.observation.upper.UpperBound.from_bits 0xbff0000000000000#u64 = ok (.Err .InvalidWord) :=
  from_bits_refused _ (by norm_num [Word.Admitted, Word.exponent, Word.fraction])

theorem positive_infinity :
    reference.observation.upper.UpperBound.from_bits 0x7ff0000000000000#u64 = ok (.Err .InvalidWord) :=
  from_bits_refused _ (by norm_num [Word.Admitted, Word.exponent, Word.fraction])

theorem equal_operands (bound : reference.observation.upper.UpperBound) (finite : FiniteWord bound.bits) :
    reference.observation.upper.UpperBound.abs_difference bound bound = ok (.Ok ⟨0#u64⟩) := by
  obtain ⟨returned, called, result, same, least⟩ := spec_imp_exists (abs_difference_success bound bound finite finite)
  have zero : differenceUnits bound bound = 0 := by simp [differenceUnits]
  rw [zero] at least
  have same_word := least_unique least zero_least
  subst returned
  cases result
  simp only at same_word
  subst same_word
  exact called

theorem zero_integer :
    reference.observation.upper.UpperBound.from_u64 0#u64 = ok (.Ok ⟨0#u64⟩) := by
  apply from_u64_from_least
  simpa using zero_least

theorem above_exact_integer_range :
    reference.observation.upper.UpperBound.from_u64 9007199254740993#u64 =
      ok (.Ok ⟨0x4340000000000001#u64⟩) := by
  apply from_u64_from_least
  apply UpperBoundSearch.least_from_predecessor productUnits _
    0x4340000000000001#u64 0x4340000000000000#u64
    (fun a b fa fb order => Nat.mul_le_mul_right _ (magnitude_mono a b fa fb order))
    (by unfold FiniteWord; decide) (by unfold FiniteWord; decide) (by decide)
  · norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction]
  · norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction]

end Navier.SourceProofs.Arithmetic.UpperBoundWrappers.Regressions

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundWrappers.Regressions.signed_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundWrappers.Regressions.signed_zero

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundWrappers.Regressions.negative_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundWrappers.Regressions.negative_one

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundWrappers.Regressions.positive_infinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundWrappers.Regressions.positive_infinity

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundWrappers.Regressions.equal_operands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundWrappers.Regressions.equal_operands

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundWrappers.Regressions.zero_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundWrappers.Regressions.zero_integer

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundWrappers.Regressions.above_exact_integer_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundWrappers.Regressions.above_exact_integer_range
