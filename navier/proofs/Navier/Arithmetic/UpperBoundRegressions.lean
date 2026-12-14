import Navier.Arithmetic.UpperBound

/-! Zero, subnormal and overflow boundaries for the actual upward helper. -/

open Aeneas Aeneas.Std Result NavierArithmeticSource
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Handoff.Rounding

namespace Navier.SourceProofs.Arithmetic.UpperBound.Regressions

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

theorem zero_numerator (numerator : reference.Register 66#usize) (zero : denote numerator = 0) :
    reference.observation.upper.UpperBound.from_product_units numerator = ok (.Ok ⟨0#u64⟩) := by
  apply exact_product_units numerator 0#u64 (by unfold FiniteWord; decide)
  norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction]
  exact zero

theorem tiny_positive (numerator : reference.Register 66#usize)
    (positive : 0 < denote numerator) (subnormal : denote numerator ≤ 2 ^ 1074) :
    reference.observation.upper.UpperBound.from_product_units numerator = ok (.Ok ⟨1#u64⟩) := by
  apply from_least numerator 1#u64
  refine ⟨by unfold FiniteWord; decide, ?_, ?_⟩
  · norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction] at subnormal ⊢
    exact subnormal
  · intro other other_finite before
    have zero : other = 0#u64 := by scalar_tac
    rw [zero]
    norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction]
    exact positive

theorem greatest_finite (numerator : reference.Register 66#usize)
    (exact_value : denote numerator = productUnits reference.observation.upper.MAX_FINITE_BITS) :
    reference.observation.upper.UpperBound.from_product_units numerator =
      ok (.Ok ⟨reference.observation.upper.MAX_FINITE_BITS⟩) := by
  apply exact_product_units numerator _ _ exact_value
  simp only [FiniteWord, reference.observation.upper.MAX_FINITE_BITS]
  decide

theorem one_unit_above_maximum (numerator : reference.Register 66#usize)
    (exact_value : denote numerator = productUnits reference.observation.upper.MAX_FINITE_BITS + 1) :
    reference.observation.upper.UpperBound.from_product_units numerator = ok (.Err .Overflow) := by
  apply (overflow_iff numerator).mpr
  omega

end Navier.SourceProofs.Arithmetic.UpperBound.Regressions

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBound.Regressions.zero_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBound.Regressions.zero_numerator

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBound.Regressions.tiny_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBound.Regressions.tiny_positive

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBound.Regressions.greatest_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBound.Regressions.greatest_finite

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBound.Regressions.one_unit_above_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBound.Regressions.one_unit_above_maximum
