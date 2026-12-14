import Navier.Arithmetic.UpperBoundSearch

/-! Named boundaries for the actual bounded division and square-root searches. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Arithmetic.UpperBoundSearch
open Navier.SourceProofs.Handoff.Rounding

namespace Navier.SourceProofs.Arithmetic.UpperBoundSearch.Regressions

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

theorem zero_over_zero :
    reference.observation.upper.UpperBound.divide ⟨0#u64⟩ ⟨0#u64⟩ = ok (.Err .ZeroDenominator) :=
  divide_zero _

theorem divide_by_one (word : Std.U64) (finite : FiniteWord word) :
    reference.observation.upper.UpperBound.divide ⟨word⟩ ⟨0x3ff0000000000000#u64⟩ =
      ok (.Ok ⟨word⟩) := by
  apply divide_from_least _ _ word finite (by unfold FiniteWord; decide) (by decide)
  have one_value : Word.magnitude 0x3ff0000000000000#u64 = 2 ^ 1074 := by
    norm_num [Word.magnitude, Word.exponent, Word.fraction]
  change LeastAt (fun candidate => Word.magnitude candidate * Word.magnitude 0x3ff0000000000000#u64)
    (productUnits word) word
  rw [one_value]
  refine ⟨finite, Nat.le_refl _, ?_⟩
  intro candidate candidate_finite before
  exact Nat.mul_lt_mul_of_pos_right
    (magnitude_strict_mono candidate word candidate_finite finite before) (Nat.two_pow_pos 1074)

theorem maximum_over_one :
    reference.observation.upper.UpperBound.divide
      ⟨reference.observation.upper.MAX_FINITE_BITS⟩ ⟨0x3ff0000000000000#u64⟩ =
      ok (.Ok ⟨reference.observation.upper.MAX_FINITE_BITS⟩) :=
  divide_by_one _ maximum_finite

theorem zero_over_smallest :
    reference.observation.upper.UpperBound.divide ⟨0#u64⟩ ⟨1#u64⟩ = ok (.Ok ⟨0#u64⟩) := by
  apply divide_from_least _ _ 0#u64 (by unfold FiniteWord; decide)
    (by unfold FiniteWord; decide) (by decide)
  refine ⟨by unfold FiniteWord; decide, ?_, ?_⟩
  · norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction]
  · intro candidate _ before
    scalar_tac

theorem smallest_over_two :
    reference.observation.upper.UpperBound.divide ⟨1#u64⟩ ⟨0x4000000000000000#u64⟩ =
      ok (.Ok ⟨1#u64⟩) := by
  apply divide_from_least _ _ 1#u64 (by unfold FiniteWord; decide)
    (by unfold FiniteWord; decide) (by decide)
  apply least_from_predecessor _ _ 1#u64 0#u64
    (fun a b fa fb order => Nat.mul_le_mul_right _ (magnitude_mono a b fa fb order))
    (by unfold FiniteWord; decide) (by unfold FiniteWord; decide) (by decide)
  · norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction]
  · norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction]

theorem maximum_over_half :
    reference.observation.upper.UpperBound.divide
      ⟨reference.observation.upper.MAX_FINITE_BITS⟩ ⟨0x3fe0000000000000#u64⟩ =
      ok (.Err .Overflow) := by
  apply (divide_overflow_iff _ _ maximum_finite (by unfold FiniteWord; decide) (by decide)).mpr
  norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction,
    reference.observation.upper.MAX_FINITE_BITS]

theorem sqrt_zero :
    reference.observation.upper.UpperBound.sqrt ⟨0#u64⟩ = ok (.Ok ⟨0#u64⟩) := by
  apply sqrt_from_least _ 0#u64 (by unfold FiniteWord; decide)
  refine ⟨by unfold FiniteWord; decide, ?_, ?_⟩
  · norm_num [productUnits, squareValue, Word.magnitude, Word.exponent, Word.fraction]
  · intro candidate _ before
    scalar_tac

theorem sqrt_one :
    reference.observation.upper.UpperBound.sqrt ⟨0x3ff0000000000000#u64⟩ =
      ok (.Ok ⟨0x3ff0000000000000#u64⟩) := by
  apply sqrt_from_least _ 0x3ff0000000000000#u64 (by unfold FiniteWord; decide)
  apply least_from_predecessor _ _ 0x3ff0000000000000#u64 0x3fefffffffffffff#u64
    square_monotone (by unfold FiniteWord; decide) (by unfold FiniteWord; decide) (by decide)
  · norm_num [productUnits, squareValue, Word.magnitude, Word.exponent, Word.fraction]
  · norm_num [productUnits, squareValue, Word.magnitude, Word.exponent, Word.fraction]

theorem sqrt_four :
    reference.observation.upper.UpperBound.sqrt ⟨0x4010000000000000#u64⟩ =
      ok (.Ok ⟨0x4000000000000000#u64⟩) := by
  apply sqrt_from_least _ 0x4000000000000000#u64 (by unfold FiniteWord; decide)
  apply least_from_predecessor _ _ 0x4000000000000000#u64 0x3fffffffffffffff#u64
    square_monotone (by unfold FiniteWord; decide) (by unfold FiniteWord; decide) (by decide)
  · norm_num [productUnits, squareValue, Word.magnitude, Word.exponent, Word.fraction]
  · norm_num [productUnits, squareValue, Word.magnitude, Word.exponent, Word.fraction]

theorem sqrt_smallest :
    reference.observation.upper.UpperBound.sqrt ⟨1#u64⟩ = ok (.Ok ⟨0x1e60000000000000#u64⟩) := by
  apply sqrt_from_least _ 0x1e60000000000000#u64 (by unfold FiniteWord; decide)
  apply least_from_predecessor _ _ 0x1e60000000000000#u64 0x1e5fffffffffffff#u64
    square_monotone (by unfold FiniteWord; decide) (by unfold FiniteWord; decide) (by decide)
  · norm_num [productUnits, squareValue, Word.magnitude, Word.exponent, Word.fraction]
  · norm_num [productUnits, squareValue, Word.magnitude, Word.exponent, Word.fraction]

theorem sqrt_maximum :
    reference.observation.upper.UpperBound.sqrt ⟨reference.observation.upper.MAX_FINITE_BITS⟩ =
      ok (.Ok ⟨0x5ff0000000000000#u64⟩) := by
  apply sqrt_from_least _ 0x5ff0000000000000#u64 maximum_finite
  apply least_from_predecessor _ _ 0x5ff0000000000000#u64 0x5fefffffffffffff#u64
    square_monotone (by unfold FiniteWord; decide) (by unfold FiniteWord; decide) (by decide)
  · norm_num [productUnits, squareValue, Word.magnitude, Word.exponent, Word.fraction,
      reference.observation.upper.MAX_FINITE_BITS]
  · norm_num [productUnits, squareValue, Word.magnitude, Word.exponent, Word.fraction,
      reference.observation.upper.MAX_FINITE_BITS]

theorem equality_before_exhaustion (value : Std.U64 → Nat) (number : Nat) (word : Std.U64)
    (least : LeastAt value number word) :
    SearchInvariant value number { start := 0#i32, «end» := 63#i32 } word word := by
  refine ⟨rfl, by decide, by decide, Nat.le_refl _, least.1, ?_, least.2.1, least.2.2⟩
  norm_num [remaining]

theorem equality_at_exhaustion (value : Std.U64 → Nat) (number : Nat) (word : Std.U64)
    (least : LeastAt value number word) :
    SearchInvariant value number { start := 63#i32, «end» := 63#i32 } word word := by
  refine ⟨rfl, by decide, by decide, Nat.le_refl _, least.1, ?_, least.2.1, least.2.2⟩
  norm_num [remaining]

end Navier.SourceProofs.Arithmetic.UpperBoundSearch.Regressions

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundSearch.Regressions.divide_by_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundSearch.Regressions.divide_by_one

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundSearch.Regressions.maximum_over_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundSearch.Regressions.maximum_over_half

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundSearch.Regressions.sqrt_smallest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundSearch.Regressions.sqrt_smallest

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundSearch.Regressions.sqrt_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundSearch.Regressions.sqrt_maximum
