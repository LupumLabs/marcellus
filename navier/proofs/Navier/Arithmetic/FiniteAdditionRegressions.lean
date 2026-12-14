import Navier.Arithmetic.FiniteAddition

open Aeneas Aeneas.Std Result NavierArithmeticSource
open reference.operations
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.FiniteAddition
open Navier.Semantics.BinaryEncoding Navier.Semantics.MagnitudeRounding
open Navier.Semantics.NearestRounding Navier.Semantics.FiniteAddition

namespace Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions

set_option exponentiation.threshold 8192

private def call : Operation → FiniteBinary64 → FiniteBinary64 → Result Std.U64
  | .add, left, right => FiniteBinary64.add left right
  | .subtract, left, right => FiniteBinary64.subtract left right

private def Returned (operation : Operation) (left right : Std.U64) (expected : Nat) : Prop :=
  ∃ a b word, FiniteBinary64.from_bits left = ok (some a) ∧
    FiniteBinary64.from_bits right = ok (some b) ∧ call operation a b = ok word ∧ word.val = expected

private theorem operation_case (operation : Operation) (left right : Std.U64) (expected : Nat)
    (left_finite : Word.exponent left < 2047) (right_finite : Word.exponent right < 2047)
    (wanted : RoundedSum (negativeBit .binary64 left.val)
      (rightNegative operation (negativeBit .binary64 right.val))
      (Word.magnitude left) (Word.magnitude right) expected) : Returned operation left right expected := by
  obtain ⟨a, b, word, l, r, actual, result⟩ : ∃ a b word,
      FiniteBinary64.from_bits left = ok (some a) ∧ FiniteBinary64.from_bits right = ok (some b) ∧
      call operation a b = ok word ∧ Evaluates operation left.val right.val word.val := by
    cases operation
    · exact add_admitted left right left_finite right_finite
    · exact subtract_admitted left right left_finite right_finite
  exact ⟨a, b, word, l, r, actual, unique result
    ⟨left.hBounds, right.hBounds, Word.magnitude left, Word.magnitude right,
      decoded_word left left_finite, decoded_word right right_finite, wanted⟩⟩

theorem negative_zero_add : Returned .add 9223372036854775808#u64 9223372036854775808#u64 9223372036854775808 := by
  apply operation_case _ _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  norm_num [RoundedSum, exactSum, signed, resultNegative, rightNegative, negativeBit,
    Format.signBit, Word.magnitude, Word.exponent, Word.fraction]
  refine ⟨0, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨0, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem opposite_zeros : Returned .add 9223372036854775808#u64 0#u64 0 := by
  apply operation_case _ _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  norm_num [RoundedSum, exactSum, signed, resultNegative, rightNegative, negativeBit,
    Format.signBit, Word.magnitude, Word.exponent, Word.fraction]
  refine ⟨0, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨0, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem negative_zero_subtract : Returned .subtract 9223372036854775808#u64 0#u64 9223372036854775808 := by
  apply operation_case _ _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  norm_num [RoundedSum, exactSum, signed, resultNegative, rightNegative, negativeBit,
    Format.signBit, Word.magnitude, Word.exponent, Word.fraction]
  refine ⟨0, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨0, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem zero_subtract_itself : Returned .subtract 9223372036854775808#u64 9223372036854775808#u64 0 := by
  apply operation_case _ _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  norm_num [RoundedSum, exactSum, signed, resultNegative, rightNegative, negativeBit,
    Format.signBit, Word.magnitude, Word.exponent, Word.fraction]
  refine ⟨0, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨0, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem nonzero_cancellation : Returned .add 4607182418800017408#u64 13830554455654793216#u64 0 := by
  apply operation_case _ _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  norm_num [RoundedSum, exactSum, signed, resultNegative, rightNegative, negativeBit,
    Format.signBit, Word.magnitude, Word.exponent, Word.fraction]
  refine ⟨0, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨0, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem addition_tie_even : Returned .add 4607182418800017408#u64 4368491638549381120#u64 4607182418800017408 := by
  apply operation_case _ _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  norm_num [RoundedSum, exactSum, signed, resultNegative, rightNegative, negativeBit,
    Format.signBit, Word.magnitude, Word.exponent, Word.fraction]
  refine ⟨2148, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨4503599627370496, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem addition_tie_odd : Returned .add 4607182418800017409#u64 4368491638549381120#u64 4607182418800017410 := by
  apply operation_case _ _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  norm_num [RoundedSum, exactSum, signed, resultNegative, rightNegative, negativeBit,
    Format.signBit, Word.magnitude, Word.exponent, Word.fraction]
  refine ⟨2148, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨4503599627370498, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem subtraction_tie_up : Returned .subtract 4607182418800017408#u64 4363988038922010624#u64 4607182418800017408 := by
  apply operation_case _ _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  norm_num [RoundedSum, exactSum, signed, resultNegative, rightNegative, negativeBit,
    Format.signBit, Word.magnitude, Word.exponent, Word.fraction]
  refine ⟨2147, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨9007199254740992, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem subtraction_tie_down : Returned .subtract 4607182418800017408#u64 4370743438363066368#u64 4607182418800017406 := by
  apply operation_case _ _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  norm_num [RoundedSum, exactSum, signed, resultNegative, rightNegative, negativeBit,
    Format.signBit, Word.magnitude, Word.exponent, Word.fraction]
  refine ⟨2147, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨9007199254740990, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem smallest_difference : Returned .subtract 4503599627370496#u64 4503599627370495#u64 1 := by
  apply operation_case _ _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  norm_num [RoundedSum, exactSum, signed, resultNegative, rightNegative, negativeBit,
    Format.signBit, Word.magnitude, Word.exponent, Word.fraction]
  refine ⟨1074, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨1, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem negative_difference : Returned .subtract 4607182418800017408#u64 4607182418800017409#u64 13596367275031527424 := by
  apply operation_case _ _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  norm_num [RoundedSum, exactSum, signed, resultNegative, rightNegative, negativeBit,
    Format.signBit, Word.magnitude, Word.exponent, Word.fraction]
  refine ⟨2096, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨4503599627370496, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem overflow_midpoint : Returned .add 9218868437227405311#u64 8975674057349398528#u64 9218868437227405312 := by
  apply operation_case _ _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  norm_num [RoundedSum, exactSum, signed, resultNegative, rightNegative, negativeBit,
    Format.signBit, Word.magnitude, Word.exponent, Word.fraction]
  refine ⟨3171, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨9007199254740992, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem negative_overflow : Returned .subtract 18442240474082181119#u64 9218868437227405311#u64 18442240474082181120 := by
  apply operation_case _ _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  norm_num [RoundedSum, exactSum, signed, resultNegative, rightNegative, negativeBit,
    Format.signBit, Word.magnitude, Word.exponent, Word.fraction]
  refine ⟨3172, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      bits, magnitudeBits, Format.hidden, Format.signBit]

end Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.negative_zero_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.negative_zero_add

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.opposite_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.opposite_zeros

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.negative_zero_subtract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.negative_zero_subtract

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.zero_subtract_itself' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.zero_subtract_itself

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.nonzero_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.nonzero_cancellation

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.addition_tie_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.addition_tie_even

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.addition_tie_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.addition_tie_odd

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.subtraction_tie_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.subtraction_tie_up

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.subtraction_tie_down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.subtraction_tie_down

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.smallest_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.smallest_difference

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.negative_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.negative_difference

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.overflow_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.overflow_midpoint

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.negative_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteAdditionRegressions.negative_overflow
