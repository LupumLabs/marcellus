import Navier.Arithmetic.FiniteMultiplication

open Aeneas Aeneas.Std Result NavierArithmeticSource
open reference.operations
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.FiniteMultiplication
open Navier.Semantics.BinaryEncoding Navier.Semantics.MagnitudeRounding
open Navier.Semantics.NearestRounding Navier.Semantics.FiniteMultiplication

namespace Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions

set_option exponentiation.threshold 4096

private def Returned (left right : Std.U64) (expected : Nat) : Prop :=
  ∃ a b word, FiniteBinary64.from_bits left = ok (some a) ∧
    FiniteBinary64.from_bits right = ok (some b) ∧
    FiniteBinary64.multiply a b = ok word ∧ word.val = expected

private theorem multiply_case (left right : Std.U64) (expected : Nat)
    (left_finite : Word.exponent left < 2047) (right_finite : Word.exponent right < 2047)
    (wanted : Rounded .binary64 (negativeBit .binary64 left.val != negativeBit .binary64 right.val)
      (Word.magnitude left * Word.magnitude right) expected) : Returned left right expected := by
  obtain ⟨a, b, word, l, r, actual, result⟩ := multiply_admitted left right left_finite right_finite
  exact ⟨a, b, word, l, r, actual, unique result
    ⟨left.hBounds, right.hBounds, Word.magnitude left, Word.magnitude right,
      decoded_word left left_finite, decoded_word right right_finite, wanted⟩⟩

theorem negative_zero : Returned 9223372036854775808#u64 4607182418800017408#u64 9223372036854775808 := by
  apply multiply_case _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  have zero : Word.magnitude 9223372036854775808#u64 = 0 := by
    norm_num [Word.magnitude, Word.exponent, Word.fraction]
  rw [zero, zero_mul]
  change Rounded .binary64 true 0 9223372036854775808
  refine ⟨0, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨0, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem two_negative_signs : Returned 9223372036854775808#u64 13830554455654793216#u64 0 := by
  apply multiply_case _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  have zero : Word.magnitude 9223372036854775808#u64 = 0 := by
    norm_num [Word.magnitude, Word.exponent, Word.fraction]
  rw [zero, zero_mul]
  change Rounded .binary64 false 0 0
  refine ⟨0, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨0, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem negative_underflow_tie : Returned 9223372036854775809#u64 4602678819172646912#u64 9223372036854775808 := by
  apply multiply_case _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  change Rounded .binary64 true (1 * (4503599627370496 * 2 ^ 1021)) 9223372036854775808
  refine ⟨1073, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨0, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem subnormal_tie_up : Returned 3#u64 4602678819172646912#u64 2 := by
  apply multiply_case _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  change Rounded .binary64 false (3 * (4503599627370496 * 2 ^ 1021)) 2
  refine ⟨1074, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨2, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem normal_tie_up : Returned 4607182418800017409#u64 4609434218613702656#u64 4609434218613702658 := by
  apply multiply_case _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  change Rounded .binary64 false ((4503599627370497 * 2 ^ 1022) * (6755399441055744 * 2 ^ 1022)) 4609434218613702658
  refine ⟨2148, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨6755399441055746, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem normal_tie_down : Returned 4607182418800017411#u64 4609434218613702656#u64 4609434218613702660 := by
  apply multiply_case _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  change Rounded .binary64 false ((4503599627370499 * 2 ^ 1022) * (6755399441055744 * 2 ^ 1022)) 4609434218613702660
  refine ⟨2148, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨6755399441055748, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem one : Returned 4607182418800017408#u64 4607182418800017408#u64 4607182418800017408 := by
  apply multiply_case _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  change Rounded .binary64 false ((4503599627370496 * 2 ^ 1022) * (4503599627370496 * 2 ^ 1022)) 4607182418800017408
  refine ⟨2148, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨4503599627370496, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

theorem negative_overflow : Returned 18442240474082181119#u64 4611686018427387904#u64 18442240474082181120 := by
  apply multiply_case _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  change Rounded .binary64 true ((9007199254740991 * 2 ^ 2045) * (4503599627370496 * 2 ^ 1023)) 18442240474082181120
  refine ⟨3172, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      bits, magnitudeBits, Format.hidden, Format.signBit]

theorem subnormal_normal_midpoint : Returned 4503599627370496#u64 4607182418800017407#u64 4503599627370496 := by
  apply multiply_case _ _ _ (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  change Rounded .binary64 false (4503599627370496 * (9007199254740991 * 2 ^ 1021)) 4503599627370496
  refine ⟨1125, ?_, ?_⟩
  · norm_num [Magnitude]
  · norm_num only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
      Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
    refine ⟨4503599627370496, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, Format.fractionBits]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits,
        Format.hidden, Format.signBit]

end Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions.negative_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions.negative_zero

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions.two_negative_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions.two_negative_signs

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions.negative_underflow_tie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions.negative_underflow_tie

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions.subnormal_tie_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions.subnormal_tie_up

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions.normal_tie_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions.normal_tie_up

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions.normal_tie_down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions.normal_tie_down

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions.one

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions.negative_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions.negative_overflow

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions.subnormal_normal_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteMultiplicationRegressions.subnormal_normal_midpoint
