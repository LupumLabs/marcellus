import Navier.Arithmetic.TransportFace

open Aeneas Aeneas.Std Result NavierArithmeticSource
open reference.operations reference.transport
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.TransportFace
open Navier.Semantics.BinaryEncoding Navier.Semantics.MagnitudeRounding
open Navier.Semantics.NearestRounding Navier.Semantics.TransportFace

namespace Navier.SourceProofs.Arithmetic.TransportFaceRegressions

set_option exponentiation.threshold 8192

private def Returned (rr lr lv rv l r : Std.U64) (expected : Outcome) : Prop :=
  ∃ a b c d e f returned,
    FiniteBinary64.from_bits rr = ok (some a) ∧ FiniteBinary64.from_bits lr = ok (some b) ∧
    FiniteBinary64.from_bits lv = ok (some c) ∧ FiniteBinary64.from_bits rv = ok (some d) ∧
    FiniteBinary64.from_bits l = ok (some e) ∧ FiniteBinary64.from_bits r = ok (some f) ∧
    face a b c d e f = ok returned ∧ ValidReturn returned ∧ outcome returned = expected

private theorem face_case (rr lr lv rv l r : Std.U64) (expected : Outcome)
    (hrr : Word.exponent rr < 2047) (hlr : Word.exponent lr < 2047)
    (hlv : Word.exponent lv < 2047) (hrv : Word.exponent rv < 2047)
    (hl : Word.exponent l < 2047) (hr : Word.exponent r < 2047)
    (wanted : Evaluates ⟨rr.val, lr.val, lv.val, rv.val, l.val, r.val⟩ expected) :
    Returned rr lr lv rv l r expected := by
  obtain ⟨a, b, c, d, e, f, returned, ha, hb, hc, hd, he, hf, call, valid, meaning⟩ :=
    face_admitted rr lr lv rv l r hrr hlr hlv hrv hl hr
  exact ⟨a, b, c, d, e, f, returned, ha, hb, hc, hd, he, hf, call, valid,
    Navier.Semantics.TransportFace.unique meaning wanted⟩

private theorem product_case (left right : Std.U64) (word : Nat)
    (hl : Word.exponent left < 2047) (hr : Word.exponent right < 2047)
    (rounded : Rounded .binary64 (negativeBit .binary64 left.val != negativeBit .binary64 right.val)
      (Word.magnitude left * Word.magnitude right) word) :
    Navier.Semantics.FiniteMultiplication.Product left.val right.val word :=
  ⟨left.hBounds, right.hBounds, Word.magnitude left, Word.magnitude right,
    decoded_word left hl, decoded_word right hr, rounded⟩

private theorem combine_case (operation : Navier.Semantics.FiniteAddition.Operation) (left right : Std.U64) (word : Nat)
    (hl : Word.exponent left < 2047) (hr : Word.exponent right < 2047)
    (rounded : Navier.Semantics.FiniteAddition.RoundedSum (negativeBit .binary64 left.val)
      (Navier.Semantics.FiniteAddition.rightNegative operation (negativeBit .binary64 right.val))
      (Word.magnitude left) (Word.magnitude right) word) :
    Navier.Semantics.FiniteAddition.Evaluates operation left.val right.val word :=
  ⟨left.hBounds, right.hBounds, Word.magnitude left, Word.magnitude right,
    decoded_word left hl, decoded_word right hr, rounded⟩

private theorem rounded_at (negative : Bool) (number word highest index : Nat)
    (magnitude : Magnitude number highest) (within : highest ≤ 3171)
    (nearest : NearestEven number (denominator .binary64 highest) index)
    (encoded : word = bits .binary64 negative (scale .binary64 highest) index) :
    Rounded .binary64 negative number word := by
  refine ⟨highest, magnitude, ?_⟩
  have bound : ¬highest > normalFloor .binary64 + Format.maxScale .binary64 := by
    norm_num [normalFloor, minimumShift, Format.fractionBits, Format.maxScale]
    exact within
  exact (if_neg bound).mpr ⟨index, nearest, encoded⟩

private theorem products_before_flux_right_product : Navier.Semantics.FiniteMultiplication.Product 4607182418833571840 4607182418732908544 4607182418800017408 := by
  apply product_case 4607182418833571840#u64 4607182418732908544#u64 4607182418800017408 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  apply rounded_at _ _ _ 2147 9007199254740992
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem products_before_flux_left_product : Navier.Semantics.FiniteMultiplication.Product 4607182418800017408 4607182418800017408 4607182418800017408 := by
  apply product_case 4607182418800017408#u64 4607182418800017408#u64 4607182418800017408 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  apply rounded_at _ _ _ 2148 4503599627370496
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem products_before_flux_flux : Navier.Semantics.FiniteAddition.Evaluates .subtract 4607182418800017408 4607182418800017408 0 := by
  apply combine_case .subtract 4607182418800017408#u64 4607182418800017408#u64 0 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  unfold Navier.Semantics.FiniteAddition.RoundedSum
  apply rounded_at _ _ _ 0 0
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem products_before_flux_left_update : Navier.Semantics.FiniteAddition.Evaluates .subtract 0 0 0 := by
  apply combine_case .subtract 0#u64 0#u64 0 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  unfold Navier.Semantics.FiniteAddition.RoundedSum
  apply rounded_at _ _ _ 0 0
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem products_before_flux_right_update : Navier.Semantics.FiniteAddition.Evaluates .add 0 0 0 := by
  apply combine_case .add 0#u64 0#u64 0 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  unfold Navier.Semantics.FiniteAddition.RoundedSum
  apply rounded_at _ _ _ 0 0
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem no_reassociation_left_product : Navier.Semantics.FiniteMultiplication.Product 4363988038922010624 4607182418800017408 4363988038922010624 := by
  apply product_case 4363988038922010624#u64 4607182418800017408#u64 4363988038922010624 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  apply rounded_at _ _ _ 2094 4503599627370496
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem no_reassociation_flux : Navier.Semantics.FiniteAddition.Evaluates .subtract 4607182418800017408 4363988038922010624 4607182418800017408 := by
  apply combine_case .subtract 4607182418800017408#u64 4363988038922010624#u64 4607182418800017408 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  unfold Navier.Semantics.FiniteAddition.RoundedSum
  apply rounded_at _ _ _ 2147 9007199254740992
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem no_reassociation_right_update : Navier.Semantics.FiniteAddition.Evaluates .add 0 4607182418800017408 4607182418800017408 := by
  apply combine_case .add 0#u64 4607182418800017408#u64 4607182418800017408 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  unfold Navier.Semantics.FiniteAddition.RoundedSum
  apply rounded_at _ _ _ 2148 4503599627370496
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem signed_zero_right_product : Navier.Semantics.FiniteMultiplication.Product 9223372036854775808 4607182418800017408 9223372036854775808 := by
  apply product_case 9223372036854775808#u64 4607182418800017408#u64 9223372036854775808 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  apply rounded_at _ _ _ 0 0
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem signed_zero_left_product : Navier.Semantics.FiniteMultiplication.Product 0 4607182418800017408 0 := by
  apply product_case 0#u64 4607182418800017408#u64 0 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  apply rounded_at _ _ _ 0 0
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem signed_zero_flux : Navier.Semantics.FiniteAddition.Evaluates .subtract 9223372036854775808 0 9223372036854775808 := by
  apply combine_case .subtract 9223372036854775808#u64 0#u64 9223372036854775808 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  unfold Navier.Semantics.FiniteAddition.RoundedSum
  apply rounded_at _ _ _ 0 0
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem signed_zero_left_update : Navier.Semantics.FiniteAddition.Evaluates .subtract 9223372036854775808 9223372036854775808 0 := by
  apply combine_case .subtract 9223372036854775808#u64 9223372036854775808#u64 0 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  unfold Navier.Semantics.FiniteAddition.RoundedSum
  apply rounded_at _ _ _ 0 0
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem signed_zero_right_update : Navier.Semantics.FiniteAddition.Evaluates .add 9223372036854775808 9223372036854775808 9223372036854775808 := by
  apply combine_case .add 9223372036854775808#u64 9223372036854775808#u64 9223372036854775808 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  unfold Navier.Semantics.FiniteAddition.RoundedSum
  apply rounded_at _ _ _ 0 0
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem tiny_flux_right_product : Navier.Semantics.FiniteMultiplication.Product 4607182418800017408 1 1 := by
  apply product_case 4607182418800017408#u64 1#u64 1 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  apply rounded_at _ _ _ 1074 1
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem tiny_flux_left_product : Navier.Semantics.FiniteMultiplication.Product 0 0 0 := by
  apply product_case 0#u64 0#u64 0 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  apply rounded_at _ _ _ 0 0
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem tiny_flux_flux : Navier.Semantics.FiniteAddition.Evaluates .subtract 1 0 1 := by
  apply combine_case .subtract 1#u64 0#u64 1 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  unfold Navier.Semantics.FiniteAddition.RoundedSum
  apply rounded_at _ _ _ 1074 1
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem tiny_flux_left_update : Navier.Semantics.FiniteAddition.Evaluates .subtract 1 1 0 := by
  apply combine_case .subtract 1#u64 1#u64 0 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  unfold Navier.Semantics.FiniteAddition.RoundedSum
  apply rounded_at _ _ _ 0 0
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem tiny_flux_right_update : Navier.Semantics.FiniteAddition.Evaluates .add 1 1 2 := by
  apply combine_case .add 1#u64 1#u64 2 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  unfold Navier.Semantics.FiniteAddition.RoundedSum
  apply rounded_at _ _ _ 1075 2
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem right_product_overflow_right_product : Navier.Semantics.FiniteMultiplication.Product 9218868437227405311 4611686018427387904 9218868437227405312 := by
  apply product_case 9218868437227405311#u64 4611686018427387904#u64 9218868437227405312 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  refine ⟨3172, ?_, ?_⟩
  all_goals norm_num [Magnitude, normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
    Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem flux_overflow_right_product : Navier.Semantics.FiniteMultiplication.Product 9218868437227405311 4607182418800017408 9218868437227405311 := by
  apply product_case 9218868437227405311#u64 4607182418800017408#u64 9218868437227405311 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  apply rounded_at _ _ _ 3171 9007199254740991
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem flux_overflow_left_product : Navier.Semantics.FiniteMultiplication.Product 9218868437227405311 13830554455654793216 18442240474082181119 := by
  apply product_case 9218868437227405311#u64 13830554455654793216#u64 18442240474082181119 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  apply rounded_at _ _ _ 3171 9007199254740991
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem flux_overflow_flux : Navier.Semantics.FiniteAddition.Evaluates .subtract 9218868437227405311 18442240474082181119 9218868437227405312 := by
  apply combine_case .subtract 9218868437227405311#u64 18442240474082181119#u64 9218868437227405312 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  unfold Navier.Semantics.FiniteAddition.RoundedSum
  refine ⟨3172, ?_, ?_⟩
  all_goals norm_num [Magnitude, normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
    Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem left_accumulator_overflow_flux : Navier.Semantics.FiniteAddition.Evaluates .subtract 9218868437227405311 0 9218868437227405311 := by
  apply combine_case .subtract 9218868437227405311#u64 0#u64 9218868437227405311 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  unfold Navier.Semantics.FiniteAddition.RoundedSum
  apply rounded_at _ _ _ 3171 9007199254740991
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem left_accumulator_overflow_left_update : Navier.Semantics.FiniteAddition.Evaluates .subtract 18442240474082181119 9218868437227405311 18442240474082181120 := by
  apply combine_case .subtract 18442240474082181119#u64 9218868437227405311#u64 18442240474082181120 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  unfold Navier.Semantics.FiniteAddition.RoundedSum
  refine ⟨3172, ?_, ?_⟩
  all_goals norm_num [Magnitude, normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
    Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem right_accumulator_overflow_left_update : Navier.Semantics.FiniteAddition.Evaluates .subtract 9218868437227405311 9218868437227405311 0 := by
  apply combine_case .subtract 9218868437227405311#u64 9218868437227405311#u64 0 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  unfold Navier.Semantics.FiniteAddition.RoundedSum
  apply rounded_at _ _ _ 0 0
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem right_accumulator_overflow_right_update : Navier.Semantics.FiniteAddition.Evaluates .add 9218868437227405311 9218868437227405311 9218868437227405312 := by
  apply combine_case .add 9218868437227405311#u64 9218868437227405311#u64 9218868437227405312 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  unfold Navier.Semantics.FiniteAddition.RoundedSum
  refine ⟨3172, ?_, ?_⟩
  all_goals norm_num [Magnitude, normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
    Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem rounded_inventory_loss_flux : Navier.Semantics.FiniteAddition.Evaluates .subtract 4607182418800017408 0 4607182418800017408 := by
  apply combine_case .subtract 4607182418800017408#u64 0#u64 4607182418800017408 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  unfold Navier.Semantics.FiniteAddition.RoundedSum
  apply rounded_at _ _ _ 2148 4503599627370496
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

private theorem rounded_inventory_loss_right_update : Navier.Semantics.FiniteAddition.Evaluates .add 4850376798678024192 4607182418800017408 4850376798678024192 := by
  apply combine_case .add 4850376798678024192#u64 4607182418800017408#u64 4850376798678024192 (by norm_num [Word.exponent]) (by norm_num [Word.exponent])
  unfold Navier.Semantics.FiniteAddition.RoundedSum
  apply rounded_at _ _ _ 2202 4503599627370496
  all_goals norm_num [Magnitude, NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift,
    Format.fractionBits, Format.hidden, Format.signBit, bits, magnitudeBits, negativeBit,
    Word.magnitude, Word.exponent, Word.fraction, Navier.Semantics.FiniteAddition.exactSum,
    Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
    Navier.Semantics.FiniteAddition.rightNegative]

theorem products_before_flux : Returned 4607182418833571840#u64 4607182418800017408#u64 4607182418732908544#u64 4607182418800017408#u64 0#u64 0#u64 (.success ⟨0, 0, 0⟩) := by
  apply face_case _ _ _ _ _ _ _ <;> try norm_num [Word.exponent]
  unfold Evaluates Multiply Combine Continue
  refine ⟨4607182418800017408, products_before_flux_right_product, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨4607182418800017408, products_before_flux_left_product, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨0, products_before_flux_flux, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨0, products_before_flux_left_update, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨0, products_before_flux_right_update, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  rfl

theorem no_reassociation : Returned 4607182418800017408#u64 4363988038922010624#u64 4607182418800017408#u64 4607182418800017408#u64 4607182418800017408#u64 0#u64 (.success ⟨4607182418800017408, 0, 4607182418800017408⟩) := by
  apply face_case _ _ _ _ _ _ _ <;> try norm_num [Word.exponent]
  unfold Evaluates Multiply Combine Continue
  refine ⟨4607182418800017408, products_before_flux_left_product, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨4363988038922010624, no_reassociation_left_product, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨4607182418800017408, no_reassociation_flux, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨0, products_before_flux_flux, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨4607182418800017408, no_reassociation_right_update, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  rfl

theorem signed_zero : Returned 9223372036854775808#u64 0#u64 4607182418800017408#u64 4607182418800017408#u64 9223372036854775808#u64 9223372036854775808#u64 (.success ⟨9223372036854775808, 0, 9223372036854775808⟩) := by
  apply face_case _ _ _ _ _ _ _ <;> try norm_num [Word.exponent]
  unfold Evaluates Multiply Combine Continue
  refine ⟨9223372036854775808, signed_zero_right_product, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨0, signed_zero_left_product, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨9223372036854775808, signed_zero_flux, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨0, signed_zero_left_update, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨9223372036854775808, signed_zero_right_update, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  rfl

theorem tiny_flux : Returned 4607182418800017408#u64 0#u64 1#u64 0#u64 1#u64 1#u64 (.success ⟨1, 0, 2⟩) := by
  apply face_case _ _ _ _ _ _ _ <;> try norm_num [Word.exponent]
  unfold Evaluates Multiply Combine Continue
  refine ⟨1, tiny_flux_right_product, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨0, tiny_flux_left_product, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨1, tiny_flux_flux, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨0, tiny_flux_left_update, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨2, tiny_flux_right_update, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  rfl

theorem right_product_overflow : Returned 9218868437227405311#u64 9218868437227405311#u64 4611686018427387904#u64 4611686018427387904#u64 0#u64 0#u64 (.overflow .rightProduct) := by
  apply face_case _ _ _ _ _ _ _ <;> try norm_num [Word.exponent]
  unfold Evaluates Multiply Combine Continue
  exact ⟨9218868437227405312, right_product_overflow_right_product, Or.inr ⟨by constructor <;> decide, rfl⟩⟩

theorem left_product_overflow : Returned 0#u64 9218868437227405311#u64 0#u64 4611686018427387904#u64 0#u64 0#u64 (.overflow .leftProduct) := by
  apply face_case _ _ _ _ _ _ _ <;> try norm_num [Word.exponent]
  unfold Evaluates Multiply Combine Continue
  refine ⟨0, tiny_flux_left_product, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  exact ⟨9218868437227405312, right_product_overflow_right_product, Or.inr ⟨by constructor <;> decide, rfl⟩⟩

theorem flux_overflow : Returned 9218868437227405311#u64 9218868437227405311#u64 4607182418800017408#u64 13830554455654793216#u64 0#u64 0#u64 (.overflow .flux) := by
  apply face_case _ _ _ _ _ _ _ <;> try norm_num [Word.exponent]
  unfold Evaluates Multiply Combine Continue
  refine ⟨9218868437227405311, flux_overflow_right_product, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨18442240474082181119, flux_overflow_left_product, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  exact ⟨9218868437227405312, flux_overflow_flux, Or.inr ⟨by constructor <;> decide, rfl⟩⟩

theorem left_accumulator_overflow : Returned 9218868437227405311#u64 0#u64 4607182418800017408#u64 0#u64 18442240474082181119#u64 9218868437227405311#u64 (.overflow .leftAccumulator) := by
  apply face_case _ _ _ _ _ _ _ <;> try norm_num [Word.exponent]
  unfold Evaluates Multiply Combine Continue
  refine ⟨9218868437227405311, flux_overflow_right_product, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨0, tiny_flux_left_product, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨9218868437227405311, left_accumulator_overflow_flux, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  exact ⟨18442240474082181120, left_accumulator_overflow_left_update, Or.inr ⟨by constructor <;> decide, rfl⟩⟩

theorem right_accumulator_overflow : Returned 9218868437227405311#u64 0#u64 4607182418800017408#u64 0#u64 9218868437227405311#u64 9218868437227405311#u64 (.overflow .rightAccumulator) := by
  apply face_case _ _ _ _ _ _ _ <;> try norm_num [Word.exponent]
  unfold Evaluates Multiply Combine Continue
  refine ⟨9218868437227405311, flux_overflow_right_product, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨0, tiny_flux_left_product, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨9218868437227405311, left_accumulator_overflow_flux, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨0, right_accumulator_overflow_left_update, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  exact ⟨9218868437227405312, right_accumulator_overflow_right_update, Or.inr ⟨by constructor <;> decide, rfl⟩⟩

theorem rounded_inventory_loss : Returned 4607182418800017408#u64 0#u64 4607182418800017408#u64 0#u64 4607182418800017408#u64 4850376798678024192#u64 (.success ⟨4607182418800017408, 0, 4850376798678024192⟩) := by
  apply face_case _ _ _ _ _ _ _ <;> try norm_num [Word.exponent]
  unfold Evaluates Multiply Combine Continue
  refine ⟨4607182418800017408, products_before_flux_left_product, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨0, tiny_flux_left_product, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨4607182418800017408, rounded_inventory_loss_flux, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨0, products_before_flux_flux, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  refine ⟨4850376798678024192, rounded_inventory_loss_right_update, Or.inl ⟨by constructor <;> decide, ?_⟩⟩
  rfl

end Navier.SourceProofs.Arithmetic.TransportFaceRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFaceRegressions.products_before_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFaceRegressions.products_before_flux

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFaceRegressions.no_reassociation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFaceRegressions.no_reassociation

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFaceRegressions.signed_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFaceRegressions.signed_zero

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFaceRegressions.tiny_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFaceRegressions.tiny_flux

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFaceRegressions.right_product_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFaceRegressions.right_product_overflow

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFaceRegressions.left_product_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFaceRegressions.left_product_overflow

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFaceRegressions.flux_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFaceRegressions.flux_overflow

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFaceRegressions.left_accumulator_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFaceRegressions.left_accumulator_overflow

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFaceRegressions.right_accumulator_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFaceRegressions.right_accumulator_overflow

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFaceRegressions.rounded_inventory_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFaceRegressions.rounded_inventory_loss
