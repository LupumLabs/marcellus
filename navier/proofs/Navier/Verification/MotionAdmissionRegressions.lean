import Navier.Verification.MotionAdmission

/-! Regressions for constructor admission boundaries and refusal order. -/
namespace Navier.Verification.MotionAdmissionRegressions

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open reference.history
open Navier.SourceProofs
open Navier.SourceProofs.Inventory
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.Verification.MotionAdmission

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 16384

theorem positive_zero_length_priority (velocityBits : Std.U64) :
    refusal 0#u64 velocityBits = some .ZeroCircumference := by
  apply refusal_zero_length
  · exact Word.signed_zeros_admitted.1
  · rfl

theorem negative_zero_length_priority (velocityBits : Std.U64) :
    refusal 9223372036854775808#u64 velocityBits = some .ZeroCircumference := by
  apply refusal_zero_length
  · exact Word.signed_zeros_admitted.2.1
  · rfl

theorem zero_before_invalid_velocity :
    refusal 0#u64 0x7ff0000000000000#u64 = some .ZeroCircumference :=
  positive_zero_length_priority _

theorem negative_finite_length_priority (velocityBits : Std.U64) :
    refusal 0xbff0000000000000#u64 velocityBits = some (.Negative .Circumference) := by
  apply refusal_negative_length
  · norm_num [Word.exponent]
  · norm_num [Word.Admitted, Word.exponent, Word.fraction]

theorem negative_infinity_length_priority (velocityBits : Std.U64) :
    refusal 0xfff0000000000000#u64 velocityBits = some (.Nonfinite .Circumference) := by
  apply refusal_nonfinite_length
  norm_num [Word.exponent]

theorem nan_length_priority (velocityBits : Std.U64) :
    refusal 0x7ff8000000000001#u64 velocityBits = some (.Nonfinite .Circumference) := by
  apply refusal_nonfinite_length
  norm_num [Word.exponent]

theorem positive_length_invalid_velocity :
    refusal 0x3ff0000000000000#u64 0x7ff0000000000000#u64 =
      some (.Nonfinite .CarrierVelocity) := by
  apply refusal_nonfinite_velocity
  · norm_num [Word.Admitted, Word.exponent]
  · norm_num [Word.magnitude, Word.exponent, Word.fraction]
  · norm_num [Word.exponent]

theorem positive_zero_velocity_decoder :
    NavierArithmeticSource.binary64.Finite.from_bits 0#u64 =
      ok (some ⟨⟨0#u64, 0#usize⟩, false⟩) := by rfl

theorem negative_zero_velocity_decoder :
    NavierArithmeticSource.binary64.Finite.from_bits 0x8000000000000000#u64 =
      ok (some ⟨⟨0#u64, 0#usize⟩, false⟩) := by rfl

theorem negative_velocity_decoder :
    ∃ velocity, NavierArithmeticSource.binary64.Finite.from_bits 0xbff0000000000000#u64 =
      ok (some velocity) ∧
      DecodedProduct.scaledMagnitude velocity.magnitude = 2 ^ 1074 ∧ velocity.negative = true := by
  obtain ⟨velocity, called, decoded, _⟩ := velocity_decoder_admitted 0xbff0000000000000#u64
    (by norm_num [Word.exponent])
  have magnitude : DecodedProduct.scaledMagnitude velocity.magnitude = 2 ^ 1074 := by
    change velocity.magnitude.significand.val * 2 ^ velocity.magnitude.shift.val = _
    rw [decoded.1.2.1, unsigned_magnitude]
    norm_num [Word.magnitude, Word.exponent, Word.fraction]
  have nonzero : velocity.magnitude.significand.val ≠ 0 := by
    intro zero
    simp only [DecodedProduct.scaledMagnitude, zero, zero_mul] at magnitude
    have positive := Nat.two_pow_pos 1074
    omega
  refine ⟨velocity, called, magnitude, ?_⟩
  rw [decoded.2]
  exact decide_eq_true ⟨by decide, nonzero⟩

theorem minimum_subnormal_words_admitted : WordsAdmitted 1#u64 0#u64 := by
  constructor
  · norm_num [Word.Admitted, Word.exponent]
  · constructor
    · norm_num [Word.magnitude, Word.exponent, Word.fraction]
    · norm_num [Word.exponent]

theorem maximum_finite_words_admitted :
    WordsAdmitted 0x7fefffffffffffff#u64 0xffefffffffffffff#u64 := by
  constructor
  · norm_num [Word.Admitted, Word.exponent]
  · constructor
    · norm_num [Word.magnitude, Word.exponent, Word.fraction]
    · norm_num [Word.exponent]

theorem minimum_subnormal_decoding :
    ∃ value length,
      reference.history.nonnegative 1#u64 .Circumference = ok (.Ok value) ∧
      NavierArithmeticSource.reference.history.decoded 33#usize value .Circumference =
        ok (.Ok length) ∧ denote length = 1 := by
  obtain ⟨value, length, first, second, _, exact_value⟩ := circumference_decoding_success 1#u64
    minimum_subnormal_words_admitted.1
  exact ⟨value, length, first, second, exact_value⟩

theorem maximum_finite_decoding :
    ∃ value length,
      reference.history.nonnegative 0x7fefffffffffffff#u64 .Circumference = ok (.Ok value) ∧
      NavierArithmeticSource.reference.history.decoded 33#usize value .Circumference =
        ok (.Ok length) ∧ denote length = (2 ^ 53 - 1) * 2 ^ 2045 := by
  obtain ⟨value, length, first, second, _, exact_value⟩ := circumference_decoding_success
    0x7fefffffffffffff#u64 maximum_finite_words_admitted.1
  refine ⟨value, length, first, second, exact_value.trans ?_⟩
  norm_num [Word.magnitude, Word.exponent, Word.fraction]

theorem minimum_subnormal_scaling (length : reference.Register 33#usize) (unit : denote length = 1) :
    ∃ modulus half,
      NavierArithmeticSource.reference.history.place 66#usize length 1074#usize .Position =
        ok (.Ok modulus) ∧
      NavierArithmeticSource.reference.history.place 66#usize length 1073#usize .Position =
        ok (.Ok half) ∧
      NavierArithmeticSource.reference.NonZeroRegister.new modulus = ok (some modulus) ∧
      denote modulus = 2 ^ 1074 ∧ denote half = 2 ^ 1073 := by
  obtain ⟨modulus, half, first, second, nonzero, mvalue, hvalue, _⟩ :=
    placements_nonzero length (by omega)
  exact ⟨modulus, half, first, second, nonzero,
    by simpa only [unit, one_mul] using mvalue,
    by simpa only [unit, one_mul] using hvalue⟩

theorem actual_positive_zero_length_priority (velocityBits : Std.U64) :
    actual_new 0#u64 velocityBits = ok (.Err .ZeroCircumference) :=
  (actual_new_error_iff _ _ _).mpr (positive_zero_length_priority velocityBits)

theorem actual_negative_zero_length_priority (velocityBits : Std.U64) :
    actual_new 0x8000000000000000#u64 velocityBits = ok (.Err .ZeroCircumference) :=
  (actual_new_error_iff _ _ _).mpr (negative_zero_length_priority velocityBits)

theorem actual_zero_before_invalid_velocity :
    actual_new 0#u64 0x7ff0000000000000#u64 = ok (.Err .ZeroCircumference) :=
  actual_positive_zero_length_priority _

theorem actual_negative_zero_before_invalid_velocity :
    actual_new 0x8000000000000000#u64 0x7ff8000000000001#u64 =
      ok (.Err .ZeroCircumference) :=
  actual_negative_zero_length_priority _

theorem actual_negative_finite_length_priority (velocityBits : Std.U64) :
    actual_new 0xbff0000000000000#u64 velocityBits = ok (.Err (.Negative .Circumference)) :=
  (actual_new_error_iff _ _ _).mpr (negative_finite_length_priority velocityBits)

theorem actual_negative_before_invalid_velocity :
    actual_new 0xbff0000000000000#u64 0x7ff0000000000000#u64 =
      ok (.Err (.Negative .Circumference)) :=
  actual_negative_finite_length_priority _

theorem actual_negative_infinity_length_priority (velocityBits : Std.U64) :
    actual_new 0xfff0000000000000#u64 velocityBits = ok (.Err (.Nonfinite .Circumference)) :=
  (actual_new_error_iff _ _ _).mpr (negative_infinity_length_priority velocityBits)

theorem actual_nan_length_priority (velocityBits : Std.U64) :
    actual_new 0x7ff8000000000001#u64 velocityBits = ok (.Err (.Nonfinite .Circumference)) :=
  (actual_new_error_iff _ _ _).mpr (nan_length_priority velocityBits)

theorem actual_positive_length_invalid_velocity :
    actual_new 0x3ff0000000000000#u64 0x7ff0000000000000#u64 =
      ok (.Err (.Nonfinite .CarrierVelocity)) :=
  (actual_new_error_iff _ _ _).mpr positive_length_invalid_velocity

theorem actual_positive_length_nan_velocity :
    actual_new 0x3ff0000000000000#u64 0xfff8000000000001#u64 =
      ok (.Err (.Nonfinite .CarrierVelocity)) := by
  apply (actual_new_error_iff _ _ _).mpr
  apply refusal_nonfinite_velocity
  · norm_num [Word.Admitted, Word.exponent]
  · norm_num [Word.magnitude, Word.exponent, Word.fraction]
  · norm_num [Word.exponent]

private theorem unit_length_admitted (velocityBits : Std.U64)
    (finite : Word.exponent velocityBits < 2047) :
    WordsAdmitted 0x3ff0000000000000#u64 velocityBits := by
  refine ⟨?_, ?_, finite⟩
  · norm_num [Word.Admitted, Word.exponent]
  · norm_num [Word.magnitude, Word.exponent, Word.fraction]

theorem actual_positive_zero_velocity :
    ∃ motion, actual_new 0x3ff0000000000000#u64 0#u64 = ok (.Ok motion) ∧
      motion.velocity = ⟨⟨0#u64, 0#usize⟩, false⟩ ∧
      Encoding 0x3ff0000000000000#u64 0#u64 motion := by
  obtain ⟨motion, actual, encoding⟩ := actual_new_admitted 0x3ff0000000000000#u64 0#u64
    (unit_length_admitted 0#u64 (by norm_num [Word.exponent]))
  have call := encoding.velocity_call
  rw [positive_zero_velocity_decoder] at call
  have same := Option.some.inj (Result.ok.inj call)
  exact ⟨motion, actual, same.symm, encoding⟩

theorem actual_negative_zero_velocity :
    ∃ motion, actual_new 0x3ff0000000000000#u64 0x8000000000000000#u64 = ok (.Ok motion) ∧
      motion.velocity = ⟨⟨0#u64, 0#usize⟩, false⟩ ∧
      Encoding 0x3ff0000000000000#u64 0x8000000000000000#u64 motion := by
  obtain ⟨motion, actual, encoding⟩ := actual_new_admitted 0x3ff0000000000000#u64 0x8000000000000000#u64
    (unit_length_admitted 0x8000000000000000#u64 (by norm_num [Word.exponent]))
  have call := encoding.velocity_call
  rw [negative_zero_velocity_decoder] at call
  have same := Option.some.inj (Result.ok.inj call)
  exact ⟨motion, actual, same.symm, encoding⟩

theorem actual_negative_velocity :
    ∃ motion, actual_new 0x3ff0000000000000#u64 0xbff0000000000000#u64 = ok (.Ok motion) ∧
      DecodedProduct.scaledMagnitude motion.velocity.magnitude = 2 ^ 1074 ∧
      motion.velocity.negative = true := by
  obtain ⟨velocity, called, magnitude, negative⟩ := negative_velocity_decoder
  obtain ⟨motion, actual, encoding⟩ := actual_new_admitted 0x3ff0000000000000#u64 0xbff0000000000000#u64
    (unit_length_admitted 0xbff0000000000000#u64 (by norm_num [Word.exponent]))
  have call := encoding.velocity_call
  rw [called] at call
  have same := Option.some.inj (Result.ok.inj call)
  exact ⟨motion, actual, same ▸ magnitude, same ▸ negative⟩

theorem actual_minimum_subnormal :
    ∃ motion, actual_new 1#u64 0#u64 = ok (.Ok motion) ∧
      denote motion.length = 1 ∧ denote motion.modulus = 2 ^ 1074 ∧
      denote motion.half_period = 2 ^ 1073 ∧
      PacketDelayTotality.MotionInputs motion := by
  obtain ⟨motion, actual, encoding⟩ := actual_new_admitted _ _
    minimum_subnormal_words_admitted
  have unit : denote motion.length = 1 := encoding.length_value
  refine ⟨motion, actual, unit, ?_, ?_, encoding_motion_inputs _ _ _ encoding⟩
  · simpa only [unit, one_mul] using encoding.modulus_value
  · simpa only [unit, one_mul] using encoding.half_period_value

theorem actual_maximum_finite :
    ∃ motion, actual_new 0x7fefffffffffffff#u64 0xffefffffffffffff#u64 = ok (.Ok motion) ∧
      denote motion.length = (2 ^ 53 - 1) * 2 ^ 2045 ∧
      denote motion.modulus = ((2 ^ 53 - 1) * 2 ^ 2045) * 2 ^ 1074 ∧
      denote motion.half_period = ((2 ^ 53 - 1) * 2 ^ 2045) * 2 ^ 1073 ∧
      motion.velocity.negative = true ∧
      PacketDelayTotality.MotionInputs motion := by
  obtain ⟨motion, actual, encoding⟩ := actual_new_admitted _ _
    maximum_finite_words_admitted
  have length : denote motion.length = (2 ^ 53 - 1) * 2 ^ 2045 := by
    rw [encoding.length_value]
    norm_num [Word.magnitude, Word.exponent, Word.fraction]
  have magnitude : DecodedProduct.scaledMagnitude motion.velocity.magnitude =
      Word.magnitude 0xffefffffffffffff#u64 :=
    encoding.velocity_decoded.1.2.1.trans (unsigned_magnitude _)
  have nonzero : motion.velocity.magnitude.significand.val ≠ 0 := by
    intro zero
    simp only [DecodedProduct.scaledMagnitude, zero, zero_mul] at magnitude
    have positive : 0 < Word.magnitude 0xffefffffffffffff#u64 := by
      norm_num [Word.magnitude, Word.exponent, Word.fraction]
    omega
  refine ⟨motion, actual, length, length ▸ encoding.modulus_value,
    length ▸ encoding.half_period_value, ?_, encoding_motion_inputs _ _ _ encoding⟩
  rw [encoding.velocity_decoded.2]
  exact decide_eq_true ⟨by decide, nonzero⟩

theorem actual_all_raw_capacity_branches_unreachable (lengthBits velocityBits : Std.U64)
    (quantity : HistoryQuantity) :
    actual_new lengthBits velocityBits ≠ ok (.Err (.Capacity quantity)) :=
  actual_new_no_capacity lengthBits velocityBits quantity

end Navier.Verification.MotionAdmissionRegressions
