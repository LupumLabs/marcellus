import Navier.Arithmetic.Rounding
import Navier.Semantics.BinaryEncoding

/-! Validation and packing of source-backed binary lattice points. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.encoding
open Navier.Semantics.BinaryEncoding

namespace Navier.SourceProofs.Arithmetic.Encoding

def format : BinaryFormat → Format
  | .Binary32 => .binary32
  | .Binary64 => .binary64

def negative : Sign → Bool
  | .Positive => false
  | .Negative => true

def wordFormat : BinaryWord → Format
  | .Binary32 _ => .binary32
  | .Binary64 _ => .binary64

def wordBits : BinaryWord → Nat
  | .Binary32 bits => bits.val
  | .Binary64 bits => bits.val

def LatticeValid (lattice : BinaryLattice) : Prop :=
  lattice.scale.val ≤ (format lattice.format).maxScale

def PointValid (point : LatticePoint) : Prop :=
  Valid (format point.lattice.format) point.lattice.scale.val point.significand.val

def Encoded (point : LatticePoint) (sign : Sign) (word : BinaryWord) : Prop :=
  wordFormat word = format point.lattice.format ∧
    wordBits word = bits (format point.lattice.format) (negative sign)
      point.lattice.scale.val point.significand.val

theorem parameters_spec (source : BinaryFormat) :
    ∃ fraction_bits max_scale,
      BinaryFormat.parameters source = ok (fraction_bits, max_scale) ∧
      fraction_bits.val = (format source).fractionBits ∧
      max_scale.val = (format source).maxScale ∧ fraction_bits.val ≤ 52 := by
  cases source
  · exact ⟨23#u32, 253#u16, rfl, rfl, rfl, by decide⟩
  · exact ⟨52#u32, 2045#u16, rfl, rfl, rfl, by decide⟩

theorem lattice_new_spec (source : BinaryFormat) (scale : Std.U16) :
    BinaryLattice.new source scale = ok (if scale.val > (format source).maxScale
      then .Err .Scale else .Ok ⟨source, scale⟩) := by
  obtain ⟨fraction_bits, max_scale, parameters, _, maximum, _⟩ := parameters_spec source
  unfold BinaryLattice.new
  simp! only [parameters, bind_tc_ok]
  have equivalent : scale > max_scale ↔ scale.val > (format source).maxScale := by
    rw [← maximum]
    exact UScalar.lt_equiv _ _
  simp only [equivalent]
  split <;> rfl

theorem point_spec (lattice : BinaryLattice) (significand : Std.U64) :
    BinaryLattice.point lattice significand = ok (
      if significand.val > 2 * (format lattice.format).hidden then .Err .Significand
      else if lattice.scale.val ≠ 0 ∧ significand.val < (format lattice.format).hidden
        then .Err .Unnormalized else .Ok ⟨lattice, significand⟩) := by
  obtain ⟨fraction_bits, max_scale, parameters, fraction_value, _, fraction_bound⟩ :=
    parameters_spec lattice.format
  have hidden_bound : (format lattice.format).hidden < 2 ^ 63 := by
    cases lattice.format <;> norm_num [format, Format.hidden, Format.fractionBits]
  obtain ⟨hidden, shifted, hidden_value, _⟩ := spec_imp_exists
    (Std.U64.ShiftLeft_spec 1#u64 fraction_bits (by omega))
  have hidden_exact : hidden.val = (format lattice.format).hidden := by
    simp only [Nat.shiftLeft_eq, U64.size, U64.numBits] at hidden_value
    change hidden.val = 1 * 2 ^ fraction_bits.val % 2 ^ 64 at hidden_value
    rw [one_mul, fraction_value, ← Format.hidden, Nat.mod_eq_of_lt
      (lt_trans hidden_bound (by decide : 2 ^ 63 < 2 ^ 64))] at hidden_value
    exact hidden_value
  obtain ⟨carry, multiplied, carry_value⟩ := spec_imp_exists
    (Std.U64.mul_spec (x := 2#u64) (y := hidden) (by scalar_tac))
  have carry_exact : carry.val = 2 * (format lattice.format).hidden := by scalar_tac
  unfold BinaryLattice.point
  simp! only [parameters, bind_tc_ok, shifted, multiplied]
  by_cases too_large : significand > carry
  · have rejected : significand.val > 2 * (format lattice.format).hidden := by scalar_tac
    simp [too_large, rejected]
  · have bounded : ¬significand.val > 2 * (format lattice.format).hidden := by scalar_tac
    rw [if_neg too_large, if_neg bounded]
    by_cases zero : lattice.scale = 0#u16
    · have empty : lattice.scale.val = 0 := by scalar_tac
      simp [zero]
    · have nonzero : lattice.scale.val ≠ 0 := by scalar_tac
      have flag : (lattice.scale != 0#u16) = true := by simp [zero]
      rw [flag, if_pos rfl]
      have equivalent : significand < hidden ↔ significand.val < (format lattice.format).hidden := by
        rw [← hidden_exact]
        exact UScalar.lt_equiv _ _
      simp [equivalent, nonzero]
      split <;> simp_all

theorem point_admitted (lattice : BinaryLattice) (significand : Std.U64)
    (valid : Valid (format lattice.format) lattice.scale.val significand.val) :
    BinaryLattice.point lattice significand = ok (.Ok ⟨lattice, significand⟩) := by
  rw [point_spec, if_neg (by have := valid.2.1; omega), if_neg]
  rcases valid.2.2 with zero | lower <;> omega

theorem lattice_new_valid (source : BinaryFormat) (scale : Std.U16) (lattice : BinaryLattice)
    (actual : BinaryLattice.new source scale = ok (.Ok lattice)) : LatticeValid lattice := by
  rw [lattice_new_spec] at actual
  split_ifs at actual with outside <;> simp_all [LatticeValid]
  subst lattice
  exact outside

theorem point_accepted (lattice : BinaryLattice) (significand : Std.U64) (point : LatticePoint)
    (valid : LatticeValid lattice)
    (actual : BinaryLattice.point lattice significand = ok (.Ok point)) : PointValid point := by
  rw [point_spec] at actual
  split_ifs at actual with large low <;> simp_all [PointValid, Valid, LatticeValid]
  subst point
  exact ⟨valid, large, by dsimp only; omega⟩

private theorem sign_word32 (word : Std.U32) (small : word.val < 2 ^ 31) :
    (2147483648#u32 ||| word).val = 2 ^ 31 + word.val := by
  rw [UScalar.val_or]
  exact (Nat.two_pow_add_eq_or_of_lt small 1).symm

private theorem sign_word64 (word : Std.U64) (small : word.val < 2 ^ 63) :
    (9223372036854775808#u64 ||| word).val = 2 ^ 63 + word.val := by
  rw [UScalar.val_or]
  exact (Nat.two_pow_add_eq_or_of_lt small 1).symm

theorem encode_spec (point : LatticePoint) (sign : Sign) (valid : PointValid point) :
    ∃ word, LatticePoint.encode point sign = ok word ∧ Encoded point sign word := by
  obtain ⟨fraction_bits, max_scale, parameters, fraction_value, _, fraction_bound⟩ :=
    parameters_spec point.lattice.format
  have separated := sign_separate valid
  have magnitude_bound : magnitudeBits (format point.lattice.format) point.lattice.scale.val
      point.significand.val < 2 ^ 64 := by
    cases eq : point.lattice.format <;>
      simpa [eq, format, Format.signBit] using lt_trans separated
        (show (format point.lattice.format).signBit < 2 ^ 64 by
          rw [eq]; norm_num [format, Format.signBit])
  have cast_value : (core.convert.num.FromU64U16.from point.lattice.scale).val =
      point.lattice.scale.val := by scalar_tac
  have shift_bound : point.lattice.scale.val * 2 ^ fraction_bits.val < 2 ^ 64 := by
    rw [fraction_value]
    unfold magnitudeBits Format.hidden at magnitude_bound
    omega
  obtain ⟨shifted, shifted_eq, shifted_value, _⟩ := spec_imp_exists
    (Std.U64.ShiftLeft_spec (core.convert.num.FromU64U16.from point.lattice.scale)
      fraction_bits (by omega))
  have shifted_exact : shifted.val = point.lattice.scale.val * (format point.lattice.format).hidden := by
    simp only [Nat.shiftLeft_eq, U64.size, U64.numBits] at shifted_value
    change shifted.val = (core.convert.num.FromU64U16.from point.lattice.scale).val *
      2 ^ fraction_bits.val % 2 ^ 64 at shifted_value
    rw [cast_value, Nat.mod_eq_of_lt shift_bound, fraction_value] at shifted_value
    exact shifted_value
  obtain ⟨magnitude, added, magnitude_value⟩ := spec_imp_exists
    (Std.U64.add_spec (x := shifted) (y := point.significand) (by
      unfold magnitudeBits at magnitude_bound
      rw [← shifted_exact] at magnitude_bound
      scalar_tac))
  have exact_magnitude : magnitude.val = magnitudeBits (format point.lattice.format)
      point.lattice.scale.val point.significand.val := by
    unfold magnitudeBits
    scalar_tac
  unfold LatticePoint.encode
  rw [parameters, bind_tc_ok]
  simp! only [lift, bind_tc_ok, shifted_eq, added]
  cases selected : point.lattice.format with
  | Binary32 =>
    have bounded : magnitude.val < 2 ^ 31 := by
      rw [exact_magnitude]
      simpa [selected, format, Format.signBit] using separated
    have cast_exact : (UScalar.cast .U32 magnitude).val = magnitude.val := by
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      scalar_tac
    cases sign with
    | Positive =>
      refine ⟨.Binary32 (0#u32 ||| UScalar.cast .U32 magnitude), ?_, ?_⟩
      · simp! only [selected, bind_tc_ok, lift]
      · simp [Encoded, wordFormat, wordBits, bits, magnitudeBits, negative, selected,
          format, cast_exact, exact_magnitude]
    | Negative =>
      refine ⟨.Binary32 (2147483648#u32 ||| UScalar.cast .U32 magnitude), ?_, ?_⟩
      · rfl
      · simp only [Encoded, wordFormat, wordBits, bits, negative, ↓reduceIte,
          selected, format, Format.signBit, true_and]
        rw [sign_word32 _ (by rw [cast_exact]; exact bounded), cast_exact, exact_magnitude]
        simp [selected, format]
  | Binary64 =>
    have bounded : magnitude.val < 2 ^ 63 := by
      rw [exact_magnitude]
      simpa [selected, format, Format.signBit] using separated
    cases sign with
    | Positive =>
      refine ⟨.Binary64 (0#u64 ||| magnitude), ?_, ?_⟩
      · rfl
      · simp [Encoded, wordFormat, wordBits, bits, negative, selected, format,
          exact_magnitude]
    | Negative =>
      refine ⟨.Binary64 (9223372036854775808#u64 ||| magnitude), ?_, ?_⟩
      · rfl
      · simp only [Encoded, wordFormat, wordBits, bits, negative, ↓reduceIte,
          selected, format, Format.signBit, true_and]
        rw [sign_word64 _ bounded, exact_magnitude]
        simp [selected, format]

theorem encoded_magnitude (point : LatticePoint) (sign : Sign) (word : BinaryWord)
    (valid : PointValid point) (encoded : Encoded point sign word) :
    wordBits word % (format point.lattice.format).signBit =
      magnitudeBits (format point.lattice.format) point.lattice.scale.val point.significand.val := by
  rw [encoded.2]
  exact bits_magnitude (negative sign) valid

theorem word_to_bits_spec (word : BinaryWord) :
    ∃ raw, BinaryWord.to_bits word = ok raw ∧ raw.val = wordBits word := by
  cases word with
  | Binary32 bits =>
    refine ⟨core.convert.num.FromU64U32.from bits, rfl, ?_⟩
    change (core.convert.num.FromU64U32.from bits).val = bits.val
    scalar_tac
  | Binary64 bits => exact ⟨bits, rfl, rfl⟩

end Navier.SourceProofs.Arithmetic.Encoding

/-- info: 'Navier.SourceProofs.Arithmetic.Encoding.parameters_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Encoding.parameters_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Encoding.lattice_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Encoding.lattice_new_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Encoding.point_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Encoding.point_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Encoding.point_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Encoding.point_admitted

/-- info: 'Navier.SourceProofs.Arithmetic.Encoding.lattice_new_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Encoding.lattice_new_valid

/-- info: 'Navier.SourceProofs.Arithmetic.Encoding.point_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Encoding.point_accepted

/-- info: 'Navier.SourceProofs.Arithmetic.Encoding.encode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Encoding.encode_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Encoding.encoded_magnitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Encoding.encoded_magnitude

/-- info: 'Navier.SourceProofs.Arithmetic.Encoding.word_to_bits_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Encoding.word_to_bits_spec
