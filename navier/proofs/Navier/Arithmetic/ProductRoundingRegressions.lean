import Navier.Arithmetic.ProductRounding

open Aeneas Aeneas.Std Result NavierArithmeticSource
open reference.encoding
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic.Encoding
open Navier.SourceProofs.Arithmetic.ProductRounding
open Navier.SourceProofs.Accumulation (value_set_weight)
open Navier.SourceProofs.Tolerance (value_repeat_zero)
open Navier.Semantics.BinaryEncoding Navier.Semantics.MagnitudeRounding
open Navier.Semantics.NearestRounding

namespace Navier.SourceProofs.Arithmetic.ProductRoundingRegressions

set_option exponentiation.threshold 4096

private def single (limb : Std.Usize) (word : Std.U64) : reference.Register 66#usize :=
  ⟨(Array.repeat 66#usize 0#u64).set limb word⟩

private theorem single_value (limb : Std.Usize) (word : Std.U64) (within : limb.val < 66) :
    denote (single limb word) = word.val * radix ^ limb.val := by
  have all_zero := value_repeat_zero (N := 66#usize) 66 (Nat.le_refl _)
  have old := (value_zero_iff _ _).mp all_zero limb.val within
  have changed := value_set_weight (Array.repeat 66#usize 0#u64) limb word 66
    (by simpa using within) (Nat.le_refl _)
  rw [all_zero, old, zero_mul, add_zero, zero_add] at changed
  exact changed

private theorem round_case (source : BinaryFormat) (sign : Sign)
    (numerator : reference.Register 66#usize) (expected : Nat)
    (wanted : Rounded (format source) (negative sign) (denote numerator) expected) :
    ∃ word, BinaryFormat.round_product_units source sign numerator = ok word ∧
      wordFormat word = format source ∧ wordBits word = expected := by
  obtain ⟨word, actual, width, rounded⟩ := round_product_units_spec source sign numerator
  exact ⟨word, actual, width, rounded_unique rounded wanted⟩

private theorem zero_case (source : BinaryFormat) :
    ∃ word, BinaryFormat.round_product_units source .Negative (reference.Register.ZERO 66#usize) = ok word ∧
      wordFormat word = format source ∧ wordBits word = (format source).signBit := by
  apply round_case
  have zero : denote (reference.Register.ZERO 66#usize) = 0 := by
    simpa [denote, reference.Register.ZERO] using value_repeat_zero (N := 66#usize) 66 (Nat.le_refl _)
  rw [zero]
  refine ⟨0, Or.inl ⟨rfl, rfl⟩, ?_⟩
  simp only [gt_iff_lt, Nat.not_lt_zero, ↓reduceIte]
  refine ⟨0, ?_, ?_⟩
  · simp [NearestEven, Nat.dist, denominator]
  · simp [bits, magnitudeBits, scale, negative]

theorem binary32_negative_zero :
    ∃ word, BinaryFormat.round_product_units .Binary32 .Negative (reference.Register.ZERO 66#usize) = ok word ∧
      wordFormat word = .binary32 ∧ wordBits word = 2147483648 := zero_case .Binary32

theorem binary64_negative_zero :
    ∃ word, BinaryFormat.round_product_units .Binary64 .Negative (reference.Register.ZERO 66#usize) = ok word ∧
      wordFormat word = .binary64 ∧ wordBits word = 9223372036854775808 := zero_case .Binary64

theorem binary32_one :
    ∃ word, BinaryFormat.round_product_units .Binary32 .Positive (single 33#usize 68719476736#u64) = ok word ∧
      wordFormat word = .binary32 ∧ wordBits word = 1065353216 := by
  apply round_case
  rw [single_value _ _ (by decide)]
  refine ⟨2148, Or.inr ?_, ?_⟩
  · norm_num [radix]
  · norm_num [normalFloor, minimumShift, format, Format.fractionBits, Format.maxScale]
    refine ⟨8388608, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, format,
        Format.fractionBits, radix]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, format, negative,
        Format.hidden, Format.fractionBits]

theorem binary64_one :
    ∃ word, BinaryFormat.round_product_units .Binary64 .Positive (single 33#usize 68719476736#u64) = ok word ∧
      wordFormat word = .binary64 ∧ wordBits word = 4607182418800017408 := by
  apply round_case
  rw [single_value _ _ (by decide)]
  refine ⟨2148, Or.inr ?_, ?_⟩
  · norm_num [radix]
  · norm_num [normalFloor, minimumShift, format, Format.fractionBits, Format.maxScale]
    refine ⟨4503599627370496, ?_, ?_⟩
    · norm_num [NearestEven, Nat.dist, denominator, scale, normalFloor, minimumShift, format,
        Format.fractionBits, radix]
    · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, format, negative,
        Format.hidden, Format.fractionBits]

theorem binary32_overflow :
    ∃ word, BinaryFormat.round_product_units .Binary32 .Positive (single 35#usize 68719476736#u64) = ok word ∧
      wordFormat word = .binary32 ∧ wordBits word = 2139095040 := by
  apply round_case
  rw [single_value _ _ (by decide)]
  refine ⟨2276, Or.inr ?_, ?_⟩
  · norm_num [radix]
  · norm_num [normalFloor, minimumShift, format, Format.fractionBits, Format.maxScale,
      bits, magnitudeBits, negative, Format.hidden]

theorem binary64_overflow :
    ∃ word, BinaryFormat.round_product_units .Binary64 .Positive (single 49#usize 68719476736#u64) = ok word ∧
      wordFormat word = .binary64 ∧ wordBits word = 9218868437227405312 := by
  apply round_case
  rw [single_value _ _ (by decide)]
  refine ⟨3172, Or.inr ?_, ?_⟩
  · norm_num [radix]
  · norm_num [normalFloor, minimumShift, format, Format.fractionBits, Format.maxScale,
      bits, magnitudeBits, negative, Format.hidden]

end Navier.SourceProofs.Arithmetic.ProductRoundingRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.ProductRoundingRegressions.binary32_negative_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProductRoundingRegressions.binary32_negative_zero

/-- info: 'Navier.SourceProofs.Arithmetic.ProductRoundingRegressions.binary64_negative_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProductRoundingRegressions.binary64_negative_zero

/-- info: 'Navier.SourceProofs.Arithmetic.ProductRoundingRegressions.binary32_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProductRoundingRegressions.binary32_one

/-- info: 'Navier.SourceProofs.Arithmetic.ProductRoundingRegressions.binary64_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProductRoundingRegressions.binary64_one

/-- info: 'Navier.SourceProofs.Arithmetic.ProductRoundingRegressions.binary32_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProductRoundingRegressions.binary32_overflow

/-- info: 'Navier.SourceProofs.Arithmetic.ProductRoundingRegressions.binary64_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProductRoundingRegressions.binary64_overflow
