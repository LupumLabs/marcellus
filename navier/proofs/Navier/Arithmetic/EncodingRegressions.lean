import Navier.Arithmetic.EncodingRound

open Aeneas Aeneas.Std Result NavierArithmeticSource
open reference.encoding
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic.Encoding
open Navier.Semantics.BinaryEncoding Navier.Semantics.NearestRounding

namespace Navier.SourceProofs.Arithmetic.EncodingRegressions

private def single (word : Std.U64) : reference.Register 1#usize :=
  ⟨⟨[word], by simp⟩⟩

private theorem single_value (word : Std.U64) : denote (single word) = word.val := by
  simp [denote, single, value_succ, value_zero]

private theorem round_case (lattice : BinaryLattice) (sign : Sign)
    (n d expected : Std.U64) (positive : 0 < d.val)
    (valid : PointValid ⟨lattice, expected⟩)
    (wanted : NearestEven n.val d.val expected.val) :
    ∃ word, BinaryLattice.round lattice sign (single n) (single d) = ok (.Ok word) ∧
      Encoded ⟨lattice, expected⟩ sign word := by
  obtain ⟨result, index, actual, nearest, outcome⟩ := round_spec lattice sign
    (single n) (single d) valid.1 (by simpa only [single_value] using positive)
  simp only [single_value] at nearest
  have same := unique positive nearest wanted
  subst index
  cases result with
  | Err error =>
    cases error with
    | Scale => exact False.elim outcome
    | Significand =>
      have bound := valid.2.1
      dsimp only at bound
      simp only [Outcome] at outcome
      omega
    | Unnormalized =>
      obtain ⟨_, nonzero, low⟩ := outcome
      have lower := valid.2.2
      dsimp only at lower
      omega
  | Ok word =>
    obtain ⟨significand, equal, _, encoded⟩ := outcome
    have equal_word : significand = expected := by scalar_tac
    subst significand
    exact ⟨word, actual, encoded⟩

theorem binary32_negative_underflow :
    ∃ word, BinaryLattice.round ⟨.Binary32, 0#u16⟩ .Negative
        (single 1#u64) (single 2#u64) = ok (.Ok word) ∧
      wordFormat word = .binary32 ∧ wordBits word = 2147483648 := by
  obtain ⟨word, actual, encoded⟩ := round_case ⟨.Binary32, 0#u16⟩ .Negative
    1#u64 2#u64 0#u64 (by decide)
    (by norm_num [PointValid, Valid, format, Format.maxScale, Format.hidden, Format.fractionBits])
    (by norm_num [NearestEven, Nat.dist])
  exact ⟨word, actual, by simpa [Encoded, bits, magnitudeBits, format, negative,
    Format.hidden, Format.fractionBits, Format.signBit] using encoded⟩

theorem binary32_normal_transition :
    ∃ word, BinaryLattice.round ⟨.Binary32, 0#u16⟩ .Positive
        (single 16777215#u64) (single 2#u64) = ok (.Ok word) ∧
      wordFormat word = .binary32 ∧ wordBits word = 8388608 := by
  obtain ⟨word, actual, encoded⟩ := round_case ⟨.Binary32, 0#u16⟩ .Positive
    16777215#u64 2#u64 8388608#u64 (by decide)
    (by norm_num [PointValid, Valid, format, Format.maxScale, Format.hidden, Format.fractionBits])
    (by norm_num [NearestEven, Nat.dist])
  exact ⟨word, actual, by simpa [Encoded, bits, magnitudeBits, format, negative,
    Format.hidden, Format.fractionBits, Format.signBit] using encoded⟩

theorem binary32_overflow :
    ∃ word, BinaryLattice.round ⟨.Binary32, 253#u16⟩ .Positive
        (single 33554431#u64) (single 2#u64) = ok (.Ok word) ∧
      wordFormat word = .binary32 ∧ wordBits word = 2139095040 := by
  obtain ⟨word, actual, encoded⟩ := round_case ⟨.Binary32, 253#u16⟩ .Positive
    33554431#u64 2#u64 16777216#u64 (by decide)
    (by norm_num [PointValid, Valid, format, Format.maxScale, Format.hidden, Format.fractionBits])
    (by norm_num [NearestEven, Nat.dist])
  exact ⟨word, actual, by simpa [Encoded, bits, magnitudeBits, format, negative,
    Format.hidden, Format.fractionBits, Format.signBit] using encoded⟩

theorem binary64_negative_underflow :
    ∃ word, BinaryLattice.round ⟨.Binary64, 0#u16⟩ .Negative
        (single 1#u64) (single 2#u64) = ok (.Ok word) ∧
      wordFormat word = .binary64 ∧ wordBits word = 9223372036854775808 := by
  obtain ⟨word, actual, encoded⟩ := round_case ⟨.Binary64, 0#u16⟩ .Negative
    1#u64 2#u64 0#u64 (by decide)
    (by norm_num [PointValid, Valid, format, Format.maxScale, Format.hidden, Format.fractionBits])
    (by norm_num [NearestEven, Nat.dist])
  exact ⟨word, actual, by simpa [Encoded, bits, magnitudeBits, format, negative,
    Format.hidden, Format.fractionBits, Format.signBit] using encoded⟩

theorem binary64_normal_transition :
    ∃ word, BinaryLattice.round ⟨.Binary64, 0#u16⟩ .Positive
        (single 9007199254740991#u64) (single 2#u64) = ok (.Ok word) ∧
      wordFormat word = .binary64 ∧ wordBits word = 4503599627370496 := by
  obtain ⟨word, actual, encoded⟩ := round_case ⟨.Binary64, 0#u16⟩ .Positive
    9007199254740991#u64 2#u64 4503599627370496#u64 (by decide)
    (by norm_num [PointValid, Valid, format, Format.maxScale, Format.hidden, Format.fractionBits])
    (by norm_num [NearestEven, Nat.dist])
  exact ⟨word, actual, by simpa [Encoded, bits, magnitudeBits, format, negative,
    Format.hidden, Format.fractionBits, Format.signBit] using encoded⟩

theorem binary64_overflow :
    ∃ word, BinaryLattice.round ⟨.Binary64, 2045#u16⟩ .Positive
        (single 18014398509481983#u64) (single 2#u64) = ok (.Ok word) ∧
      wordFormat word = .binary64 ∧ wordBits word = 9218868437227405312 := by
  obtain ⟨word, actual, encoded⟩ := round_case ⟨.Binary64, 2045#u16⟩ .Positive
    18014398509481983#u64 2#u64 9007199254740992#u64 (by decide)
    (by norm_num [PointValid, Valid, format, Format.maxScale, Format.hidden, Format.fractionBits])
    (by norm_num [NearestEven, Nat.dist])
  exact ⟨word, actual, by simpa [Encoded, bits, magnitudeBits, format, negative,
    Format.hidden, Format.fractionBits, Format.signBit] using encoded⟩

end Navier.SourceProofs.Arithmetic.EncodingRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.EncodingRegressions.binary32_negative_underflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EncodingRegressions.binary32_negative_underflow

/-- info: 'Navier.SourceProofs.Arithmetic.EncodingRegressions.binary32_normal_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EncodingRegressions.binary32_normal_transition

/-- info: 'Navier.SourceProofs.Arithmetic.EncodingRegressions.binary32_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EncodingRegressions.binary32_overflow

/-- info: 'Navier.SourceProofs.Arithmetic.EncodingRegressions.binary64_negative_underflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EncodingRegressions.binary64_negative_underflow

/-- info: 'Navier.SourceProofs.Arithmetic.EncodingRegressions.binary64_normal_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EncodingRegressions.binary64_normal_transition

/-- info: 'Navier.SourceProofs.Arithmetic.EncodingRegressions.binary64_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EncodingRegressions.binary64_overflow
