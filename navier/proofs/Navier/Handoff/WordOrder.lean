import Navier.Arithmetic.FiniteDecoding
import Navier.Release.AuditArithmetic

/-! Positive finite word order and exact scaled candidates for reconstruction. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.handoff.rounding

namespace Navier.SourceProofs.Handoff.Rounding

def FiniteWord (word : Std.U64) : Prop := word.val ≤ 9218868437227405311

theorem finite_admitted (word : Std.U64) (finite : FiniteWord word) : Word.Admitted word := by
  have bound : word.val < 2047 * 2 ^ 52 := by unfold FiniteWord at finite; omega
  have exponent : word.val / 2 ^ 52 < 2047 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 52)).mpr bound
  refine ⟨?_, Or.inl ?_⟩
  · simpa only [Word.exponent, Nat.mod_eq_of_lt (show word.val / 2 ^ 52 < 2 ^ 11 by omega)]
      using exponent
  · exact Nat.div_eq_of_lt (by omega)

theorem finite_decoded (word : Std.U64) (finite : FiniteWord word) :
    Navier.Semantics.BinaryEncoding.decode .binary64 word.val = some (Word.magnitude word) := by
  have bounded : word.val < 2 ^ 63 := by unfold FiniteWord at finite; omega
  simpa only [Nat.mod_eq_of_lt bounded] using
    FiniteDecoding.decoded_word word (finite_admitted word finite).1

theorem positive_finite (word : Std.U64) (admitted : Word.Admitted word)
    (positive : 0 < Word.magnitude word) : FiniteWord word := by
  have nonzero : ¬(Word.exponent word = 0 ∧ Word.fraction word = 0) := by
    rintro ⟨exponent, fraction⟩
    simp only [Word.magnitude, exponent, fraction, ↓reduceIte] at positive
    omega
  have sign := admitted.2.resolve_right nonzero
  have unsigned : word.val < 2 ^ 63 := by omega
  have exponent_bound : word.val / 2 ^ 52 < 2 ^ 11 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 52)).mpr (by simpa using unsigned)
  have exponent : word.val / 2 ^ 52 < 2047 := by
    simpa only [Word.exponent, Nat.mod_eq_of_lt exponent_bound] using admitted.1
  have bounded := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 52)).mp exponent
  unfold FiniteWord
  omega

theorem magnitude_strict_mono (left right : Std.U64)
    (left_finite : FiniteWord left) (right_finite : FiniteWord right)
    (ordered : left.val < right.val) : Word.magnitude left < Word.magnitude right :=
  Navier.Semantics.BinaryEncoding.decode_strict_mono
    (finite_decoded left left_finite) (finite_decoded right right_finite) ordered

theorem magnitude_mono (left right : Std.U64)
    (left_finite : FiniteWord left) (right_finite : FiniteWord right)
    (ordered : left.val ≤ right.val) : Word.magnitude left ≤ Word.magnitude right := by
  rcases Nat.lt_or_eq_of_le ordered with strict | same
  · exact Nat.le_of_lt (magnitude_strict_mono left right left_finite right_finite strict)
  · have equal : left = right := by scalar_tac
    rw [equal]

theorem scaled_spec (denominator : reference.NonZeroRegister 33#usize) (word : Std.U64)
    (finite : FiniteWord word) :
    scaled denominator word ⦃ returned => ∃ value, returned = some value ∧
      denote value = denote denominator * Word.magnitude word ⦄ := by
  obtain ⟨result, decoded, arithmetic⟩ := spec_imp_exists (Word.from_bits_spec word)
  rw [← ReleaseAudit.decoder_shared] at decoded
  cases result with
  | Err error =>
    have admitted := finite_admitted word finite
    cases error with
    | Nonfinite => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq arithmetic.symm) admitted.1)
    | Negative =>
      rcases admitted.2 with sign | ⟨exponent, fraction⟩
      · exact False.elim (arithmetic.2.1 sign)
      · rcases arithmetic.2.2 with exponent_ne | fraction_ne
        · exact False.elim (exponent_ne exponent)
        · exact False.elim (fraction_ne fraction)
  | Ok factor =>
    obtain ⟨value, multiplied, exact_value⟩ := spec_imp_exists
      (ReleaseAudit.product_spec denominator word factor decoded)
    simp only [scaled, decoded, bind_tc_ok, reference.NonZeroRegister.register,
      multiplied, spec_ok]
    exact ⟨value, rfl, exact_value⟩

end Navier.SourceProofs.Handoff.Rounding

/-- info: 'Navier.SourceProofs.Handoff.Rounding.finite_admitted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Rounding.finite_admitted

/-- info: 'Navier.SourceProofs.Handoff.Rounding.magnitude_strict_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Rounding.magnitude_strict_mono

/-- info: 'Navier.SourceProofs.Handoff.Rounding.scaled_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Rounding.scaled_spec
