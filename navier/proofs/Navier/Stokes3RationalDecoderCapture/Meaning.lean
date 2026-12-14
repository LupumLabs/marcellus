import Navier.Stokes3RationalDecoderCapture.Shift
import Navier.Stokes3RationalDecoderCapture.DecoderMath

open Aeneas Aeneas.Std Result WP
open Navier.SourceProofs Navier.SourceProofs.Inventory
open Navier.SourceProofs.Arithmetic (denote)
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open NavierStokes3RationalDecoderPrep (finite_shift_inputs signedRatio)
open NavierStokes3NormalJudgmentCapture.Meaning (ValidRational value wordValue)

namespace NavierStokes3RationalDecoderCapture.Meaning

open cartesian.stokes3.certificate.arithmetic
open Shift (Words wordsValue from_u128_exact shift_left_fits)

set_option exponentiation.threshold 16384

private theorem finite_shared (word : U64) :
    binary64.Finite.from_bits word = NavierArithmeticSource.binary64.Finite.from_bits word := rfl

/-- Exact source obligation on the remaining opaque method for this decoder.
The denominator is always the fixed power of two and the numerator is a binary64 magnitude. -/
def ReductionLaw [ReductionProvider] : Prop :=
  ∀ (negative : Bool) (numerator denominator : Words),
    wordsValue numerator < 2 ^ 2098 → wordsValue denominator = 2 ^ 1074 →
    ∃ out, CertificateRational.reduce negative numerator denominator = ok out ∧
      ValidRational out ∧ value out = signedRatio negative (wordsValue numerator) (wordsValue denominator)

theorem from_binary64_nonfinite [ReductionProvider] (word : U64) (nonfinite : Word.exponent word = 2047) :
    CertificateRational.from_binary64 word = ok none := by
  have first := finite_nonfinite word nonfinite
  unfold CertificateRational.from_binary64
  rw [finite_shared, first]
  rfl

private theorem finite_decodes [ReductionProvider] (reduction : ReductionLaw) (word : U64)
    (finite : Word.exponent word < 2047) :
    ∃ decoded, CertificateRational.from_binary64 word = ok (some decoded) ∧
      ValidRational decoded ∧ value decoded = wordValue word := by
  obtain ⟨maybe, first, classification⟩ := spec_imp_exists (finite_from_bits_spec word)
  cases maybe with
  | none => exact (finite.ne classification).elim
  | some decoded =>
    have shiftInputs := finite_shift_inputs word decoded first
    have sign := shiftInputs.2.2.2.2.1
    have ct := classification.1
    have smallSig := ct.2.2.1
    have smallShift := ct.2.2.2
    let sig := core.convert.num.FromU128U64.from decoded.magnitude.significand
    let shift := UScalar.cast .U32 decoded.magnitude.shift
    have sigValue : sig.val = decoded.magnitude.significand.val := U64.cast_U128_val_eq _
    have shiftValue : shift.val = decoded.magnitude.shift.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ (by scalar_tac)
    obtain ⟨packed, packedCall, packedValue⟩ := from_u128_exact sig
    have safeNum : wordsValue packed * 2 ^ shift.val < radix ^ 160 := by
      rw [packedValue, sigValue, shiftValue]
      exact shiftInputs.2.1
    obtain ⟨numerator, numeratorCall, numeratorValue⟩ :=
      shift_left_fits packed shift (shiftValue ▸ smallShift) safeNum
    rw [packedValue, sigValue, shiftValue] at numeratorValue
    obtain ⟨unit, unitCall, unitValue⟩ := from_u128_exact 1#u128
    have safeDen : wordsValue unit * 2 ^ (1074#u32).val < radix ^ 160 := by
      rw [unitValue, show (1#u128).val = 1 by rfl, Nat.one_mul]
      exact shiftInputs.2.2.2.1
    obtain ⟨denominator, denominatorCall, denominatorValue⟩ :=
      shift_left_fits unit 1074#u32 (by scalar_tac) safeDen
    rw [unitValue, show (1#u128).val = 1 by rfl, Nat.one_mul] at denominatorValue
    have packedSmall : wordsValue numerator < 2 ^ 2098 := by
      rw [numeratorValue]
      calc
        _ ≤ decoded.magnitude.significand.val * 2 ^ 2045 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) smallShift)
        _ < 2 ^ 53 * 2 ^ 2045 := Nat.mul_lt_mul_of_pos_right smallSig (Nat.two_pow_pos _)
        _ = 2 ^ 2098 := by rw [← pow_add]
    obtain ⟨out, reduceCall, valid, valueOut⟩ := reduction decoded.negative numerator denominator packedSmall denominatorValue
    refine ⟨out, ?_, valid, ?_⟩
    · unfold CertificateRational.from_binary64
      rw [finite_shared, first]
      simp only [_root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        binary64.Finite.impl.magnitude, binary64.Nonnegative.parts, lift, bind_tc_ok]
      change (do
        let packed ← from_u128 sig
        let result ← shift_left packed shift
        let numOpt ← _root_.core.result.Result.ok result
        let branch ← _root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch numOpt
        match branch with
        | .Continue numerator => do
          let unit ← from_u128 1#u128
          let result ← shift_left unit 1074#u32
          let denomOpt ← _root_.core.result.Result.ok result
          let branch ← _root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch denomOpt
          match branch with
          | .Continue denominator => do
            let out ← CertificateRational.reduce decoded.negative numerator denominator
            ok (some out)
          | .Break residual =>
            _root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual _ residual
        | .Break residual =>
          _root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual _ residual) = _
      simp only [packedCall, numeratorCall, _root_.core.result.Result.ok,
        _root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
        unitCall, denominatorCall, reduceCall]
    · rw [valueOut, numeratorValue, denominatorValue]
      exact sign

/-- The checked hypothesis required by the normal judgment's actual decoder field. -/
theorem decode_provider_law [ReductionProvider] (reduction : ReductionLaw) (word : U64) :
    ∃ result, CertificateRational.from_binary64 word = ok result ∧
      match result with
      | none => Word.exponent word = 2047
      | some decoded => Word.exponent word < 2047 ∧ ValidRational decoded ∧ value decoded = wordValue word := by
  by_cases nonfinite : Word.exponent word = 2047
  · exact ⟨none, from_binary64_nonfinite word nonfinite, nonfinite⟩
  · have finite : Word.exponent word < 2047 := by have := Word.exponent_bound word; omega
    obtain ⟨decoded, actual, valid, meaning⟩ := finite_decodes reduction word finite
    exact ⟨some decoded, actual, finite, valid, meaning⟩

end NavierStokes3RationalDecoderCapture.Meaning

/-- info: 'NavierStokes3RationalDecoderCapture.Meaning.from_binary64_nonfinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RationalDecoderCapture.Meaning.from_binary64_nonfinite

/-- info: 'NavierStokes3RationalDecoderCapture.Meaning.decode_provider_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RationalDecoderCapture.Meaning.decode_provider_law
