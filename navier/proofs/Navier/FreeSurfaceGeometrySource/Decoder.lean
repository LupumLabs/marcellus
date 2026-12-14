import Navier.FreeSurfaceGeometrySource.DecoderHigh
import Navier.FreeSurfaceGeometrySource.DecoderLow

/-! Successful Q48 conversion of an actually decoded finite magnitude. The
mantissa bound is supplied by the checked parser, never by an external flag. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Decoder

open free_surface.geometry Arithmetic Flow

theorem magnitude_scaled {significand : U64} {shift : Usize} {returned : Interval}
    (bounded : significand.val < 2^53)
    (called : fixed.decode_magnitude significand shift = ok (.Ok returned)) :
    (returned.lower.val : ℝ) ≤ Dyadic.scaled significand.val shift.val ∧
      Dyadic.scaled significand.val shift.val ≤ returned.upper.val := by
  by_cases zero : significand = 0#u64
  · simp only [fixed.decode_magnitude, if_pos zero, Result.ok.injEq,
      core.result.Result.Ok.injEq] at called
    cases called
    simp [zero, Dyadic.scaled]
  · by_cases large : shift >= 1026#usize
    · exact DecoderHigh.magnitude_scaled zero large called
    · exact DecoderLow.magnitude_scaled bounded zero large called

theorem decode_encloses {word : U64} {returned : Interval}
    (called : fixed.decode word = ok (.Ok returned)) :
    Contains returned (DecodeWords.wordValue word) := by
  obtain ⟨parsed, parsedCall, classified⟩ := spec_imp_exists
    (DecodeWords.finite_from_bits_spec word)
  cases parsed with
  | none =>
    simp [fixed.decode, parsedCall, fixed.checked,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
  | some finite =>
    simp only [fixed.decode, parsedCall, bind_tc_ok, fixed.checked,
      core.result.Result.Insts.CoreOpsTry.branch, binary64.Finite.impl.magnitude,
      binary64.Nonnegative.parts] at called
    obtain ⟨interval, magnitudeCall, tail⟩ := continued called (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    have mantissaBound := classified.1.2.2.1
    have scaledBounds := magnitude_scaled mantissaBound magnitudeCall
    have positive : Contains interval
        (((finite.magnitude.significand.val * 2^finite.magnitude.shift.val : ℕ) : ℝ)/2^1074) := by
      unfold Contains
      rw [Dyadic.scale_binary64]
      exact scaledBounds
    rw [← DecodeWords.decoded_value parsedCall]
    simp only [bind_tc_ok, binary64.Finite.is_negative] at tail
    cases negative : finite.negative with
    | false =>
      simp only [negative, Bool.false_eq_true, if_false, Result.ok.injEq,
        core.result.Result.Ok.injEq] at tail
      cases tail
      simpa only [DecodeWords.decodedValue, negative, Bool.false_eq_true, if_false] using positive
    | true =>
      simp only [negative, if_true] at tail
      simpa only [DecodeWords.decodedValue, negative, if_true]
        using neg_encloses positive tail

theorem decode_finite {word : U64} {returned : Interval}
    (called : fixed.decode word = ok (.Ok returned)) : Words.exponent word < 2047 := by
  obtain ⟨parsed, parsedCall, classified⟩ := spec_imp_exists
    (DecodeWords.finite_from_bits_spec word)
  cases parsed with
  | none =>
    simp [fixed.decode, parsedCall, fixed.checked,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
  | some finite =>
    simpa only [DecodeWords.unsigned_exponent] using classified.1.1.1

#print axioms decode_finite
#print axioms decode_encloses
#print axioms magnitude_scaled

end Navier.FreeSurfaceGeometrySource.Decoder
