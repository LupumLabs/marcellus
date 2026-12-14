import Navier.FreeSurfaceGeometrySource.Decoder

/-! The actual magnitude converter has nonnegative lower endpoints. Together
with the signed parser this checks positive represented tolerance endpoints. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.DecoderSigns

open free_surface.geometry Arithmetic Flow

theorem magnitude_nonnegative {significand : U64} {shift : Usize} {returned : Interval}
    (called : fixed.decode_magnitude significand shift = ok (.Ok returned)) :
    0 ≤ returned.lower.val := by
  by_cases zero : significand = 0#u64
  · simp only [fixed.decode_magnitude, if_pos zero, Result.ok.injEq,
      core.result.Result.Ok.injEq] at called
    cases called
    decide
  · by_cases large : shift >= 1026#usize
    · obtain ⟨power, powerCall, powerValue⟩ := spec_imp_exists
        (Usize.sub_spec (x := shift) (y := 1026#usize) (by scalar_tac))
      simp only [fixed.decode_magnitude, if_neg zero, if_pos large, powerCall, bind_tc_ok] at called
      by_cases tooLarge : power >= 127#usize
      · simp [tooLarge] at called
      · have small : power.val < 127 := by scalar_tac
        have castPower := Machine.bounded_u32 power small
        obtain ⟨factor, factorCall, factorValue⟩ := Machine.positive_power
          (UScalar.cast .U32 power) (by rw [castPower]; exact small)
        simp only [if_neg tooLarge, lift, bind_tc_ok, factorCall] at called
        obtain ⟨product, productCall, tail⟩ := continued called (by
          intro failure
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          Result.ok.injEq, core.result.Result.Ok.injEq] at tail
        cases tail
        have productValue := checked_mul_value (checked_success productCall)
        change 0 ≤ product.val
        rw [productValue, Machine.u64_to_i128, factorValue]
        positivity
    · obtain ⟨right, rightCall, rightValue⟩ := spec_imp_exists
        (Usize.sub_spec (x := 1026#usize) (y := shift) (by scalar_tac))
      simp only [fixed.decode_magnitude, if_neg zero, if_neg large, rightCall, bind_tc_ok] at called
      by_cases far : right >= 64#usize
      · simp only [if_pos far, Result.ok.injEq, core.result.Result.Ok.injEq] at called
        cases called
        decide
      · have small : right.val < 64 := by scalar_tac
        obtain ⟨lower, lowerCall, lowerValue⟩ := Machine.u64_quotient significand right small
        obtain ⟨power, powerCall, powerValue⟩ := Machine.u64_power right small
        obtain ⟨mask, maskCall, maskValue⟩ := spec_imp_exists
          (U64.sub_spec (x := power) (y := 1#u64) (by
            have positivePower := Nat.two_pow_pos right.val
            scalar_tac))
        simp only [if_neg far, lowerCall, powerCall, maskCall, lift, bind_tc_ok] at called
        by_cases exactRemainder : significand &&& mask = 0#u64
        · simp only [if_pos exactRemainder, Result.ok.injEq, core.result.Result.Ok.injEq] at called
          cases called
          change 0 ≤ (UScalar.hcast .I128 lower).val
          rw [Machine.u64_to_i128]
          positivity
        · obtain ⟨upper, upperCall, upperValue⟩ := Machine.u64_successor lower
          simp only [if_neg exactRemainder, upperCall] at called
          cases called
          change 0 ≤ (UScalar.hcast .I128 lower).val
          rw [Machine.u64_to_i128]
          positivity

theorem decode_nonnegative {word : U64} {returned : Interval}
    (signZero : word.val / 2^63 = 0)
    (called : fixed.decode word = ok (.Ok returned)) : 0 ≤ returned.lower.val := by
  obtain ⟨parsed, parsedCall, classified⟩ := spec_imp_exists
    (DecodeWords.finite_from_bits_spec word)
  cases parsed with
  | none =>
    simp [fixed.decode, parsedCall, fixed.checked,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
  | some finite =>
    have negative : finite.negative = false := by
      rw [classified.2]
      exact decide_eq_false (fun flag => flag.1 signZero)
    simp only [fixed.decode, parsedCall, bind_tc_ok, fixed.checked,
      core.result.Result.Insts.CoreOpsTry.branch, binary64.Finite.impl.magnitude,
      binary64.Nonnegative.parts] at called
    obtain ⟨interval, magnitudeCall, tail⟩ := continued called (by
      intro failure
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    simp only [bind_tc_ok, binary64.Finite.is_negative, negative, Bool.false_eq_true,
      if_false, Result.ok.injEq, core.result.Result.Ok.injEq] at tail
    cases tail
    exact magnitude_nonnegative magnitudeCall

#print axioms magnitude_nonnegative
#print axioms decode_nonnegative

end Navier.FreeSurfaceGeometrySource.DecoderSigns
