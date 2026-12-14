import Navier.FreeSurfaceGeometrySource.Machine
import Navier.FreeSurfaceGeometrySource.FixedTotal
import Navier.FreeSurfaceGeometrySource.TotalFlow

/-! The actual binary64-to-Q48 path returns a typed result for every original
word. Shift-count and value-range guards are established from the emitted
branches. Unsupported magnitude is an ordinary capacity refusal. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.DecoderTotal

open free_surface.geometry Arithmetic TotalFlow

theorem magnitude_total (significand : U64) (shift : Usize) :
    ∃ returned, fixed.decode_magnitude significand shift = ok returned := by
  by_cases zero : significand = 0#u64
  · simp [fixed.decode_magnitude, zero]
  · by_cases large : shift >= 1026#usize
    · obtain ⟨power, powerCall, _⟩ := spec_imp_exists
        (Usize.sub_spec (x := shift) (y := 1026#usize) (by scalar_tac))
      simp only [fixed.decode_magnitude, if_neg zero, if_pos large, powerCall, bind_tc_ok]
      by_cases refused : power >= 127#usize
      · simp [refused]
      · have small : power.val < 127 := by scalar_tac
        have castPower := Machine.bounded_u32 power small
        obtain ⟨factor, factorCall, _⟩ := Machine.positive_power
          (UScalar.cast .U32 power) (by rw [castPower]; exact small)
        simp only [if_neg refused, lift, bind_tc_ok, factorCall]
        apply bind_total (FixedTotal.checked_total _)
        intro result
        cases result with
        | Err failure =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok value => exact ⟨.Ok { lower := value, upper := value }, rfl⟩
    · obtain ⟨right, rightCall, _⟩ := spec_imp_exists
        (Usize.sub_spec (x := 1026#usize) (y := shift) (by scalar_tac))
      simp only [fixed.decode_magnitude, if_neg zero, if_neg large, rightCall, bind_tc_ok]
      by_cases far : right >= 64#usize
      · simp [far]
      · have small : right.val < 64 := by scalar_tac
        obtain ⟨lower, lowerCall, _⟩ := Machine.u64_quotient significand right small
        obtain ⟨power, powerCall, powerValue⟩ := Machine.u64_power right small
        obtain ⟨mask, maskCall, _⟩ := spec_imp_exists
          (U64.sub_spec (x := power) (y := 1#u64) (by
            have positivePower := Nat.two_pow_pos right.val
            scalar_tac))
        simp only [if_neg far, lowerCall, powerCall, maskCall, lift, bind_tc_ok]
        by_cases exactRemainder : significand &&& mask = 0#u64
        · simp [exactRemainder]
        · obtain ⟨upper, upperCall, _⟩ := Machine.u64_successor lower
          exact ⟨.Ok { lower := UScalar.hcast .I128 lower, upper }, by
            simp [exactRemainder, upperCall]⟩

theorem decode_total (word : U64) :
    ∃ returned, fixed.decode word = ok returned := by
  obtain ⟨parsed, parsedCall, _⟩ := spec_imp_exists (DecodeWords.finite_from_bits_spec word)
  cases parsed with
  | none =>
    simp [fixed.decode, parsedCall, fixed.checked,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | some finite =>
    simp only [fixed.decode, parsedCall, fixed.checked, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch, binary64.Finite.impl.magnitude,
      binary64.Nonnegative.parts]
    apply bind_total (magnitude_total finite.magnitude.significand finite.magnitude.shift)
    intro result
    cases result with
    | Err failure =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok interval =>
      simp only [bind_tc_ok, binary64.Finite.is_negative]
      cases negative : finite.negative with
      | false => simp
      | true => simpa only [negative, if_true, bind_tc_ok] using FixedTotal.neg_total interval

#print axioms magnitude_total
#print axioms decode_total

end Navier.FreeSurfaceGeometrySource.DecoderTotal
