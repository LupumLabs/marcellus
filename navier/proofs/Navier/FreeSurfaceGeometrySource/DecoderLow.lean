import Navier.FreeSurfaceGeometrySource.Machine
import Navier.FreeSurfaceGeometrySource.Flow

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.DecoderLow

open free_surface.geometry Arithmetic Flow

theorem magnitude_scaled {significand : U64} {shift : Usize} {returned : Interval}
    (bounded : significand.val < 2^53)
    (zero : significand ≠ 0#u64) (large : ¬shift >= 1026#usize)
    (called : fixed.decode_magnitude significand shift = ok (.Ok returned)) :
    (returned.lower.val : ℝ) ≤ Dyadic.scaled significand.val shift.val ∧
      Dyadic.scaled significand.val shift.val ≤ returned.upper.val := by
  have smallValue : shift.val ≤ 1026 := by scalar_tac
  obtain ⟨right, rightCall, rightValue⟩ := spec_imp_exists
    (Usize.sub_spec (x := 1026#usize) (y := shift) (by scalar_tac))
  have rightExact : right.val = 1026-shift.val := by scalar_tac
  have lowMeaning := Dyadic.low significand.val shift.val smallValue
  rw [← rightExact] at lowMeaning
  simp only [fixed.decode_magnitude, if_neg zero, if_neg large, rightCall, bind_tc_ok] at called
  by_cases far : right >= 64#usize
  · simp only [if_pos far, Result.ok.injEq, core.result.Result.Ok.injEq] at called
    cases called
    rw [lowMeaning]
    simp only [show (0#i128).val = 0 from rfl, show (1#i128).val = 1 from rfl,
      Int.cast_zero, Int.cast_one]
    exact Dyadic.tiny (right := right.val) bounded (by scalar_tac)
  · have rightSmall : right.val < 64 := by scalar_tac
    obtain ⟨lower, lowerCall, lowerValue⟩ := Machine.u64_quotient significand right rightSmall
    obtain ⟨power, powerCall, powerValue⟩ := Machine.u64_power right rightSmall
    obtain ⟨mask, maskCall, maskValue⟩ := spec_imp_exists
      (U64.sub_spec (x := power) (y := 1#u64) (by
        have positivePower := Nat.two_pow_pos right.val
        scalar_tac))
    have maskExact : mask.val = 2^right.val-1 := by scalar_tac
    have remainderValue := Machine.mask_value significand mask right.val maskExact
    simp only [if_neg far, lowerCall, powerCall, maskCall, lift, bind_tc_ok] at called
    have quotientBounds := Dyadic.quotient_bounds significand.val right.val
    rw [lowMeaning]
    by_cases exactRemainder : significand &&& mask = 0#u64
    · have remainderZero : significand.val % 2^right.val = 0 := by
        rw [← remainderValue]
        scalar_tac
      rw [if_pos remainderZero] at quotientBounds
      simp only [if_pos exactRemainder, Result.ok.injEq, core.result.Result.Ok.injEq] at called
      cases called
      simpa only [Machine.u64_to_i128, Int.cast_natCast, lowerValue] using quotientBounds
    · have remainderNonzero : significand.val % 2^right.val ≠ 0 := by
        rw [← remainderValue]
        scalar_tac
      obtain ⟨upper, upperCall, upperValue⟩ := Machine.u64_successor lower
      simp only [if_neg exactRemainder, upperCall] at called
      cases called
      rw [if_neg remainderNonzero] at quotientBounds
      have upperExact : upper.val = ((significand.val / 2^right.val : ℕ) : ℤ)+1 := by
        rw [upperValue, lowerValue]
      simpa only [Machine.u64_to_i128, Int.cast_natCast, lowerValue,
        upperExact, Int.cast_add, Int.cast_one, Nat.cast_add, Nat.cast_one] using quotientBounds

#print axioms magnitude_scaled

end Navier.FreeSurfaceGeometrySource.DecoderLow
