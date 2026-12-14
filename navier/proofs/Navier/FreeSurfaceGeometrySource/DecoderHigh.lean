import Navier.FreeSurfaceGeometrySource.Machine
import Navier.FreeSurfaceGeometrySource.Flow

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.DecoderHigh

open free_surface.geometry Arithmetic Flow

theorem magnitude_scaled {significand : U64} {shift : Usize} {returned : Interval}
    (zero : significand ≠ 0#u64) (large : shift >= 1026#usize)
    (called : fixed.decode_magnitude significand shift = ok (.Ok returned)) :
    (returned.lower.val : ℝ) ≤ Dyadic.scaled significand.val shift.val ∧
      Dyadic.scaled significand.val shift.val ≤ returned.upper.val := by
  have largeValue : 1026 ≤ shift.val := by scalar_tac
  obtain ⟨power, powerCall, powerValue⟩ := spec_imp_exists
    (Usize.sub_spec (x := shift) (y := 1026#usize) (by scalar_tac))
  have powerExact : power.val = shift.val-1026 := by scalar_tac
  simp only [fixed.decode_magnitude, if_neg zero, if_pos large, powerCall, bind_tc_ok] at called
  by_cases tooLarge : power >= 127#usize
  · simp [tooLarge] at called
  · have smallPower : power.val < 127 := by scalar_tac
    have castPower := Machine.bounded_u32 power smallPower
    obtain ⟨factor, factorCall, factorValue⟩ := Machine.positive_power
      (UScalar.cast .U32 power) (by rw [castPower]; exact smallPower)
    rw [castPower] at factorValue
    simp only [if_neg tooLarge, lift, bind_tc_ok, factorCall] at called
    obtain ⟨product, productCall, tail⟩ := continued called (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      Result.ok.injEq, core.result.Result.Ok.injEq] at tail
    cases tail
    have productValue := checked_mul_value (checked_success productCall)
    rw [Machine.u64_to_i128, factorValue] at productValue
    have highMeaning := Dyadic.high significand.val shift.val largeValue
    rw [← powerExact] at highMeaning
    have realValue : (product.val : ℝ) = Dyadic.scaled significand.val shift.val := by
      rw [highMeaning]
      exact_mod_cast productValue
    simp only [realValue, le_refl, and_self]

#print axioms magnitude_scaled

end Navier.FreeSurfaceGeometrySource.DecoderHigh
