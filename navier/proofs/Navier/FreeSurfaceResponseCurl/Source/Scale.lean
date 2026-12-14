import Navier.FreeSurfaceResponseCurl.Source.Denotation
import Navier.FreeSurfaceResponseCurl.Source.SharedArithmetic
import Navier.FreeSurfaceResponseSurfaceObservationSource.TimeValues

/-! The physical chart used to align the signed horizontal numerators. -/

open Aeneas Aeneas.Std Result WP NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Source

open Navier.FreeSurfaceResponse (wordValue)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry entry_call)
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts (bind_success)
open Navier.FreeSurfaceResponseSurfaceObservationSource.TimeValues (real_parts)
open free_surface.response.residual free_surface.response.vorticity
open SharedArithmetic
open scoped Navier.FreeSurfaceResponseVerticalEnstrophy.Source.SharedArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

noncomputable section

def horizontalDenominatorUnit (scale : kernel.PhysicalScale) : ℕ :=
  2520 * scale.k0.val * scale.h.val ^ 2

structure PhysicalMeaning (scale : kernel.PhysicalScale) (fieldExponent : ℤ) (h k₀ : ℝ)
    (hExponent kExponent base : ℤ) : Prop where
  depth_mantissa_pos : 0 < scale.h.val
  wave_mantissa_pos : 0 < scale.k0.val
  depth_value : (scale.h.val : ℝ) * (2 : ℝ) ^ hExponent = h
  wave_value : (scale.k0.val : ℝ) * (2 : ℝ) ^ kExponent = k₀
  w_shift : (scale.w_shift.val : ℤ) = 2 * (kExponent + hExponent) - base
  wrr_shift : (scale.w_rr_shift.val : ℤ) = -base
  br_shift : (scale.b_r_shift.val : ℤ) = 2 * kExponent + hExponent - base
  horizontal_exp : scale.horizontal_exponent.val = fieldExponent + base - kExponent - 2 * hExponent
  vertical_exp : scale.vertical_exponent.val = fieldExponent + 2 * kExponent

theorem PhysicalMeaning.denominator_pos {scale : kernel.PhysicalScale} {fieldExponent : ℤ}
    {h k₀ : ℝ} {he ke base : ℤ} (meaning : PhysicalMeaning scale fieldExponent h k₀ he ke base) :
    0 < horizontalDenominatorUnit scale := by
  have := meaning.depth_mantissa_pos
  have := meaning.wave_mantissa_pos
  unfold horizontalDenominatorUnit
  positivity

theorem positive_parts_successful (word : U64) (part : Parts)
    (actual : kernel.positive_parts word = ok (.Ok part)) :
    0 < part.mantissa.val ∧ (part.mantissa.val : ℝ) * (2 : ℝ) ^ part.exponent.val = wordValue word.val := by
  unfold kernel.positive_parts at actual
  obtain ⟨decoded, called, rest⟩ := bind_success (parts word) _ _ actual
  cases decoded with
  | none =>
    simp [core.option.Option.ok_or, NavierVerticalEnstrophySource.core.option.Option.ok_or,
      NavierFreeSurfaceResponseSurfaceObservationSource.core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at rest
  | some value =>
    simp only [core.option.Option.ok_or, NavierVerticalEnstrophySource.core.option.Option.ok_or,
      NavierFreeSurfaceResponseSurfaceObservationSource.core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at rest
    by_cases sign : value.negative = true
    · simp [sign] at rest
    · have negative : value.negative = false := Bool.eq_false_of_not_eq_true sign
      by_cases zero : value.mantissa = 0#u64
      · simp [negative, zero] at rest
      · simp [negative, zero] at rest
        subst part
        have meaning := real_parts word value (parts_successful _ _ called)
        exact ⟨by scalar_tac, by simpa only [negative, Bool.false_eq_true, if_false] using meaning⟩

private theorem min_spec (x y : I32) :
    core.cmp.Ord.min.trait_default core.cmp.OrdI32 x y ⦃ output =>
      output.val = min x.val y.val ⦄ := by
  simp [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body,
    core.cmp.impls.PartialOrdI32.lt, WP.spec, WP.theta]
  split_ifs <;> simp [WP.wp_return] <;> omega

private theorem usize_cast_value (x : I32) (nonnegative : 0 ≤ x.val) :
    ((IScalar.hcast .Usize x).val : ℤ) = x.val := by
  have cast := IScalar.hcast_inBounds_spec .Usize x (by scalar_tac)
  simpa only [lift, spec_ok] using cast

theorem physical_scale_successful (parameters : Array U64 6#usize) (fieldExponent : I32)
    (scale : kernel.PhysicalScale) (actual : kernel.physical_scale parameters fieldExponent = ok (.Ok scale)) :
    ∃ eh ek base, PhysicalMeaning scale fieldExponent.val
      (wordValue (entry parameters (0 : Fin 6)).val) (wordValue (entry parameters (5 : Fin 6)).val) eh ek base := by
  let depthWord := entry parameters (0 : Fin 6)
  let waveWord := entry parameters (5 : Fin 6)
  unfold kernel.physical_scale at actual
  simp only [entry_call parameters 0#usize (by decide), entry_call parameters 5#usize (by decide),
    bind_tc_ok] at actual
  unwrap_checked (kernel.positive_parts depthWord) as depth, depthCall at actual
  unwrap_checked (kernel.positive_parts waveWord) as wave, waveCall at actual
  obtain ⟨sum, sumCall, rest⟩ := bind_success (wave.exponent + depth.exponent) _ _ actual
  obtain ⟨wPower, wPowerCall, rest⟩ := bind_success (2#i32 * sum) _ _ rest
  obtain ⟨kTwice, kTwiceCall, rest⟩ := bind_success (2#i32 * wave.exponent) _ _ rest
  obtain ⟨brPower, brPowerCall, rest⟩ := bind_success (kTwice + depth.exponent) _ _ rest
  obtain ⟨partialMin, minCall, minValue⟩ := spec_imp_exists (min_spec wPower brPower)
  obtain ⟨base, baseCall, baseValue⟩ := spec_imp_exists (min_spec partialMin 0#i32)
  simp only [minCall, baseCall, bind_tc_ok] at rest
  obtain ⟨wDifference, wDifferenceCall, rest⟩ := bind_success (wPower - base) _ _ rest
  simp only [lift, bind_tc_ok] at rest
  obtain ⟨wrrDifference, wrrDifferenceCall, rest⟩ := bind_success (-. base) _ _ rest
  obtain ⟨brDifference, brDifferenceCall, rest⟩ := bind_success (brPower - base) _ _ rest
  obtain ⟨aligned, alignedCall, rest⟩ := bind_success (fieldExponent + base) _ _ rest
  obtain ⟨waveAdjusted, adjustedCall, rest⟩ := bind_success (aligned - wave.exponent) _ _ rest
  obtain ⟨hTwice, hTwiceCall, rest⟩ := bind_success (2#i32 * depth.exponent) _ _ rest
  obtain ⟨horizontal, horizontalCall, rest⟩ := bind_success (waveAdjusted - hTwice) _ _ rest
  obtain ⟨vertical, verticalCall, rest⟩ := bind_success (fieldExponent + kTwice) _ _ rest
  cases rest
  obtain ⟨positiveDepth, depthValue⟩ := positive_parts_successful depthWord depth depthCall
  obtain ⟨positiveWave, waveValue⟩ := positive_parts_successful waveWord wave waveCall
  have smallestW : base.val ≤ wPower.val := by rw [baseValue, minValue]; exact (min_le_left _ _).trans (min_le_left _ _)
  have smallestBr : base.val ≤ brPower.val := by rw [baseValue, minValue]; exact (min_le_left _ _).trans (min_le_right _ _)
  have nonpositive : base.val ≤ 0 := by rw [baseValue]; exact min_le_right _ _
  have wDiff := sub_value wDifferenceCall
  have wrrDiff := neg_value wrrDifferenceCall
  have brDiff := sub_value brDifferenceCall
  refine ⟨depth.exponent.val, wave.exponent.val, base.val, positiveDepth, positiveWave,
    depthValue, waveValue, ?_, ?_, ?_, ?_, ?_⟩
  · rw [usize_cast_value wDifference (by omega), wDiff, mul_value wPowerCall, add_value sumCall]
    rfl
  · rw [usize_cast_value wrrDifference (by omega), wrrDiff]
  · rw [usize_cast_value brDifference (by omega), brDiff, add_value brPowerCall, mul_value kTwiceCall]
    rfl
  · rw [sub_value horizontalCall, sub_value adjustedCall, add_value alignedCall, mul_value hTwiceCall]
    rfl
  · rw [add_value verticalCall, mul_value kTwiceCall]
    rfl

end
end Navier.FreeSurfaceResponseCurl.Source
