import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.SharedArithmetic
import Navier.FreeSurfaceResponseDetailSource.ArrayFacts
import Navier.FreeSurfaceResponseSurfaceObservationSource.TimeValues
import Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts

/-! Exact valuation of the depth, horizontal scale and wave factor used by the
captured modal evaluator. The source returns each scale as a word or a dyadic. -/

open Aeneas Aeneas.Std Result WP NavierVerticalEnstrophySource

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Source

open Navier.FreeSurfaceResponse (wordValue)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseResidualSource
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open Navier.SourceProofs.Inventory
open free_surface.response.residual
open free_surface.response.vertical_enstrophy
open SharedArithmetic
open scoped SharedArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

noncomputable section

theorem gram_binary_shift : kernel.GRAM_BINARY_SHIFT = ok 10#i32 := by
  with_unfolding_all rfl

theorem odd_denominator : kernel.ODD_DENOMINATOR = ok 8442559125#u64 := by
  with_unfolding_all rfl

private theorem positive_parts_successful (word : U64) (part : Parts)
    (actual : kernel.positive_parts word = ok (.Ok part)) :
    (part.mantissa.val : ℝ) * (2 : ℝ)^part.exponent.val = wordValue word.val := by
  unfold kernel.positive_parts at actual
  obtain ⟨decoded, called, rest⟩ := bind_success (parts word) _ _ actual
  cases decoded with
  | none =>
    simp [NavierVerticalEnstrophySource.core.option.Option.ok_or,
      NavierFreeSurfaceResponseSurfaceObservationSource.core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at rest
  | some value =>
    simp only [NavierVerticalEnstrophySource.core.option.Option.ok_or,
      NavierFreeSurfaceResponseSurfaceObservationSource.core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at rest
    cases sign : value.negative with
    | true => simp [sign] at rest
    | false =>
      by_cases zero : value.mantissa = 0#u64
      · simp [sign, zero] at rest
      · simp [sign, zero] at rest
        subst part
        have original := Navier.FreeSurfaceResponseSurfaceObservationSource.TimeValues.real_parts
          word value (parts_successful _ _ called)
        simpa only [sign, Bool.false_eq_true, if_false] using original

private def single (word : U64) : reference.Register 1#usize :=
  ⟨Array.make 1#usize [word]⟩

private theorem single_call (word : U64) :
    reference.Register.from_limbs (Array.make 1#usize [word]) = ok (single word) := rfl

private theorem single_value (word : U64) : natDenote (single word) = word.val := by
  change value [word] 1 = _
  simp [value_succ, value_zero]

theorem physical_scale_successful (parameters : Array U64 6#usize) (scale : kernel.PhysicalScale)
    (actual : kernel.physical_scale parameters = ok (.Ok scale)) :
    (natDenote scale.mantissa : ℝ) * (2 : ℝ)^scale.exponent.val =
      wordValue (entry parameters (0 : Fin 6)).val * wordValue (entry parameters (5 : Fin 6)).val^4 := by
  let depth := entry parameters (0 : Fin 6)
  let fundamental := entry parameters (5 : Fin 6)
  unfold kernel.physical_scale at actual
  simp only [entry_call parameters 0#usize (by decide), entry_call parameters 5#usize (by decide),
    bind_tc_ok, single_call] at actual
  unwrap_checked (kernel.positive_parts depth) as h, hCall at actual
  unwrap_checked (kernel.positive_parts fundamental) as k0, kCall at actual
  unwrap_checked (arithmetic.multiply 2#usize (single k0.mantissa) (single k0.mantissa)) as k2, squareCall at actual
  unwrap_checked (arithmetic.multiply 4#usize k2 k2) as k4, fourthCall at actual
  unwrap_checked (arithmetic.multiply 5#usize k4 (single h.mantissa)) as mantissa, mantissaCall at actual
  obtain ⟨fourPower, multiplied, rest⟩ := bind_success (4#i32 * k0.exponent) _ _ actual
  obtain ⟨power, added, rest⟩ := bind_success (h.exponent + fourPower) _ _ rest
  have same : scale = ⟨mantissa, power⟩ := by simpa using rest.symm
  subst scale
  have exponentMul := IScalar.mul_equiv 4#i32 k0.exponent
  change IScalar.mul 4#i32 k0.exponent = ok fourPower at multiplied
  rw [multiplied] at exponentMul
  have exponentAdd := IScalar.add_equiv h.exponent fourPower
  rw [added] at exponentAdd
  have powerValue : power.val = h.exponent.val + k0.exponent.val * (4 : ℕ) := by
    rw [exponentAdd.2.1, exponentMul.2.2.1]
    change h.exponent.val + 4 * k0.exponent.val = h.exponent.val + k0.exponent.val * 4
    ring
  have mh := positive_parts_successful depth h hCall
  have mk := positive_parts_successful fundamental k0 kCall
  have squareValue := multiply_successful _ _ _ _ squareCall
  have fourthValue := multiply_successful _ _ _ _ fourthCall
  have mantissaValue := multiply_successful _ _ _ _ mantissaCall
  change (natDenote mantissa : ℝ) * (2 : ℝ)^power.val = wordValue depth.val * wordValue fundamental.val^4
  rw [mantissaValue, fourthValue, squareValue, single_value, single_value,
    powerValue, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_mul, zpow_natCast, ← mh, ← mk]
  push_cast
  ring

private theorem unsigned_mul_value (left right result : U64) (called : left * right = ok result) :
    result.val = left.val * right.val := by
  have law := UScalar.mul_equiv left right
  change UScalar.mul left right = ok result at called
  rw [called] at law
  exact law.2.1

theorem wave_factor_successful (wave : Array I32 2#usize) (result : U64)
    (actual : kernel.wave_factor wave = ok (.Ok result)) :
    (result.val : ℤ) = ((entry wave (0 : Fin 2)).val^2 + (entry wave (1 : Fin 2)).val^2)^2 := by
  let wx := entry wave (0 : Fin 2)
  let wy := entry wave (1 : Fin 2)
  unfold kernel.wave_factor at actual
  simp only [entry_call wave 0#usize (by decide), entry_call wave 1#usize (by decide), bind_tc_ok] at actual
  obtain ⟨xAbs, xCall, rest⟩ := bind_success (core.num.I32.unsigned_abs wx) _ _ actual
  simp only [lift, bind_tc_ok] at rest
  obtain ⟨yAbs, yCall, rest⟩ := bind_success (core.num.I32.unsigned_abs wy) _ _ rest
  let x := core.convert.num.FromU64U32.from xAbs
  let y := core.convert.num.FromU64U32.from yAbs
  obtain ⟨xx, xxCall, rest⟩ := bind_success (x * x) _ _ rest
  obtain ⟨yy, yyCall, rest⟩ := bind_success (y * y) _ _ rest
  obtain ⟨squared, summed, rest⟩ := bind_success (xx + yy) _ _ rest
  have someResult : U64.checked_mul squared squared = some result := by
    cases checked : U64.checked_mul squared squared <;>
      simp_all [NavierVerticalEnstrophySource.core.option.Option.ok_or,
        NavierFreeSurfaceResponseSurfaceObservationSource.core.option.Option.ok_or]
  have factor := U64.checked_mul_bv_spec squared squared
  rw [someResult] at factor
  have sum := UScalar.add_equiv xx yy
  rw [summed] at sum
  have xValue := unsigned_abs32_spec wx
  have yValue := unsigned_abs32_spec wy
  rw [xCall, spec_ok] at xValue
  rw [yCall, spec_ok] at yValue
  have xNat : x.val = wx.val.natAbs := (core.convert.num.FromU64U32.from_val_eq xAbs).trans xValue
  have yNat : y.val = wy.val.natAbs := (core.convert.num.FromU64U32.from_val_eq yAbs).trans yValue
  change (result.val : ℤ) = (wx.val^2 + wy.val^2)^2
  rw [factor.2.1, sum.2.1, unsigned_mul_value _ _ _ xxCall, unsigned_mul_value _ _ _ yyCall, xNat, yNat]
  push_cast
  simp only [← pow_two, sq_abs]

end
end Navier.FreeSurfaceResponseVerticalEnstrophy.Source
