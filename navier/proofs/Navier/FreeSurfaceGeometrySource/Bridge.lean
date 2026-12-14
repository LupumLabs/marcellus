import Navier.FreeSurfaceGeometrySource.Wrap
import Navier.FreeSurfaceGeometrySource.Products

/-! Successful execution of the actual metre/radian-to-turn conversion.
The original angle remains inside an explicit real-pi radius after wrapping. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Bridge

open free_surface.geometry Arithmetic Flow Products

theorem tau_lower_call : fixed.TAU_LOWER = ok 1768559438007110#i128 := by
  unfold fixed.TAU_LOWER
  rfl

theorem tau_upper_call : fixed.TAU_UPPER = ok 1768559438007112#i128 := by
  unfold fixed.TAU_UPPER
  rfl

theorem quantum_call : (1#i128 <<< 16#i32) = ok 65536#i128 := by rfl

theorem coordinate_encloses {radians : Interval} {angle : ℝ}
    {returned : free_surface.phase.TurnCoordinate × I128}
    (inside : Contains radians angle)
    (called : kernel.coordinate radians = ok (.Ok returned)) :
    0 ≤ returned.2.val ∧ ∃ turns : ℤ,
      |angle-((returned.1.word.val : ℝ)/18446744073709551616 + (turns : ℝ))*(2*Real.pi)| *
        scale ≤ returned.2.val := by
  simp only [kernel.coordinate, Wrap.period_call, lift, bind_tc_ok] at called
  obtain ⟨low, lowCall, tail⟩ := continued called (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  have lowValue := checked_mul_value (checked_success lowCall)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at tail
  obtain ⟨high, highCall, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  have highValue := checked_mul_value (checked_success highCall)
  simp only [bind_tc_ok, tau_lower_call] at tail
  obtain ⟨lower0, lower0Call, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok, tau_upper_call] at tail
  obtain ⟨lower1, lower1Call, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨lower, lowerCall, lowerValue⟩ := minimum_value lower0 lower1
  rw [lowerCall] at tail
  simp only [bind_tc_ok] at tail
  obtain ⟨upper0, upper0Call, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨upper1, upper1Call, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨upper, upperCall, upperValue⟩ := maximum_value upper0 upper1
  rw [upperCall] at tail
  simp only [bind_tc_ok] at tail
  obtain ⟨width, widthCall, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  have widthValue := checked_sub_value (checked_success widthCall)
  simp only [bind_tc_ok, quantum_call] at tail
  obtain ⟨turnError, turnErrorCall, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok, fixed.Enclosure.point] at tail
  obtain ⟨radius, radiusCall, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨coordinate, coordinateCall, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at tail
  cases tail
  have lower0Bound := (floor_bounds lower0Call).2.1
  have lower1Bound := (floor_bounds lower1Call).2.1
  have upper0Bound := (ceil_bounds upper0Call).2.1
  have upper1Bound := (ceil_bounds upper1Call).2.1
  norm_num at lowValue highValue lower0Bound lower1Bound upper0Bound upper1Bound
  have lowerAt0 : lower.val ≤ lower0.val := by rw [lowerValue]; exact min_le_left _ _
  have lowerAt1 : lower.val ≤ lower1.val := by rw [lowerValue]; exact min_le_right _ _
  have upperAt0 : upper0.val ≤ upper.val := by rw [upperValue]; exact le_max_left _ _
  have upperAt1 : upper1.val ≤ upper.val := by rw [upperValue]; exact le_max_right _ _
  have quotients : BridgeMath.QuotientBounds radians lower upper := by
    constructor <;>
      norm_num only [BridgeMath.tauLower, BridgeMath.tauUpper, BridgeMath.period] <;> omega
  have turnsBounds := BridgeMath.turns_between inside quotients
  norm_num only [BridgeMath.period] at turnsBounds
  have rounded := (ceil_bounds turnErrorCall).2.1
  rw [widthValue] at rounded
  norm_num at rounded
  have roundedReal : (upper.val : ℝ)-(lower.val : ℝ) ≤ (turnError.val : ℝ)*65536 := by
    have realRounded : (upper.val : ℝ) ≤ (turnError.val : ℝ)*65536+(lower.val : ℝ) := by
      exact_mod_cast rounded
    linarith
  have radiusProduct := mul_encloses (point_encloses turnError).2
    (point_encloses 1768559438007112#i128).2 radiusCall
  have stored : (turnError.val : ℝ)*1768559438007112/281474976710656 ≤ radius.upper.val := by
    have upperBound := radiusProduct.2
    norm_num [scale] at upperBound ⊢
    nlinarith
  have distance := BridgeMath.distance_from_lower turnsBounds.1 turnsBounds.2 roundedReal stored
  obtain ⟨turns, congruent⟩ := Wrap.wrap_congruent coordinateCall
  have unwrapped : (lower.val : ℝ)/18446744073709551616 =
      (coordinate.word.val : ℝ)/18446744073709551616 + (turns : ℝ) := by
    rw [congruent]
    push_cast
    norm_num [BridgeMath.period]
    ring
  refine ⟨?_, turns, ?_⟩
  · exact_mod_cast distance.1
  · simpa only [unwrapped, scale] using distance.2

#print axioms coordinate_encloses

end Navier.FreeSurfaceGeometrySource.Bridge
