import Navier.FreeSurfaceResponseCurl.Source.Denotation
import Navier.FreeSurfaceResponseCurl.Source.SharedArithmetic
import Navier.Semantics.FreeSurfacePhaseFields

/-! Cartesian point enclosures from the signed modal coefficients and the
actual Q48 phase intervals. -/

open Aeneas Aeneas.Std Result NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Source

open Navier.FreeSurfaceResponse (responseBand turnHeight)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts (bind_success)
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open FreeSurfacePhaseEnclosure
open SharedArithmetic
open free_surface.response.residual free_surface.response.vorticity
open scoped BigOperators Navier.FreeSurfaceResponseVerticalEnstrophy.Source.SharedArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

noncomputable section

def pointContains (interval : VorticityInterval) (value : ℝ) : Prop :=
  coefficientValue interval.lower ≤ value ∧ value ≤ coefficientValue interval.upper

private def modePoint (mode : VorticityMode)
    (point : Array free_surface.phase.TurnCoordinate 2#usize) (axis : Fin 3) : ℝ :=
  let angle := inputAngle mode.wave point
  let a := modeCoefficient mode axis
  a 0 * (Real.sqrt 2 * Real.cos angle) + a 1 * (Real.sqrt 2 * Real.sin angle)

def modalPoint (modes : Array VorticityMode 3#usize)
    (point : Array free_surface.phase.TurnCoordinate 2#usize) (axis : Fin 3) : ℝ :=
  ∑ m : Fin 3, modePoint (entry modes m) point axis

def turnCoordinates (point : Array free_surface.phase.TurnCoordinate 2#usize) : Horizontal :=
  fun j => ((entry point j).word.val : ℝ) / Navier.FreeSurface.PhaseModel.period

theorem modalPoint_eq_turnHeight (modes : Array VorticityMode 3#usize)
    (point : Array free_surface.phase.TurnCoordinate 2#usize)
    (amplitudes : Fin 3 → Fin 3 → PhaseVector)
    (meaning : ∀ m, ModeMeaning (entry modes m) (responseBand.frequency m).wavevector (amplitudes m))
    (axis : Fin 3) :
    modalPoint modes point axis = turnHeight (fun m => amplitudes m axis) (turnCoordinates point) := by
  have samePosition : FreeSurfacePhaseFields.position point = (2 * Real.pi) • turnCoordinates point := by
    funext j
    unfold FreeSurfacePhaseFields.position turnCoordinates
    change 2 * Real.pi * ((entry point j).word.val : ℝ) / _ =
      (2 * Real.pi) * (((entry point j).word.val : ℝ) / _)
    ring
  unfold modalPoint turnHeight bandHeight
  apply Finset.sum_congr rfl
  intro m _
  let mode := entry modes m
  have sameWave : FreeSurfacePhaseFields.wavevector mode.wave = (responseBand.frequency m).wavevector :=
    funext (meaning m).wave_eq
  have formula := FreeSurfacePhaseFields.height_formula mode.wave point (modeCoefficient mode axis)
  rw [sameWave, samePosition] at formula
  change modePoint mode point axis =
    height (responseBand.frequency m).wavevector (amplitudes m axis) ((2 * Real.pi) • turnCoordinates point)
  rw [← (meaning m).coefficient_eq axis]
  exact formula.symm

private abbrev Wide := arithmetic.Integer 292#usize

private def wideReal (value : Wide) : ℝ := (intDenote value : ℝ)

local notation "Q48" => (Navier.FreeSurface.PhaseModel.scale : ℝ)

private theorem interval_terms_enclose (coefficient : VorticityCoefficient)
    (interval : free_surface.phase.Q48Interval) (factor : U64) (output : Wide × Wide)
    (unit value : ℝ) (positive : 0 ≤ unit) (bounds : Contains interval value)
    (scaling : coefficientValue coefficient = wideReal coefficient.signed_numerator * factor.val * (Q48 * unit))
    (actual : kernel.interval_terms coefficient interval factor = ok (.Ok output)) :
    wideReal output.1 * unit ≤ coefficientValue coefficient * value ∧
      coefficientValue coefficient * value ≤ wideReal output.2 * unit := by
  unfold kernel.interval_terms at actual
  unwrap_checked (arithmetic.Integer.scale_word coefficient.signed_numerator factor)
    as numerator, numeratorCall at actual
  simp only [free_surface.phase.Q48Interval.lower_q48, bind_tc_ok] at actual
  unwrap_checked (kernel.signed_scale numerator interval.lower) as first, firstCall at actual
  simp only [free_surface.phase.Q48Interval.upper_q48, bind_tc_ok] at actual
  unwrap_checked (kernel.signed_scale numerator interval.upper) as second, secondCall at actual
  have scalePositive : 0 < Q48 := by norm_num [Navier.FreeSurface.PhaseModel.scale]
  have lower : (interval.lower.val : ℝ) ≤ value * Q48 := (div_le_iff₀ scalePositive).mp bounds.1
  have upper : value * Q48 ≤ (interval.upper.val : ℝ) := (le_div_iff₀ scalePositive).mp bounds.2
  have numeratorValue : wideReal numerator = wideReal coefficient.signed_numerator * factor.val := by
    unfold wideReal
    exact_mod_cast scale_word_successful _ _ _ numeratorCall
  have firstValue : wideReal first = wideReal numerator * interval.lower.val := by
    unfold wideReal
    exact_mod_cast signed_scale_successful _ _ _ firstCall
  have secondValue : wideReal second = wideReal numerator * interval.upper.val := by
    unfold wideReal
    exact_mod_cast signed_scale_successful _ _ _ secondCall
  have scaledValue : wideReal numerator * (value * Q48) * unit = coefficientValue coefficient * value := by
    rw [numeratorValue, scaling]
    ring
  have numeratorDenote : intDenote numerator = if numerator.negative then
      -(natDenote numerator.magnitude : ℤ) else (natDenote numerator.magnitude : ℤ) := rfl
  rw [← scaledValue]
  cases sign : numerator.negative with
  | false =>
    simp only [sign, Bool.false_eq_true, if_false] at actual
    cases actual
    have nonnegative : 0 ≤ wideReal numerator := by simp [wideReal, numeratorDenote, sign]
    rw [firstValue, secondValue]
    exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lower nonnegative) positive,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left upper nonnegative) positive⟩
  | true =>
    simp only [sign, if_true] at actual
    cases actual
    have nonpositive : wideReal numerator ≤ 0 := by simp [wideReal, numeratorDenote, sign]
    rw [secondValue, firstValue]
    exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left upper nonpositive) positive,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left lower nonpositive) positive⟩

private def axisWord (axis : Fin 3) : Usize := small axis.val (by omega)

private def pointFactor (mode axis : Fin 3) : U64 :=
  if axis = 2 then 1#u64 else (![20#u64, 5#u64, 4#u64] : Fin 3 → U64) mode

private theorem point_factor_call (modes : Array VorticityMode 3#usize)
    (chart : ModalChart modes) (mode axis : Fin 3) :
    kernel.point_factor (entry modes mode).wave (axisWord axis) = ok (.Ok (pointFactor mode axis)) := by
  have wave : (entry modes mode).wave = entry free_surface.response.WAVES mode := by
    apply array_ext
    intro j
    apply IScalar.eq_imp
    rw [chart.wave_eq mode j, Navier.FreeSurfaceResponse.catalogue_words]
    fin_cases mode <;> fin_cases j <;> with_unfolding_all rfl
  rw [wave]
  fin_cases mode <;> fin_cases axis <;> with_unfolding_all rfl

private theorem point_factor_pos (mode axis : Fin 3) : 0 < (pointFactor mode axis).val := by
  unfold pointFactor
  split
  · decide
  · fin_cases mode <;> decide

private theorem point_factor_common (mode axis : Fin 3) (horizontalUnit : ℕ) :
    (if axis = 2 then 2520 else horizontalUnit * catalogueNorm mode) * (pointFactor mode axis).val =
      (if axis = 2 then 2520 else horizontalUnit * 20) := by
  by_cases vertical : axis = 2
  · norm_num [pointFactor, vertical]
  · fin_cases mode <;>
      norm_num [pointFactor, vertical, catalogueNorm, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

private def pointScale (exponent : I32) (denominator : ℕ) : ℝ :=
  (2 : ℝ) ^ (exponent.val - 48) / (denominator : ℝ)

private theorem coefficient_scaling (coefficient : VorticityCoefficient) (factor : U64)
    (exponent : I32) (denominator : ℕ) (factorPos : 0 < factor.val)
    (denomPos : 0 < coefficientDenominator coefficient)
    (sameExp : coefficient.binary_exponent = exponent)
    (sameDenom : coefficientDenominator coefficient * factor.val = denominator) :
    coefficientValue coefficient = wideReal coefficient.signed_numerator * factor.val *
      (Q48 * pointScale exponent denominator) := by
  unfold coefficientValue wideReal pointScale
  rw [sameExp, ← sameDenom, Nat.cast_mul, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have factorNe : (factor.val : ℝ) ≠ 0 := by exact_mod_cast factorPos.ne'
  have denomNe : (coefficientDenominator coefficient : ℝ) ≠ 0 := by exact_mod_cast denomPos.ne'
  norm_num [Navier.FreeSurface.PhaseModel.scale]
  field_simp [factorNe, denomNe]

private theorem point_mode_enclose (mode : VorticityMode)
    (point : Array free_surface.phase.TurnCoordinate 2#usize) (axis : Fin 3)
    (phase : free_surface.phase.PhaseEnclosure) (factor : U64) (entrySums output : Wide × Wide)
    (unit : ℝ) (positive : 0 ≤ unit) (phaseBounds : Bounds mode.wave point phase)
    (factorCall : kernel.point_factor mode.wave (axisWord axis) = ok (.Ok factor))
    (scaling : ∀ p : Fin 2, let c := coefficientAt mode axis p
      coefficientValue c = wideReal c.signed_numerator * factor.val * (Q48 * unit))
    (actual : kernel.point_mode mode phase (axisWord axis) entrySums.1 entrySums.2 = ok (.Ok output)) :
    wideReal output.1 * unit ≤ wideReal entrySums.1 * unit + modePoint mode point axis ∧
      wideReal entrySums.2 * unit + modePoint mode point axis ≤ wideReal output.2 * unit := by
  let cos := coefficientAt mode axis (0 : Fin 2)
  let sin := coefficientAt mode axis (1 : Fin 2)
  have inside : (axisWord axis).val < (3#usize : Usize).val := axis.isLt
  unfold kernel.point_mode at actual
  rw [factorCall, bind_tc_ok] at actual
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
    entry_call mode.cosine (axisWord axis) inside, free_surface.phase.PhaseEnclosure.impl.cosine] at actual
  unwrap_checked (kernel.interval_terms cos phase.cosine factor) as cosine, cosCall at actual
  simp only [entry_call mode.sine (axisWord axis) inside, free_surface.phase.PhaseEnclosure.impl.sine,
    bind_tc_ok] at actual
  unwrap_checked (kernel.interval_terms sin phase.sine factor) as sine, sinCall at actual
  obtain ⟨cosLow, cosHigh⟩ := cosine
  obtain ⟨sinLow, sinHigh⟩ := sine
  dsimp only at actual
  unwrap_checked (arithmetic.Integer.add entrySums.1 cosLow) as low, lowCall at actual
  unwrap_checked (arithmetic.Integer.add low sinLow) as lower, lowerCall at actual
  unwrap_checked (arithmetic.Integer.add entrySums.2 cosHigh) as high, highCall at actual
  unwrap_checked (arithmetic.Integer.add high sinHigh) as upper, upperCall at actual
  cases actual
  have lowValue : wideReal lower = wideReal entrySums.1 + wideReal cosLow + wideReal sinLow := by
    unfold wideReal
    exact_mod_cast (signed_add_successful _ _ _ lowerCall).trans
      (congrArg (fun v : ℤ => v + intDenote sinLow) (signed_add_successful _ _ _ lowCall))
  have highValue : wideReal upper = wideReal entrySums.2 + wideReal cosHigh + wideReal sinHigh := by
    unfold wideReal
    exact_mod_cast (signed_add_successful _ _ _ upperCall).trans
      (congrArg (fun v : ℤ => v + intDenote sinHigh) (signed_add_successful _ _ _ highCall))
  have cosBounds := interval_terms_enclose cos phase.cosine factor (cosLow, cosHigh) unit _ positive
    phaseBounds.cosine (scaling 0) cosCall
  have sinBounds := interval_terms_enclose sin phase.sine factor (sinLow, sinHigh) unit _ positive
    phaseBounds.sine (scaling 1) sinCall
  change wideReal lower * unit ≤ wideReal entrySums.1 * unit +
    (coefficientValue cos * (Real.sqrt 2 * Real.cos (inputAngle mode.wave point)) +
      coefficientValue sin * (Real.sqrt 2 * Real.sin (inputAngle mode.wave point))) ∧
    wideReal entrySums.2 * unit +
      (coefficientValue cos * (Real.sqrt 2 * Real.cos (inputAngle mode.wave point)) +
        coefficientValue sin * (Real.sqrt 2 * Real.sin (inputAngle mode.wave point))) ≤ wideReal upper * unit
  rw [lowValue, highValue]
  constructor <;> linarith [cosBounds.1, cosBounds.2, sinBounds.1, sinBounds.2]

private theorem point_axis_enclose (modes : Array VorticityMode 3#usize)
    (point : Array free_surface.phase.TurnCoordinate 2#usize) (axis : Fin 3)
    (phases : Array free_surface.phase.PhaseEnclosure 3#usize) (output : VorticityInterval)
    (chart : ModalChart modes)
    (phaseBounds : ∀ m : Fin 3, Bounds (entry modes m).wave point (entry phases m))
    (actual : kernel.point_axis modes phases (axisWord axis) = ok (.Ok output)) :
    pointContains output (modalPoint modes point axis) := by
  obtain ⟨horizontalUnit, horizontalExp, verticalExp, horizontalPos, common⟩ := chart.common
  let exponent := if axis = 2 then verticalExp else horizontalExp
  let denominator := if axis = 2 then 2520 else horizontalUnit * 20
  let unit := pointScale exponent denominator
  have denominatorPos : 0 < denominator := by
    dsimp [denominator]
    split <;> positivity
  have positive : 0 ≤ unit := by
    change 0 ≤ (2 : ℝ) ^ (exponent.val - 48) / (denominator : ℝ)
    positivity
  have localDenominator (mode : Fin 3) (phase : Fin 2) :
      coefficientDenominator (coefficientAt (entry modes mode) axis phase) * (pointFactor mode axis).val =
        denominator := by
    rw [(common mode axis phase).1]
    exact point_factor_common mode axis horizontalUnit
  have scaled (mode : Fin 3) (phase : Fin 2) :
      let c := coefficientAt (entry modes mode) axis phase
      coefficientValue c = wideReal c.signed_numerator * (pointFactor mode axis).val * (Q48 * unit) := by
    have localPos : 0 < coefficientDenominator (coefficientAt (entry modes mode) axis phase) := by
      by_contra! zero
      have equality := localDenominator mode phase
      rw [Nat.eq_zero_of_le_zero zero, zero_mul] at equality
      exact denominatorPos.ne' equality.symm
    exact coefficient_scaling _ _ _ _ (point_factor_pos mode axis) localPos
      (common mode axis phase).2 (localDenominator mode phase)
  let zero := arithmetic.Integer.ZERO 292#usize
  let first := entry modes (0 : Fin 3)
  let second := entry modes (1 : Fin 3)
  let third := entry modes (2 : Fin 3)
  let referenceCoefficient := coefficientAt first axis (0 : Fin 2)
  unfold kernel.point_axis at actual
  simp only [entry_call modes 0#usize (by decide), entry_call phases 0#usize (by decide), bind_tc_ok] at actual
  unwrap_checked (kernel.point_mode first (entry phases (0 : Fin 3)) (axisWord axis) zero zero)
    as firstSums, firstCall at actual
  simp only [entry_call modes 1#usize (by decide), entry_call phases 1#usize (by decide), bind_tc_ok] at actual
  unwrap_checked (kernel.point_mode second (entry phases (1 : Fin 3)) (axisWord axis) firstSums.1 firstSums.2)
    as secondSums, secondCall at actual
  simp only [entry_call modes 2#usize (by decide), entry_call phases 2#usize (by decide), bind_tc_ok] at actual
  unwrap_checked (kernel.point_mode third (entry phases (2 : Fin 3)) (axisWord axis) secondSums.1 secondSums.2)
    as finalSums, finalCall at actual
  obtain ⟨finalLower, finalUpper⟩ := finalSums
  have axisInside : (axisWord axis).val < (3#usize : Usize).val := axis.isLt
  have firstFactor := point_factor_call modes chart 0 axis
  obtain ⟨base, baseCall, actual⟩ := bind_success (Array.index_usize first.cosine (axisWord axis)) _ _ actual
  have baseEq : base = referenceCoefficient :=
    Result.ok.inj (baseCall.symm.trans (entry_call first.cosine (axisWord axis) axisInside))
  subst base
  unwrap_checked (kernel.point_factor first.wave (axisWord axis)) as factor, factorCall at actual
  have factorEq : factor = pointFactor 0 axis :=
    core.result.Result.Ok.inj (Result.ok.inj (factorCall.symm.trans firstFactor))
  subst factor
  unwrap_checked (arithmetic.mul_word referenceCoefficient.denominator (pointFactor 0 axis))
    as resultDenom, denomCall at actual
  obtain ⟨resultExp, exponentCall, rest⟩ := bind_success (referenceCoefficient.binary_exponent - 48#i32) _ _ actual
  simp only [clone_call, bind_tc_ok] at rest
  have out : output = ⟨⟨finalLower, resultDenom, resultExp⟩, ⟨finalUpper, resultDenom, resultExp⟩⟩ := by
    simpa using rest.symm
  rw [out]
  have denominatorValue : natDenote resultDenom = denominator :=
    (mul_word_successful _ _ _ denomCall).trans (localDenominator 0 0)
  have exponentValue : resultExp.val = exponent.val - 48 := by
    rw [sub_value exponentCall, (common 0 axis 0).2]
    rfl
  have finalValue (value : Wide) : coefficientValue ⟨value, resultDenom, resultExp⟩ = wideReal value * unit := by
    change wideReal value * (2 : ℝ) ^ resultExp.val / (natDenote resultDenom : ℝ) = _
    rw [denominatorValue, exponentValue, mul_div_assoc]
    rfl
  simp only [pointContains, finalValue]
  have firstBounds := point_mode_enclose first point axis _ _ (zero, zero) firstSums unit positive
    (phaseBounds 0) firstFactor (scaled 0) firstCall
  have secondBounds := point_mode_enclose second point axis _ _ firstSums secondSums unit positive
    (phaseBounds 1) (point_factor_call modes chart 1 axis) (scaled 1) secondCall
  have thirdBounds := point_mode_enclose third point axis _ _ secondSums (finalLower, finalUpper) unit positive
    (phaseBounds 2) (point_factor_call modes chart 2 axis) (scaled 2) finalCall
  have zeroDenote : wideReal zero = 0 := by simp [wideReal, zero, zero_value]
  simp only [zeroDenote, zero_mul, zero_add] at firstBounds
  unfold modalPoint
  rw [Fin.sum_univ_three]
  constructor <;> linarith [firstBounds.1, firstBounds.2, secondBounds.1, secondBounds.2,
    thirdBounds.1, thirdBounds.2]

private theorem phase_contact (wave : Array I32 2#usize)
    (point : Array free_surface.phase.TurnCoordinate 2#usize) :
    free_surface.phase.evaluate wave point = NavierFreeSurfacePhaseSource.free_surface.phase.evaluate wave point := by
  with_unfolding_all rfl

/-- Every component of an actual point return encloses the trigonometric
synthesis of the same exact modal coefficients at the original turn words. -/
theorem successful_point_encloses (modes : Array VorticityMode 3#usize)
    (point : Array free_surface.phase.TurnCoordinate 2#usize)
    (output : Array VorticityInterval 3#usize)
    (actual : kernel.evaluate_point modes point = ok (.Ok output)) (chart : ModalChart modes) :
    ∀ axis : Fin 3, pointContains (entry output axis) (modalPoint modes point axis) := by
  let first := entry modes (0 : Fin 3)
  let second := entry modes (1 : Fin 3)
  let third := entry modes (2 : Fin 3)
  unfold kernel.evaluate_point at actual
  simp only [entry_call modes 0#usize (by decide), entry_call modes 1#usize (by decide),
    entry_call modes 2#usize (by decide), bind_tc_ok] at actual
  obtain ⟨firstPhase, firstCall, actual⟩ := bind_success (free_surface.phase.evaluate first.wave point) _ _ actual
  obtain ⟨secondPhase, secondCall, actual⟩ := bind_success (free_surface.phase.evaluate second.wave point) _ _ actual
  obtain ⟨thirdPhase, thirdCall, actual⟩ := bind_success (free_surface.phase.evaluate third.wave point) _ _ actual
  rw [phase_contact] at firstCall secondCall thirdCall
  let phases := Array.make 3#usize [firstPhase, secondPhase, thirdPhase]
  have bounds (mode : Fin 3) : Bounds (entry modes mode).wave point (entry phases mode) := by
    fin_cases mode
    · exact successful_encloses _ _ _ firstCall
    · exact successful_encloses _ _ _ secondCall
    · exact successful_encloses _ _ _ thirdCall
  unwrap_checked (kernel.point_axis modes phases 0#usize) as x, xCall at actual
  unwrap_checked (kernel.point_axis modes phases 1#usize) as y, yCall at actual
  unwrap_checked (kernel.point_axis modes phases 2#usize) as z, zCall at actual
  have same : output = Array.make 3#usize [x, y, z] := by simpa using actual.symm
  rw [same]
  intro axis
  fin_cases axis
  · exact point_axis_enclose modes point 0 phases x chart bounds xCall
  · exact point_axis_enclose modes point 1 phases y chart bounds yCall
  · exact point_axis_enclose modes point 2 phases z chart bounds zCall

end
end Navier.FreeSurfaceResponseCurl.Source
