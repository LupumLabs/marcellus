import Navier.FreeSurfaceResponseCurl.VolumeSource
import Navier.FreeSurfaceResponseCurl.VolumeGram

/-! The horizontal-period, full-depth, one-cell mean square of the signed
Cartesian curl difference. The original metre velocity fixes the units of the
curl, so the normalized square is in inverse seconds squared. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.VolumeMean

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters originalParameters)
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open VolumeSource
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Readout area normalization equals a physical integral over one square period. -/
theorem normalizedMean_eq_metres (p : Parameters) (f : Horizontal → ℝ) :
    normalizedMean p f = p.period⁻¹ * ∫ x in (0 : ℝ)..p.period,
      p.period⁻¹ * ∫ y in (0 : ℝ)..p.period, f ![x, y] := by
  let k := p.fundamental
  have nonzero : k ≠ 0 := p.fundamental_pos.ne'
  have periodRatio : period / k = p.period := rfl
  have scale (x y : ℝ) : k⁻¹ • (![x, y] : Horizontal) = ![x / k, y / k] := by
    funext i
    fin_cases i <;> simp [div_eq_inv_mul]
  have inner (x : ℝ) :
      (∫ y in (0 : ℝ)..period, f ![x / k, y / k]) =
        k * (∫ y in (0 : ℝ)..p.period, f ![x / k, y]) := by
    simpa only [zero_div, periodRatio, smul_eq_mul] using
      intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := period)
        (fun y => f ![x / k, y]) nonzero
  have outer :
      (∫ x in (0 : ℝ)..period, p.period⁻¹ * ∫ y in (0 : ℝ)..p.period, f ![x / k, y]) =
        k * (∫ x in (0 : ℝ)..p.period, p.period⁻¹ * ∫ y in (0 : ℝ)..p.period, f ![x, y]) := by
    simpa only [zero_div, periodRatio, smul_eq_mul] using
      intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := period)
        (fun x => p.period⁻¹ * ∫ y in (0 : ℝ)..p.period, f ![x, y]) nonzero
  have scaleFactor : period⁻¹ * k = p.period⁻¹ := by
    rw [← periodRatio, inv_div, div_eq_mul_inv, mul_comm]
  change period⁻¹ * (∫ x in (0 : ℝ)..period,
    period⁻¹ * ∫ y in (0 : ℝ)..period, f (k⁻¹ • ![x, y])) = _
  simp_rw [scale, inner, ← mul_assoc, scaleFactor]
  rw [outer, ← mul_assoc, scaleFactor]

/-- The normalized full-volume mean square of a scalar metre-coordinate field
at a fixed time, from the reference bed to the reference surface. -/
def volumeMeanSquare (p : Parameters) (f : ℝ → Horizontal → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1,
    normalizedMean p (fun x => f (p.physical.1.depth * r - p.physical.1.depth) x ^ 2)

/-- The signed difference of the physical curl components at the same seconds
and metre coordinates. -/
def curlDifference {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (seconds : ℝ) (axis : Fin 3) (z : ℝ) (x : Horizontal) : ℝ :=
  cartesianCurl (MatchedPoint.velocityAt candidate candidateAdmitted seconds) z x axis -
    cartesianCurl (MatchedPoint.velocityAt control controlAdmitted seconds) z x axis

def normalizedCellMeanSquare {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (axis : Fin 3) : ℝ :=
  ∫ theta in (0 : ℝ)..1, volumeMeanSquare (originalParameters control controlAdmitted)
    (curlDifference candidateAdmitted controlAdmitted (TimeQuadratic.cellSeconds candidate theta) axis)

/-- Mean square in physical seconds and metres over the reference slab and one
candidate cell. The matched-clock theorem aligns this with the control cell. -/
def physicalCellMeanSquare {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (axis : Fin 3) : ℝ :=
  let p := originalParameters control controlAdmitted
  let start := wordValue candidate.start.bits.val
  let duration := wordValue candidate.duration.bits.val
  (duration * p.physical.1.depth)⁻¹ * ∫ seconds in start..start + duration,
    ∫ z in -p.physical.1.depth..(0 : ℝ),
      normalizedMean p (fun x => curlDifference candidateAdmitted controlAdmitted seconds axis z x ^ 2)

/-- Normalizing by depth and duration cancels the Jacobians of both affine charts. -/
theorem normalizedCellMeanSquare_eq_physical {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (durationPositive : PositiveWord candidate.duration.bits.val) (axis : Fin 3) :
    normalizedCellMeanSquare candidateAdmitted controlAdmitted axis =
      physicalCellMeanSquare candidateAdmitted controlAdmitted axis := by
  let p := originalParameters control controlAdmitted
  let h := p.physical.1.depth
  let start := wordValue candidate.start.bits.val
  let dt := wordValue candidate.duration.bits.val
  let f (seconds z : ℝ) := normalizedMean p
    (fun x => curlDifference candidateAdmitted controlAdmitted seconds axis z x ^ 2)
  have depthChange (seconds : ℝ) :
      h * (∫ r in (0 : ℝ)..1, f seconds (h * r - h)) =
        ∫ z in -h..(0 : ℝ), f seconds z := by
    simpa only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one, add_neg_cancel,
      sub_eq_add_neg, add_comm (-h)] using
      intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) (f seconds) h (-h)
  have timeChange :
      dt * (∫ theta in (0 : ℝ)..1, ∫ z in -h..(0 : ℝ), f (start + dt * theta) z) =
        ∫ seconds in start..start + dt, ∫ z in -h..(0 : ℝ), f seconds z := by
    simpa only [smul_eq_mul, mul_zero, add_zero, mul_one] using
      intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
        (fun seconds => ∫ z in -h..(0 : ℝ), f seconds z) dt start
  have positive : 0 < dt * h := mul_pos (wordValue_positive _ durationPositive) p.physical.2.depth
  change (∫ theta in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, f (start + dt * theta) (h * r - h)) =
    (dt * h)⁻¹ * ∫ seconds in start..start + dt, ∫ z in -h..(0 : ℝ), f seconds z
  rw [← timeChange]
  simp_rw [← depthChange, intervalIntegral.integral_const_mul]
  rw [← mul_assoc dt h, ← mul_assoc ((dt * h)⁻¹), inv_mul_cancel₀ positive.ne', one_mul]

private theorem receipt_curl_at (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (durationPositive : PositiveWord receipt.duration.bits.val) (r theta : ℝ)
    (x : Horizontal) (axis : Fin 3) :
    let p := originalParameters receipt admitted
    cartesianCurl (MatchedPoint.velocityAt receipt admitted (TimeQuadratic.cellSeconds receipt theta))
      (p.physical.1.depth * r - p.physical.1.depth) x axis =
      physicalHeight p (fun mode => receiptDepthCoefficient receipt admitted r theta mode axis) x := by
  have localTime : (TimeQuadratic.cellSeconds receipt theta - wordValue receipt.start.bits.val) /
      wordValue receipt.duration.bits.val = theta := by
    simp [TimeQuadratic.cellSeconds, (wordValue_positive _ durationPositive).ne']
  simp only [MatchedPoint.velocityAt, localTime, cartesianCurl_eq, depthCoordinate_at, receiptDepthCoefficient]

/-- Parseval for the six real catalogue phases, applied after subtracting the
physical Cartesian curl components at the shared depth and time. -/
theorem horizontal_mean_square_eq {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (sameParameters : candidate.operator.«parameters».bits = control.operator.«parameters».bits)
    (clock : TimeQuadratic.CommonClock candidate control) (r theta : ℝ) (axis : Fin 3) :
    let p := originalParameters control controlAdmitted
    normalizedMean p (fun x => curlDifference candidateAdmitted controlAdmitted
      (TimeQuadratic.cellSeconds candidate theta) axis
      (p.physical.1.depth * r - p.physical.1.depth) x ^ 2) =
      ∑ mode : Fin 3, ∑ phase : Fin 2,
        coefficientDifferenceAt candidateAdmitted controlAdmitted mode axis phase r theta ^ 2 := by
  intro p
  let difference (mode : Fin 3) : PhaseVector :=
    receiptDepthCoefficient candidate candidateAdmitted r theta mode axis -
      receiptDepthCoefficient control controlAdmitted r theta mode axis
  have realization (x : Horizontal) :
      curlDifference candidateAdmitted controlAdmitted (TimeQuadratic.cellSeconds candidate theta)
        axis (p.physical.1.depth * r - p.physical.1.depth) x = physicalHeight p difference x := by
    have candidateCurl := receipt_curl_at candidate candidateAdmitted clock.candidate_duration_positive
      r theta x axis
    have controlCurl := receipt_curl_at control controlAdmitted clock.control_duration_positive
      r theta x axis
    dsimp only at candidateCurl controlCurl
    rw [TimeQuadratic.same_parameters candidate control candidateAdmitted controlAdmitted sameParameters]
      at candidateCurl
    rw [curlDifference, candidateCurl, clock.cellSeconds_eq theta, controlCurl]
    simp [p, physicalHeight, bandHeight, height, difference, inner_sub_right, Finset.sum_sub_distrib]
  simp only [realization, physicalHeight_mean_square, PiLp.norm_sq_eq_of_L2,
    Real.norm_eq_abs, sq_abs, difference, PiLp.sub_apply, coefficientDifferenceAt]

theorem depthWord_eq_node (i : Fin 10) : wordValue (depthWord i).bits.val = (VolumeGram.depthNode i : ℝ) := by
  rw [depthWord_value]
  fin_cases i <;> norm_num [depthSixteenths, VolumeGram.depthNode]

theorem timeNode_eq (j : Fin 3) : TimeQuadratic.node j = (VolumeGram.timeNode j : ℝ) := by
  fin_cases j <;> norm_num [TimeQuadratic.node, VolumeGram.timeNode]

/-- The tensor interpolant of signed native returns gives the physical modal
difference at every normalized depth and time. -/
theorem coefficient_interpolant_eq {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (candidateSamples : SourceSamples candidate) (controlSamples : SourceSamples control)
    (mode axis : Fin 3) (phase : Fin 2) (r theta : ℝ) :
    VolumeGram.interpolate (sampleDifference candidateSamples controlSamples mode axis phase) r theta =
      coefficientDifferenceAt candidateAdmitted controlAdmitted mode axis phase r theta := by
  refine VolumeGram.interpolate_eq _ _
    (difference_depth_polynomial candidateAdmitted controlAdmitted mode axis phase)
    (difference_time_polynomial candidateAdmitted controlAdmitted mode axis phase) ?_ r theta
  intro i j
  rw [sample_difference_eq candidateAdmitted controlAdmitted, depthWord_eq_node, timeNode_eq]

/-- Exact rational contraction of the thirty signed returns for each of the
six catalogue phases of one Cartesian component. -/
def componentMeanSquareQ {candidate control : Receipt} (candidateSamples : SourceSamples candidate)
    (controlSamples : SourceSamples control) (axis : Fin 3) : ℚ :=
  ∑ mode : Fin 3, ∑ phase : Fin 2,
    VolumeGram.energy (sampleDifference candidateSamples controlSamples mode axis phase)

private theorem integral_sum_phases (f : Fin 3 → Fin 2 → ℝ → ℝ) (continuous : ∀ i j, Continuous (f i j)) :
    (∫ x in (0 : ℝ)..1, ∑ i, ∑ j, f i j x) =
      ∑ i, ∑ j, ∫ x in (0 : ℝ)..1, f i j x := by
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    exact intervalIntegral.integral_finsetSum (fun j _ => (continuous i j).intervalIntegrable _ _)
  · intro i _
    exact (continuous_finsetSum _ (fun j _ => continuous i j)).intervalIntegrable _ _

private theorem integral_sum_phases_tensor (f : Fin 3 → Fin 2 → ℝ → ℝ → ℝ)
    (continuous : ∀ i j, Continuous (fun q : ℝ × ℝ => f i j q.1 q.2)) :
    (∫ theta in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, ∑ i, ∑ j, f i j r theta) =
      ∑ i, ∑ j, ∫ theta in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, f i j r theta := by
  have inner (theta : ℝ) :
      (∫ r in (0 : ℝ)..1, ∑ i, ∑ j, f i j r theta) =
        ∑ i, ∑ j, ∫ r in (0 : ℝ)..1, f i j r theta := by
    apply integral_sum_phases
    intro i j
    exact (continuous i j).comp (f := fun r : ℝ => (r, theta))
      (continuous_id.prodMk continuous_const)
  have outer (i : Fin 3) (j : Fin 2) :
      Continuous (fun theta : ℝ => ∫ r in (0 : ℝ)..1, f i j r theta) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun theta r => f i j r theta)
    exact (continuous i j).comp (f := fun q : ℝ × ℝ => (q.2, q.1))
      (continuous_snd.prodMk continuous_fst)
  simp_rw [inner]
  exact integral_sum_phases _ outer

theorem successful_source_matched_cell_mean_square_normalized {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (candidateSamples : SourceSamples candidate) (controlSamples : SourceSamples control)
    (sameParameters : candidate.operator.«parameters».bits = control.operator.«parameters».bits)
    (clock : TimeQuadratic.CommonClock candidate control) (axis : Fin 3) :
    (componentMeanSquareQ candidateSamples controlSamples axis : ℝ) =
      normalizedCellMeanSquare candidateAdmitted controlAdmitted axis := by
  let square (mode : Fin 3) (phase : Fin 2) (r theta : ℝ) :=
    coefficientDifferenceAt candidateAdmitted controlAdmitted mode axis phase r theta ^ 2
  have continuous (mode : Fin 3) (phase : Fin 2) :
      Continuous (fun q : ℝ × ℝ => square mode phase q.1 q.2) :=
    (coefficientDifference_continuous candidateAdmitted controlAdmitted mode axis phase).pow 2
  simp only [componentMeanSquareQ, Rat.cast_sum, VolumeGram.energy_eq_interpolate,
    coefficient_interpolant_eq candidateAdmitted controlAdmitted candidateSamples controlSamples,
    normalizedCellMeanSquare, volumeMeanSquare,
    horizontal_mean_square_eq candidateAdmitted controlAdmitted sameParameters clock]
  exact (integral_sum_phases_tensor square continuous).symm

/-- Exact rational mean-square error for one Cartesian curl component of the
candidate and control on their common physical chart and cell. -/
theorem successful_source_matched_cell_mean_square {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (candidateSamples : SourceSamples candidate) (controlSamples : SourceSamples control)
    (sameParameters : candidate.operator.«parameters».bits = control.operator.«parameters».bits)
    (clock : TimeQuadratic.CommonClock candidate control) (axis : Fin 3) :
    (componentMeanSquareQ candidateSamples controlSamples axis : ℝ) =
      physicalCellMeanSquare candidateAdmitted controlAdmitted axis :=
  (successful_source_matched_cell_mean_square_normalized candidateAdmitted controlAdmitted
    candidateSamples controlSamples sameParameters clock axis).trans
    (normalizedCellMeanSquare_eq_physical candidateAdmitted controlAdmitted
      clock.candidate_duration_positive axis)

def totalMeanSquareQ {candidate control : Receipt} (candidateSamples : SourceSamples candidate)
    (controlSamples : SourceSamples control) : ℚ :=
  ∑ axis : Fin 3, componentMeanSquareQ candidateSamples controlSamples axis

/-- Summing the three contractions gives the sum of the physical mean-square
errors over the three Cartesian components, on one common chart. -/
theorem successful_source_matched_cell_total_mean_square {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (candidateSamples : SourceSamples candidate) (controlSamples : SourceSamples control)
    (sameParameters : candidate.operator.«parameters».bits = control.operator.«parameters».bits)
    (clock : TimeQuadratic.CommonClock candidate control) :
    (totalMeanSquareQ candidateSamples controlSamples : ℝ) =
      ∑ axis : Fin 3, physicalCellMeanSquare candidateAdmitted controlAdmitted axis := by
  simp only [totalMeanSquareQ, Rat.cast_sum, successful_source_matched_cell_mean_square
    candidateAdmitted controlAdmitted candidateSamples controlSamples sameParameters clock]

end
end Navier.FreeSurfaceResponseCurl.VolumeMean
