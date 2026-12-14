import Navier.FreeSurfaceResponseCurl.Stretching.CellSourceOperands
import Navier.FreeSurfaceResponseCurl.VolumeMean

/-! Exact signed area and depth means throughout the successor cell, and the
mean over its physical duration, from one capture of the original rows. -/

open Aeneas Aeneas.Std Result NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Stretching.CellSource

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters capturedRows originalParameters)
open Navier.Semantics FreeSurfaceHorizontalRealization
open free_surface.response.catalogue_observation (CellLocalTime)
open free_surface.response.vorticity
open CellPolynomial
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Exactly one call returns the six original mode-phase rows. -/
structure Sample (receipt : Receipt) where
  depth : VorticityDepth
  time : CellLocalTime
  input : VorticityWords
  captured : capture_words receipt depth time = ok (.Ok input)

/-- The normalized real phase convention contributes the common factor `√2 / 2`. -/
def stretchingPolynomial (input : VorticityWords) : Polynomial (Polynomial ℚ) :=
  ∑ i : Fin 3, ∑ j : Fin 3, triadFold (fun mode phase => curlPolynomial input mode i phase)
    (fun mode phase => gradientPolynomial input mode i j phase) (fun mode phase => curlPolynomial input mode j phase)

private theorem phaseProduct_degree {a b c : Fin 2 → Polynomial (Polynomial ℚ)}
    (ha : ∀ ph, HasDegree (a ph) 9 2) (hb : ∀ ph, HasDegree (b ph) 9 2)
    (hc : ∀ ph, HasDegree (c ph) 9 2) : HasDegree (triadPhaseProduct a b c) 27 6 :=
  ((((ha 0).mul (hb 0)).sub ((ha 1).mul (hb 1))).mul (hc 0)).add
    ((((ha 1).mul (hb 0)).add ((ha 0).mul (hb 1))).mul (hc 1))

private theorem triadFold_degree {a b c : Fin 3 → Fin 2 → Polynomial (Polynomial ℚ)}
    (ha : ∀ mode ph, HasDegree (a mode ph) 9 2) (hb : ∀ mode ph, HasDegree (b mode ph) 9 2)
    (hc : ∀ mode ph, HasDegree (c mode ph) 9 2) : HasDegree (triadFold a b c) 27 6 := by
  unfold triadFold
  refine HasDegree.add ?_ (phaseProduct_degree (hc 0) (hb 1) (ha 2))
  refine HasDegree.add ?_ (phaseProduct_degree (hc 0) (ha 1) (hb 2))
  refine HasDegree.add ?_ (phaseProduct_degree (hb 0) (hc 1) (ha 2))
  refine HasDegree.add ?_ (phaseProduct_degree (hb 0) (ha 1) (hc 2))
  exact (phaseProduct_degree (ha 0) (hb 1) (hc 2)).add (phaseProduct_degree (ha 0) (hc 1) (hb 2))

theorem stretchingPolynomial_degree (input : VorticityWords) : HasDegree (stretchingPolynomial input) 27 6 := by
  unfold stretchingPolynomial
  refine HasDegree.sum _ _ fun i _ => HasDegree.sum _ _ fun j _ => ?_
  exact triadFold_degree (fun mode => curlPolynomial_degree input mode i)
    (fun mode => gradientPolynomial_degree input mode i j) (fun mode => curlPolynomial_degree input mode j)

def midplanePolynomial (input : VorticityWords) : Polynomial ℚ :=
  depthAt (stretchingPolynomial input) (1 / 2)

def columnPolynomial (input : VorticityWords) : Polynomial ℚ :=
  depthMoment (stretchingPolynomial input)

theorem midplanePolynomial_degree (input : VorticityWords) : (midplanePolynomial input).natDegree ≤ 6 :=
  (stretchingPolynomial_degree input).depthAt _

theorem columnPolynomial_degree (input : VorticityWords) : (columnPolynomial input).natDegree ≤ 6 :=
  (stretchingPolynomial_degree input).depthMoment

/-- The exact rational factor of the physical signed mean in `s⁻³`. -/
def cellMeanQ (input : VorticityWords) : ℚ := timeMean (columnPolynomial input)

def areaStretching (receipt : Receipt) (admitted : AdmittedParameters receipt) (seconds z : ℝ) : ℝ :=
  normalizedMean (originalParameters receipt admitted)
    (stretchingDensity (MatchedPoint.velocityAt receipt admitted seconds) z)

theorem areaStretching_eq_metres (receipt : Receipt) (admitted : AdmittedParameters receipt) (seconds z : ℝ) :
    let p := originalParameters receipt admitted
    areaStretching receipt admitted seconds z = p.period⁻¹ * ∫ x in (0 : ℝ)..p.period,
      p.period⁻¹ * ∫ y in (0 : ℝ)..p.period,
        stretchingDensity (MatchedPoint.velocityAt receipt admitted seconds) z ![x, y] :=
  VolumeMean.normalizedMean_eq_metres _ _

/-- The average between `-h` and the reference surface in metres. -/
def depthMeanStretching (receipt : Receipt) (admitted : AdmittedParameters receipt) (seconds h : ℝ) : ℝ :=
  h⁻¹ * ∫ z in -h..(0 : ℝ), areaStretching receipt admitted seconds z

/-- Depth average from the receipt's reference bed to reference surface. -/
def columnStretching (receipt : Receipt) (admitted : AdmittedParameters receipt) (seconds : ℝ) : ℝ :=
  depthMeanStretching receipt admitted seconds (originalParameters receipt admitted).physical.1.depth

/-- Physical area, depth and time average over one complete successor cell. -/
def physicalCellStretching (receipt : Receipt) (admitted : AdmittedParameters receipt) : ℝ :=
  let h := (originalParameters receipt admitted).physical.1.depth
  let start := wordValue receipt.start.bits.val
  let dt := wordValue receipt.duration.bits.val
  (dt * h)⁻¹ * ∫ seconds in start..start + dt,
    ∫ z in -h..(0 : ℝ), areaStretching receipt admitted seconds z

private theorem velocity_cellSeconds (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (durationPositive : PositiveWord receipt.duration.bits.val) (theta : ℝ) :
    MatchedPoint.velocityAt receipt admitted (TimeQuadratic.cellSeconds receipt theta) =
      physicalVelocity (originalParameters receipt admitted)
        (rowPolynomials .poloidal (capturedRows receipt) theta)
        (rowPolynomials .transverse (capturedRows receipt) theta) := by
  simp [MatchedPoint.velocityAt, TimeQuadratic.cellSeconds, (wordValue_positive _ durationPositive).ne']

private theorem stretchingPolynomial_eval (input : VorticityWords) (r theta : ℝ) :
    CellPolynomial.eval (stretchingPolynomial input) r theta = ∑ i : Fin 3, ∑ j : Fin 3, triadFold
      (fun mode phase => CellPolynomial.eval (curlPolynomial input mode i phase) r theta)
      (fun mode phase => CellPolynomial.eval (gradientPolynomial input mode i j phase) r theta)
      (fun mode phase => CellPolynomial.eval (curlPolynomial input mode j phase) r theta) := by
  simp only [CellPolynomial.eval, stretchingPolynomial, map_sum, triadFold_map]

/-- The rational contraction evaluates to the signed physical area mean at
every depth and time, using the actual Cartesian derivative of the velocity. -/
theorem successful_horizontal_stretching {receipt : Receipt} (admitted : AdmittedParameters receipt)
    (sample : Sample receipt) (durationPositive : PositiveWord receipt.duration.bits.val) (r theta : ℝ) :
    let h := (originalParameters receipt admitted).physical.1.depth
    areaStretching receipt admitted (TimeQuadratic.cellSeconds receipt theta) (h * r - h) =
      (Real.sqrt 2 / 2) * CellPolynomial.eval (stretchingPolynomial sample.input) r theta := by
  dsimp only [areaStretching]
  rw [velocity_cellSeconds receipt admitted durationPositive]
  change normalizedMean _ (fun x => stretchingDensity (physicalVelocity _ _ _) _ x) = _
  simp only [stretchingDensity, cartesianGradient_eq, cartesianCurl_eq, depthCoordinate_at]
  rw [normalizedMean_modal_stretching, stretchingPolynomial_eval]
  simp only [gradientPolynomial_eval receipt admitted sample.depth sample.time sample.input sample.captured,
    curlPolynomial_eval receipt admitted sample.depth sample.time sample.input sample.captured,
    VolumeSource.receiptDepthCoefficient]

theorem successful_midplane_timePolynomial {receipt : Receipt} (admitted : AdmittedParameters receipt)
    (sample : Sample receipt) (durationPositive : PositiveWord receipt.duration.bits.val) (theta : ℝ) :
    let h := (originalParameters receipt admitted).physical.1.depth
    areaStretching receipt admitted (TimeQuadratic.cellSeconds receipt theta) (-h / 2) =
      (Real.sqrt 2 / 2) * timeValue (midplanePolynomial sample.input) theta := by
  intro h
  rw [midplanePolynomial, depthAt_value]
  push_cast
  have coordinate : h * (1 / 2) - h = -h / 2 := by ring
  rw [← coordinate]
  exact successful_horizontal_stretching admitted sample durationPositive (1 / 2) theta

theorem successful_column_timePolynomial {receipt : Receipt} (admitted : AdmittedParameters receipt)
    (sample : Sample receipt) (durationPositive : PositiveWord receipt.duration.bits.val) (theta : ℝ) :
    columnStretching receipt admitted (TimeQuadratic.cellSeconds receipt theta) =
      (Real.sqrt 2 / 2) * timeValue (columnPolynomial sample.input) theta := by
  rw [columnPolynomial, depthMoment_value, ← intervalIntegral.integral_const_mul]
  simp_rw [← successful_horizontal_stretching admitted sample durationPositive _ theta]
  exact (normalizedDepthIntegral_eq_physical _ (originalParameters receipt admitted).physical.2.depth).symm

/-- The signed full-cell mean uses the physical derivative in metres and the
actual positive duration in seconds of the receipt. -/
theorem successful_source_cell_mean {receipt : Receipt} (admitted : AdmittedParameters receipt)
    (sample : Sample receipt) (durationPositive : PositiveWord receipt.duration.bits.val) :
    physicalCellStretching receipt admitted = (Real.sqrt 2 / 2) * (cellMeanQ sample.input : ℝ) := by
  rw [cellMeanQ, columnPolynomial, cellMean_eq_integral, ← intervalIntegral.integral_const_mul]
  simp_rw [← intervalIntegral.integral_const_mul,
    ← successful_horizontal_stretching admitted sample durationPositive]
  exact (normalizedCellIntegral_eq_physical (areaStretching receipt admitted) _
    (wordValue_positive _ durationPositive) (originalParameters receipt admitted).physical.2.depth).symm

/-- The cell result agrees at the captured coordinate with the original point
factor that uses the actual signed modal curl return. -/
theorem successful_sample_stretching_factor_eq {receipt : Receipt} (admitted : AdmittedParameters receipt)
    (sample : Sample receipt) (durationPositive : PositiveWord receipt.duration.bits.val)
    (output : Array VorticityMode 3#usize)
    (depthAdmitted : CatalogueObservation.TimeWord.Admitted sample.depth.bits.val)
    (timeAdmitted : CatalogueObservation.TimeWord.Admitted sample.time.bits.val)
    (evaluated : kernel.evaluate sample.input = ok (.Ok output)) :
    CellPolynomial.eval (stretchingPolynomial sample.input) (wordValue sample.depth.bits.val)
      (wordValue sample.time.bits.val) = (horizontalStretchingFactor sample.input output : ℝ) := by
  have polynomial := successful_horizontal_stretching admitted sample durationPositive
    (wordValue sample.depth.bits.val) (wordValue sample.time.bits.val)
  dsimp only [areaStretching] at polynomial
  rw [velocity_cellSeconds receipt admitted durationPositive] at polynomial
  have point := successful_source_horizontal_stretching receipt admitted sample.depth sample.time
    sample.input output depthAdmitted timeAdmitted sample.captured evaluated
  exact (mul_left_cancel₀ (show Real.sqrt 2 / 2 ≠ 0 by positivity)) (polynomial.symm.trans point)

private theorem scaled_product_negative (a b : ℝ) :
    ((Real.sqrt 2 / 2) * a) * ((Real.sqrt 2 / 2) * b) < 0 ↔ a * b < 0 := by
  rw [show (Real.sqrt 2 / 2 * a) * (Real.sqrt 2 / 2 * b) =
    (Real.sqrt 2 / 2) ^ 2 * (a * b) by ring]
  simpa only [mul_zero] using (mul_lt_mul_iff_of_pos_left (b := a * b) (c := 0)
    (show 0 < (Real.sqrt 2 / 2) ^ 2 by positivity))

/-- A strict sign comparison at the common physical midpoint and instant. -/
theorem matched_midplane_opposite_iff {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (candidateSample : Sample candidate) (controlSample : Sample control)
    (sameParameters : candidate.operator.«parameters».bits = control.operator.«parameters».bits)
    (clock : TimeQuadratic.CommonClock candidate control) (theta : ℝ) :
    let z := -(originalParameters control controlAdmitted).physical.1.depth / 2
    let seconds := TimeQuadratic.cellSeconds candidate theta
    areaStretching candidate candidateAdmitted seconds z * areaStretching control controlAdmitted seconds z < 0 ↔
      timeValue (midplanePolynomial candidateSample.input) theta *
        timeValue (midplanePolynomial controlSample.input) theta < 0 := by
  dsimp only
  have left := successful_midplane_timePolynomial candidateAdmitted candidateSample clock.candidate_duration_positive theta
  have right := successful_midplane_timePolynomial controlAdmitted controlSample clock.control_duration_positive theta
  dsimp only at left right
  rw [TimeQuadratic.same_parameters candidate control candidateAdmitted controlAdmitted sameParameters] at left
  rw [← clock.cellSeconds_eq theta] at right
  rw [left, right]
  exact scaled_product_negative _ _

/-- A strict sign comparison of the two separately signed means on the
common physical column and at the same instant. -/
theorem matched_column_opposite_iff {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (candidateSample : Sample candidate) (controlSample : Sample control)
    (sameParameters : candidate.operator.«parameters».bits = control.operator.«parameters».bits)
    (clock : TimeQuadratic.CommonClock candidate control) (theta : ℝ) :
    let h := (originalParameters control controlAdmitted).physical.1.depth
    let seconds := TimeQuadratic.cellSeconds candidate theta
    depthMeanStretching candidate candidateAdmitted seconds h *
      depthMeanStretching control controlAdmitted seconds h < 0 ↔
      timeValue (columnPolynomial candidateSample.input) theta *
        timeValue (columnPolynomial controlSample.input) theta < 0 := by
  dsimp only
  have left := successful_column_timePolynomial candidateAdmitted candidateSample clock.candidate_duration_positive theta
  have right := successful_column_timePolynomial controlAdmitted controlSample clock.control_duration_positive theta
  unfold columnStretching at left right
  rw [TimeQuadratic.same_parameters candidate control candidateAdmitted controlAdmitted sameParameters] at left
  rw [← clock.cellSeconds_eq theta] at right
  rw [left, right]
  exact scaled_product_negative _ _

end
end Navier.FreeSurfaceResponseCurl.Stretching.CellSource
