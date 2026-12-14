import Navier.FreeSurfaceResponseCurl.Stretching.CellPolynomial
import Navier.FreeSurfaceResponseCurl.Stretching.Source
import Navier.FreeSurfaceResponseCurl.VolumeSource

/-! Exact modal gradient and curl throughout a cell from the six original rows
of one capture. The acquisition depth and time are only used for readout contact. -/

open Aeneas Aeneas.Std Result NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Stretching.CellSource

open Polynomial
open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponse.ResidualWords (rationalWord rationalWord_cast)
open Navier.FreeSurfaceResponseDetail (Receipt RowWords Sector spatial)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters capturedRows captured_depth
  captured_frequency captured_waveSquare integerWaveSquare originalParameters same_base_fields)
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeTraction
open free_surface.response.catalogue_observation (CellLocalTime)
open free_surface.response.vorticity
open Source (capture_words_eq coefficientAt packet packet_rows)
open CellPolynomial
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private abbrev Tensor := Polynomial (Polynomial ℚ)

private def rowTensor (sector : Sector) (row : RowWords) : Tensor :=
  ∑ i : Fin 8, C (amplitudePolynomialQ row sector i) * (shapeQ sector i).map C

private theorem rowTensor_specialize (sector : Sector) (row : RowWords) (theta : ℝ) :
    (rowTensor sector row).map (timeValueRingHom theta) = rowPolynomial sector row theta := by
  have constants : (timeValueRingHom theta).comp (C : ℚ →+* Polynomial ℚ) = algebraMap ℚ ℝ := by
    ext q
    simp [timeValueRingHom]
  simp only [rowTensor, rowPolynomial, spatial, smul_eq_C_mul, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_map, constants]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← shapeQ_map]
  congr 1
  rw [show timeValueRingHom theta (amplitudePolynomialQ row sector i) =
    (amplitudePolynomialQ row sector i).eval₂ (algebraMap ℚ ℝ) theta from rfl,
    amplitudePolynomialQ_eval]

private theorem rowTensor_degree (sector : Sector) (row : RowWords) : HasDegree (rowTensor sector row) 9 2 := by
  apply HasDegree.sum
  intro i _
  have shapeDegree : (shapeQ sector i).natDegree ≤ 9 := by
    open Navier.FreeSurfaceResponseResidualSource.PhysicalBasis in
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k outside
    cases sector with
    | poloidal => exact poloidal_support i k (by omega)
    | transverse => simp [shapeQ, Polynomial.coeff_derivative, zeta_support i (k + 1) (by omega)]
  simpa only [zero_add, add_zero] using
    (HasDegree.C (amplitudePolynomialQ_degree row sector i)).mul (HasDegree.map_C shapeDegree)

private theorem eval_rowJet (sector : Sector) (row : RowWords) (order : ℕ) (r theta : ℝ) :
    CellPolynomial.eval (Polynomial.derivative^[order] (rowTensor sector row)) r theta =
      (Polynomial.derivative^[order] (rowPolynomial sector row theta)).eval r := by
  change (Polynomial.derivative^[order] (rowTensor sector row)).eval₂ (timeValueRingHom theta) r = _
  rw [← Polynomial.eval_map, ← Polynomial.iterate_derivative_map, rowTensor_specialize]

private def constant (q : ℚ) : Tensor := C (C q)

@[simp] private theorem eval_constant (q : ℚ) (r theta : ℝ) :
    evalRingHom r theta (constant q) = (q : ℝ) := by
  change (C (C q)).eval₂ (timeValueRingHom theta) r = (q : ℝ)
  simp [timeValueRingHom]

/-- The nine component-first gradient coefficient polynomials of a single capture. -/
def gradientPolynomial (input : VorticityWords) (mode i j : Fin 3) (phase : Fin 2) :
    Polynomial (Polynomial ℚ) :=
  let rows := Source.rows input
  let base := (rows 0 0).«parameters»
  let h := rationalWord (entry base (0 : Fin 6)).val
  let k₀ := rationalWord (entry base (5 : Fin 6)).val
  let k (axis : Fin 2) := k₀ * (rowWave (rows mode 0) axis : ℚ)
  let q := k₀ ^ 2 * (integerWaveSquare (rows mode 0) : ℚ)
  let w := fun ph => rowTensor .poloidal (rows mode ph)
  let b := fun ph => rowTensor .transverse (rows mode ph)
  scaledGradientEntry (constant h⁻¹) (fun axis => constant (k axis))
    (fun axis => constant (k axis / (q * h))) w (fun ph => (w ph).derivative)
    (fun ph => (w ph).derivative.derivative) b (fun ph => (b ph).derivative) i j phase

private theorem turn_degree {a : Fin 2 → Tensor} (ha : ∀ ph, HasDegree (a ph) 9 2) (ph : Fin 2) :
    HasDegree (quarterTurn a ph) 9 2 := by
  fin_cases ph
  · exact ha 1
  · exact (ha 0).neg

private theorem velocity_degree {k scale w wr b : Fin 2 → Tensor}
    (hk : ∀ a, HasDegree (k a) 0 0) (hs : ∀ a, HasDegree (scale a) 0 0)
    (hw : ∀ ph, HasDegree (w ph) 9 2) (hwr : ∀ ph, HasDegree (wr ph) 9 2)
    (hb : ∀ ph, HasDegree (b ph) 9 2) (i : Fin 3) (ph : Fin 2) :
    HasDegree (scaledVelocityEntry k scale w wr b i ph) 9 2 := by
  refine Fin.lastCases ?_ (fun component => ?_) i
  · simpa only [scaledVelocityEntry, Fin.lastCases_last] using hw ph
  · have transverse : HasDegree (![ - k 1, k 0] component) 0 0 := by
      fin_cases component
      · exact (hk 1).neg
      · exact hk 0
    simpa only [scaledVelocityEntry, Fin.lastCases_castSucc, zero_add] using
      ((hs component).mul (turn_degree hwr ph)).add (transverse.mul (hb ph))

theorem gradientPolynomial_degree (input : VorticityWords) (mode i j : Fin 3) (phase : Fin 2) :
    HasDegree (gradientPolynomial input mode i j phase) 9 2 := by
  unfold gradientPolynomial
  dsimp only
  have constantDegree (x : ℚ) : HasDegree (constant x) 0 0 := HasDegree.CC x
  refine Fin.lastCases ?_ (fun direction => ?_) j
  · rw [scaledGradientEntry, Fin.lastCases_last]
    exact (constantDegree _).mul (velocity_degree (fun _ => constantDegree _) (fun _ => constantDegree _)
      (fun ph => (rowTensor_degree .poloidal (Source.rows input mode ph)).derivative)
      (fun ph => (rowTensor_degree .poloidal (Source.rows input mode ph)).derivative.derivative)
      (fun ph => (rowTensor_degree .transverse (Source.rows input mode ph)).derivative) i phase)
  · rw [scaledGradientEntry, Fin.lastCases_castSucc]
    exact (constantDegree _).mul (turn_degree (fun ph => velocity_degree
      (fun _ => constantDegree _) (fun _ => constantDegree _)
      (fun ph => rowTensor_degree .poloidal (Source.rows input mode ph))
      (fun ph => (rowTensor_degree .poloidal (Source.rows input mode ph)).derivative)
      (fun ph => rowTensor_degree .transverse (Source.rows input mode ph)) i ph) phase)

/-- Signed curl reassembled from the same component derivatives, as a polynomial
at all depths and times. -/
def curlPolynomial (input : VorticityWords) (mode axis : Fin 3) (phase : Fin 2) :
    Polynomial (Polynomial ℚ) :=
  curlEntry (fun i j => gradientPolynomial input mode i j phase) axis

theorem curlPolynomial_degree (input : VorticityWords) (mode axis : Fin 3) (phase : Fin 2) :
    HasDegree (curlPolynomial input mode axis phase) 9 2 := by
  fin_cases axis <;> exact (gradientPolynomial_degree input mode _ _ phase).sub
    (gradientPolynomial_degree input mode _ _ phase)

set_option maxHeartbeats 1000000 in
/-- One capture recovers the gradient at all real depth and local time values. -/
theorem gradientPolynomial_eval (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (depth : VorticityDepth) (time : CellLocalTime) (input : VorticityWords)
    (captured : capture_words receipt depth time = ok (.Ok input))
    (r theta : ℝ) (mode i j : Fin 3) (phase : Fin 2) :
    CellPolynomial.eval (gradientPolynomial input mode i j phase) r theta =
      depthGradient (originalParameters receipt admitted)
        (rowPolynomials .poloidal (capturedRows receipt) theta)
        (rowPolynomials .transverse (capturedRows receipt) theta) r mode i j phase := by
  rw [capture_words_eq] at captured
  cases captured
  simp only [gradientPolynomial, packet_rows, CellPolynomial.eval, scaledGradientEntry_map,
    Function.comp_def, eval_constant, Rat.cast_inv, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_intCast, rationalWord_cast]
  have square := captured_waveSquare receipt admitted mode 0
  dsimp only at square
  rw [(same_base_fields receipt mode 0).1] at square
  rw [← captured_depth receipt admitted 0 0, ← square, depthGradient, modalGradient_entry, gradientEntry]
  have physicalWave (axis : Fin 2) :
      wordValue (entry (capturedRows receipt 0 0).«parameters» (5 : Fin 6)).val *
        (rowWave (capturedRows receipt mode 0) axis : ℝ) =
      wave (originalParameters receipt admitted) (responseBand.frequency mode) axis := by
    simp only [rowWave, captured_frequency, wave]
    rfl
  simp only [physicalWave]
  congr 1 <;> funext ph
  · exact eval_rowJet .poloidal (capturedRows receipt mode ph) 0 r theta
  · exact eval_rowJet .poloidal (capturedRows receipt mode ph) 1 r theta
  · exact eval_rowJet .poloidal (capturedRows receipt mode ph) 2 r theta
  · exact eval_rowJet .transverse (capturedRows receipt mode ph) 0 r theta
  · exact eval_rowJet .transverse (capturedRows receipt mode ph) 1 r theta

theorem curlPolynomial_eval (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (depth : VorticityDepth) (time : CellLocalTime) (input : VorticityWords)
    (captured : capture_words receipt depth time = ok (.Ok input))
    (r theta : ℝ) (mode axis : Fin 3) (phase : Fin 2) :
    CellPolynomial.eval (curlPolynomial input mode axis phase) r theta =
      VolumeSource.receiptDepthCoefficient receipt admitted r theta mode axis phase := by
  rw [curlPolynomial, CellPolynomial.eval, curlEntry_map]
  change curlEntry (fun i j => CellPolynomial.eval (gradientPolynomial input mode i j phase) r theta) axis = _
  simp only [gradientPolynomial_eval receipt admitted depth time input captured,
    depthGradient, VolumeSource.receiptDepthCoefficient, depthCoefficient]
  exact modalGradient_curl_entry _ _ _ _ _ _ _ _ _

/-- At the acquisition coordinate, the cell curl polynomial agrees with the
actual signed modal return when the native evaluation succeeds. -/
theorem successful_curlPolynomial_contact (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (depth : VorticityDepth) (time : CellLocalTime) (input : VorticityWords)
    (output : Array VorticityMode 3#usize)
    (depthAdmitted : CatalogueObservation.TimeWord.Admitted depth.bits.val)
    (timeAdmitted : CatalogueObservation.TimeWord.Admitted time.bits.val)
    (captured : capture_words receipt depth time = ok (.Ok input))
    (evaluated : kernel.evaluate input = ok (.Ok output)) (mode axis : Fin 3) (phase : Fin 2) :
    CellPolynomial.eval (curlPolynomial input mode axis phase) (wordValue depth.bits.val)
      (wordValue time.bits.val) = (MatchedPoint.coefficientQ (coefficientAt (entry output mode) axis phase) : ℝ) := by
  have qualified := successful_source_vorticity receipt depth time input output admitted
    depthAdmitted timeAdmitted captured evaluated
  rw [curlPolynomial_eval receipt admitted depth time input captured, MatchedPoint.coefficientQ_cast]
  exact (congrArg (fun v : PhaseVector => v phase) ((qualified.modes mode).coefficient_eq axis)).symm

end
end Navier.FreeSurfaceResponseCurl.Stretching.CellSource
