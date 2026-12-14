import Navier.FreeSurfaceResponseCurl.Stretching.Kinematics
import Navier.FreeSurfaceResponseCurl.Stretching.Triad
import Navier.FreeSurfaceResponseCurl.MatchedPoint
import Navier.FreeSurfaceResponse.ResidualWords

/-! Stretching operands from the original words and the successful modal curl readout. -/

open Aeneas Aeneas.Std Result NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Stretching

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponse.ResidualWords (rationalWord rationalWord_cast)
open Navier.FreeSurfaceResponseDetail (Receipt RowWords Sector decoded sectorSource sectorStage shape spatial)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters Rows amplitude capturedRows
  captured_depth captured_frequency captured_waveSquare cellValue_weights integerWaveSquare originalParameters
  same_base_fields)
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization FreeSurfaceModeFamily
open free_surface.response.catalogue_observation (CellLocalTime)
open free_surface.response.vorticity
open Source (capture_words_eq coefficientAt modeCoefficient packet_rows)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private theorem ratMap (q : ℚ) : (algebraMap ℚ ℝ) q = (q : ℝ) := map_ratCast _ q

def shapeQ (sector : Sector) (i : Fin 8) : Polynomial ℚ :=
  match sector with
  | .poloidal => (poloidal i).polynomial
  | .transverse => (transversePotential i).polynomial.derivative

theorem shapeQ_map (sector : Sector) (i : Fin 8) :
    realPolynomial (shapeQ sector i) = shape sector i := by
  cases sector <;> simp [shapeQ, shape, realPolynomial]

/-- Coefficients in powers of local cell time from the original stage words. -/
def amplitudePolynomialQ (row : RowWords) (sector : Sector) (i : Fin 8) : Polynomial ℚ :=
  if i.val < (entry row.order sector.index).val then
    let old := rationalWord (entry (sectorSource row sector) i).val
    let first := rationalWord (entry (sectorStage row 0 sector) i).val
    let last := rationalWord (entry (sectorStage row 1 sector) i).val
    if row.temporal.stages.val = 1 then Polynomial.C old + Polynomial.monomial 1 (first - old)
    else Polynomial.C old + Polynomial.monomial 1 ((-8 * old + 9 * first - last) / 2) +
      Polynomial.monomial 2 ((6 * old - 9 * first + 3 * last) / 2)
  else 0

theorem amplitudePolynomialQ_degree (row : RowWords) (sector : Sector) (i : Fin 8) :
    (amplitudePolynomialQ row sector i).natDegree ≤ 2 := by
  unfold amplitudePolynomialQ
  dsimp only
  split_ifs
  · exact Polynomial.natDegree_add_le_of_degree_le (by simp)
      ((Polynomial.natDegree_monomial_le _).trans (by decide))
  · exact Polynomial.natDegree_add_le_of_degree_le
      (Polynomial.natDegree_add_le_of_degree_le (by simp)
        ((Polynomial.natDegree_monomial_le _).trans (by decide)))
      (Polynomial.natDegree_monomial_le _)
  · simp

theorem amplitudePolynomialQ_eval (row : RowWords) (sector : Sector) (i : Fin 8) (theta : ℝ) :
    (amplitudePolynomialQ row sector i).eval₂ (algebraMap ℚ ℝ) theta = amplitude row sector i theta := by
  simp only [amplitudePolynomialQ, amplitude, cellValue_weights]
  split_ifs <;> simp [decoded, rationalWord_cast] <;> ring

private def amplitudeQ (row : RowWords) (sector : Sector) (i : Fin 8) (theta : ℚ) : ℚ :=
  (amplitudePolynomialQ row sector i).eval theta

private theorem amplitudeQ_cast (row : RowWords) (sector : Sector) (i : Fin 8) (theta : ℚ) :
    (amplitudeQ row sector i theta : ℝ) = amplitude row sector i (theta : ℝ) := by
  rw [← ratMap, amplitudeQ, ← Polynomial.eval_map_apply, Polynomial.eval_map]
  exact amplitudePolynomialQ_eval row sector i theta

private def rowPolynomialQ (sector : Sector) (row : RowWords) (theta : ℚ) : Polynomial ℚ :=
  ∑ i, amplitudeQ row sector i theta • shapeQ sector i

private theorem rowPolynomialQ_map (sector : Sector) (row : RowWords) (theta : ℚ) :
    realPolynomial (rowPolynomialQ sector row theta) = rowPolynomial sector row (theta : ℝ) := by
  simp only [rowPolynomialQ, rowPolynomial, realPolynomial, spatial, Polynomial.smul_eq_C_mul,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Polynomial.C (amplitudeQ row sector i theta : ℝ) * realPolynomial (shapeQ sector i) = _
  rw [amplitudeQ_cast, shapeQ_map]

private def profileJetQ (rows : Rows) (mode : Fin 3) (sector : Sector) (order : ℕ)
    (theta r : ℚ) (phase : Fin 2) : ℚ :=
  (Polynomial.derivative^[order] (rowPolynomialQ sector (rows mode phase) theta)).eval r

private theorem profileJetQ_cast (rows : Rows) (mode : Fin 3) (sector : Sector) (order : ℕ)
    (theta r : ℚ) (phase : Fin 2) :
    (profileJetQ rows mode sector order theta r phase : ℝ) =
      (Polynomial.derivative^[order] (rowPolynomial sector (rows mode phase) (theta : ℝ))).eval (r : ℝ) := by
  change (algebraMap ℚ ℝ) (profileJetQ rows mode sector order theta r phase) = _
  rw [profileJetQ, ← Polynomial.eval_map_apply, ← Polynomial.iterate_derivative_map]
  change (Polynomial.derivative^[order] (realPolynomial (rowPolynomialQ sector (rows mode phase) theta))).eval
    (r : ℝ) = _
  rw [rowPolynomialQ_map]

/-- The gradient reads the same original depth, time and six mode-phase rows
that supplied the curl evaluator. The physical factors are original dyadics. -/
def gradientCoefficientQ (input : VorticityWords) (mode i j : Fin 3) (phase : Fin 2) : ℚ :=
  let rows := Source.rows input
  let theta := rationalWord input.time.bits.val
  let r := rationalWord input.depth.bits.val
  let base := rows 0 0
  let h := rationalWord (entry base.«parameters» (0 : Fin 6)).val
  let k₀ := rationalWord (entry base.«parameters» (5 : Fin 6)).val
  let n := rowWave (rows mode 0)
  let q := k₀ ^ 2 * ((n 0 : ℚ) ^ 2 + (n 1 : ℚ) ^ 2)
  gradientEntry h q (fun axis => k₀ * (n axis : ℚ))
    (profileJetQ rows mode .poloidal 0 theta r) (profileJetQ rows mode .poloidal 1 theta r)
    (profileJetQ rows mode .poloidal 2 theta r) (profileJetQ rows mode .transverse 0 theta r)
    (profileJetQ rows mode .transverse 1 theta r) i j phase

theorem gradientCoefficientQ_cast (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (depth : VorticityDepth) (time : CellLocalTime) (input : VorticityWords)
    (captured : capture_words receipt depth time = ok (.Ok input)) (mode i j : Fin 3) (phase : Fin 2) :
    (gradientCoefficientQ input mode i j phase : ℝ) =
      depthGradient (originalParameters receipt admitted)
        (rowPolynomials .poloidal (capturedRows receipt) (wordValue time.bits.val))
        (rowPolynomials .transverse (capturedRows receipt) (wordValue time.bits.val))
        (wordValue depth.bits.val) mode i j phase := by
  rw [capture_words_eq] at captured
  cases captured
  unfold gradientCoefficientQ
  rw [packet_rows]
  change (algebraMap ℚ ℝ) (gradientEntry _ _ _ _ _ _ _ _ i j phase) = _
  rw [gradientEntry_map]
  simp only [ratMap, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_intCast,
    rationalWord_cast]
  have square := (captured_waveSquare receipt admitted mode 0).symm
  rw [(same_base_fields receipt mode 0).1] at square
  simp only [integerWaveSquare, Int.cast_add, Int.cast_pow] at square
  simp only [rowWave]
  rw [← captured_depth receipt admitted 0 0, square, depthGradient, modalGradient_entry]
  congr 1
  · funext axis
    simp only [Function.comp_apply, ratMap, Rat.cast_mul, Rat.cast_intCast,
      rationalWord_cast, captured_frequency, wave]
    rfl
  all_goals
    funext ph
    simp [Function.comp_apply, profileJetQ_cast, rationalWord_cast, evaluateDepth,
      differentiateDepth, rowPolynomials, Source.packet, Function.iterate_succ]

theorem captured_cartesianGradient_eq (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (depth : VorticityDepth) (time : CellLocalTime) (input : VorticityWords)
    (captured : capture_words receipt depth time = ok (.Ok input)) (x : Horizontal) (i j : Fin 3) :
    let p := originalParameters receipt admitted
    let z := p.physical.1.depth * wordValue depth.bits.val - p.physical.1.depth
    cartesianGradient (receiptVelocity receipt admitted time.bits) z x i j =
      physicalHeight p (fun mode => WithLp.toLp 2 (fun phase => (gradientCoefficientQ input mode i j phase : ℝ))) x := by
  intro p z
  unfold receiptVelocity
  rw [cartesianGradient_eq]
  change physicalHeight p (fun mode => depthGradient p _ _
    (depthCoordinate p (p.physical.1.depth * wordValue depth.bits.val - p.physical.1.depth)) mode i j) x = _
  rw [depthCoordinate_at]
  apply congrArg (fun coefficients => physicalHeight p coefficients x)
  funext mode
  apply PiLp.ext
  intro phase
  exact (gradientCoefficientQ_cast receipt admitted depth time input captured mode i j phase).symm

private theorem physicalCurl_eq {receipt : Receipt} {admitted : AdmittedParameters receipt}
    {depth : VorticityDepth} {time : CellLocalTime} {output : Array VorticityMode 3#usize}
    (meaning : ReceiptCurlMeaning receipt admitted depth time output) (x : Horizontal) (axis : Fin 3) :
    let p := originalParameters receipt admitted
    let z := p.physical.1.depth * wordValue depth.bits.val - p.physical.1.depth
    cartesianCurl (receiptVelocity receipt admitted time.bits) z x axis =
      physicalHeight p (fun mode => modeCoefficient (entry output mode) axis) x := by
  intro p z
  unfold receiptVelocity
  rw [cartesianCurl_eq]
  change physicalHeight p (fun mode => depthCoefficient p _ _
    (depthCoordinate p (p.physical.1.depth * wordValue depth.bits.val - p.physical.1.depth)) mode axis) x = _
  rw [depthCoordinate_at]
  apply congrArg (fun coefficients => physicalHeight p coefficients x)
  funext mode
  exact ((meaning.modes mode).coefficient_eq axis).symm

/-- The signed rational factor of the horizontal mean in the normalized real
phase convention. Multiplication by `sqrt 2 / 2` gives the physical mean. -/
def horizontalStretchingFactor (input : VorticityWords) (output : Array VorticityMode 3#usize) : ℚ :=
  let omega (mode axis : Fin 3) (phase : Fin 2) :=
    MatchedPoint.coefficientQ (coefficientAt (entry output mode) axis phase)
  ∑ i, ∑ j, triadFold (fun mode phase => omega mode i phase)
    (fun mode phase => gradientCoefficientQ input mode i j phase) (fun mode phase => omega mode j phase)

/-- The area mean of signed stretching at the receipt's original query depth
and instant uses the actual signed curl return and the original gradient rows. -/
theorem successful_source_horizontal_stretching (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (depth : VorticityDepth) (time : CellLocalTime) (input : VorticityWords)
    (output : Array VorticityMode 3#usize)
    (depthAdmitted : CatalogueObservation.TimeWord.Admitted depth.bits.val)
    (timeAdmitted : CatalogueObservation.TimeWord.Admitted time.bits.val)
    (captured : capture_words receipt depth time = ok (.Ok input))
    (evaluated : kernel.evaluate input = ok (.Ok output)) :
    let p := originalParameters receipt admitted
    let z := p.physical.1.depth * wordValue depth.bits.val - p.physical.1.depth
    normalizedMean p (stretchingDensity (receiptVelocity receipt admitted time.bits) z) =
      (Real.sqrt 2 / 2) * (horizontalStretchingFactor input output : ℝ) := by
  intro p z
  have meaning := successful_source_vorticity receipt depth time input output admitted
    depthAdmitted timeAdmitted captured evaluated
  let omega (mode axis : Fin 3) := modeCoefficient (entry output mode) axis
  let gradient (mode i j : Fin 3) := WithLp.toLp 2 (fun phase => (gradientCoefficientQ input mode i j phase : ℝ))
  have expansion : stretchingDensity (receiptVelocity receipt admitted time.bits) z =
      fun x => ∑ i, ∑ j, physicalHeight p (fun mode => omega mode i) x *
        physicalHeight p (fun mode => gradient mode i j) x * physicalHeight p (fun mode => omega mode j) x := by
    funext x
    have curl_eq (i : Fin 3) : cartesianCurl (receiptVelocity receipt admitted time.bits) z x i =
        physicalHeight p (fun mode => omega mode i) x := physicalCurl_eq meaning x i
    have gradient_eq (i j : Fin 3) : cartesianGradient (receiptVelocity receipt admitted time.bits) z x i j =
        physicalHeight p (fun mode => gradient mode i j) x :=
      captured_cartesianGradient_eq receipt admitted depth time input captured x i j
    simp only [stretchingDensity, curl_eq, gradient_eq]
  rw [expansion, normalizedMean_modal_stretching]
  congr 1
  simp only [horizontalStretchingFactor, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← ratMap, triadFold_map]
  simp only [ratMap, MatchedPoint.coefficientQ_cast, omega, gradient, modeCoefficient, PiLp.toLp_apply]

end
end Navier.FreeSurfaceResponseCurl.Stretching
