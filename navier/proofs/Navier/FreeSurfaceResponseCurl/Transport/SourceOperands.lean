import Navier.FreeSurfaceResponseCurl.Stretching.CellSource
import Navier.FreeSurfaceResponseCurl.Transport.Flux

/-! Endpoint enstrophy-flux operands from the same successful source capture
and native Cartesian curl evaluation. The clock and depth coordinates are the
binary64 words for one. -/

open Aeneas Aeneas.Std Result NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Transport.Source

open Polynomial Navier.FreeSurfaceResponse Stretching
open Navier.FreeSurfaceResponse.ResidualWords (rationalWord rationalWord_cast)
open Navier.FreeSurfaceResponseDetail (Receipt RowWords Sector cell_endpoint decoded endpointWords shape spatial)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters amplitude capturedRows captured_depth originalParameters)
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceVertical
open free_surface.response.catalogue_observation (CellLocalTime)
open free_surface.response.vorticity
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def endpointDepth : VorticityDepth := VolumeSource.depthWord 9

def endpointTime : CellLocalTime := TimeQuadratic.nodeTime 2

theorem endpointDepth_value : wordValue endpointDepth.bits.val = 1 := by
  rw [endpointDepth, VolumeSource.depthWord_value]
  change (16 : ℝ) / 16 = 1
  norm_num

theorem endpointTime_value : wordValue endpointTime.bits.val = 1 :=
  TimeQuadratic.nodeTime_value 2

/-- Both source calls use the actual endpoint time and reference-surface depth. -/
structure Endpoint (receipt : Receipt) where
  input : VorticityWords
  output : Array VorticityMode 3#usize
  captured : capture_words receipt endpointDepth endpointTime = ok (.Ok input)
  evaluated : kernel.evaluate input = ok (.Ok output)

def Endpoint.sample {receipt : Receipt} (endpoint : Endpoint receipt) : CellSource.Sample receipt :=
  ⟨endpointDepth, endpointTime, endpoint.input, endpoint.captured⟩

/-- Only the leading poloidal shape has a nonzero top value. -/
def topVerticalCoefficient (input : VorticityWords) (mode : Fin 3) (phase : Fin 2) : ℚ :=
  let row := FreeSurfaceResponseCurl.Source.rows input mode phase
  if 0 < (entry row.order Sector.poloidal.index).val then
    rationalWord (entry (endpointWords row .poloidal) (0 : Fin 8)).val
  else 0

def curlCoefficient (output : Array VorticityMode 3#usize) (mode axis : Fin 3) (phase : Fin 2) : ℚ :=
  MatchedPoint.coefficientQ (FreeSurfaceResponseCurl.Source.coefficientAt (entry output mode) axis phase)

def physicalDepthQ (input : VorticityWords) : ℚ :=
  rationalWord (entry (FreeSurfaceResponseCurl.Source.rows input 0 0).«parameters» (0 : Fin 6)).val

/-- Rational coefficient of `1/√2` in the surface flux per unit horizontal area. -/
def topFluxCoefficient (input : VorticityWords) (output : Array VorticityMode 3#usize) : ℚ :=
  fluxFold (topVerticalCoefficient input) (curlCoefficient output) / 2

/-- Rational coefficient of `1/√2` in the outward flux divided by thickness. -/
def fluxCoefficient (input : VorticityWords) (output : Array VorticityMode 3#usize) : ℚ :=
  topFluxCoefficient input output / physicalDepthQ input

/-- Sum the seven endpoint time coefficients after taking all 28 depth moments. -/
def stretchingCoefficient (input : VorticityWords) : ℚ :=
  ∑ j : Fin 7, ∑ k : Fin 28,
    ((CellSource.stretchingPolynomial input).coeff k.val).coeff j.val / (k.val + 1 : ℚ)

def tendencyCoefficient (input : VorticityWords) (output : Array VorticityMode 3#usize) : ℚ :=
  stretchingCoefficient input - fluxCoefficient input output

theorem stretchingCoefficient_eq (input : VorticityWords) :
    stretchingCoefficient input = (CellSource.columnPolynomial input).eval 1 := by
  unfold stretchingCoefficient
  simp_rw [← CellPolynomial.depthMoment_coeff_eq _ (CellSource.stretchingPolynomial_degree input).1]
  change (∑ j : Fin 7, (CellSource.columnPolynomial input).coeff j.val) = _
  rw [Polynomial.eval_eq_sum, (CellSource.columnPolynomial input).sum_over_range' (fun _ => by simp)
    7 (Nat.lt_succ_of_le (CellSource.columnPolynomial_degree input)), ← Fin.sum_univ_eq_sum_range]
  simp

theorem stretchingCoefficient_value (input : VorticityWords) :
    (stretchingCoefficient input : ℝ) = CellPolynomial.timeValue (CellSource.columnPolynomial input) 1 := by
  rw [stretchingCoefficient_eq]
  simp [CellPolynomial.timeValue, CellPolynomial.timeValueRingHom]

theorem captured_rows_eq {receipt : Receipt} {depth : VorticityDepth} {time : CellLocalTime}
    {input : VorticityWords} (captured : capture_words receipt depth time = ok (.Ok input)) :
    FreeSurfaceResponseCurl.Source.rows input = capturedRows receipt := by
  rw [FreeSurfaceResponseCurl.Source.capture_words_eq] at captured
  cases captured
  exact FreeSurfaceResponseCurl.Source.packet_rows receipt depth time

/-- A reused mid-depth reading has the same column operand as the top reading
when both were captured from this receipt. -/
theorem stretchingCoefficient_same_receipt {receipt : Receipt} (endpoint : Endpoint receipt)
    (sample : CellSource.Sample receipt) :
    stretchingCoefficient endpoint.input = stretchingCoefficient sample.input := by
  simp only [stretchingCoefficient, CellSource.stretchingPolynomial, CellSource.curlPolynomial,
    CellSource.gradientPolynomial, captured_rows_eq endpoint.captured, captured_rows_eq sample.captured]

private theorem row_value_top (row : RowWords) :
    (rowPolynomial .poloidal row 1).eval 1 = amplitude row .poloidal 0 1 := by
  have trace (i : Fin 8) : (shape .poloidal i).eval 1 = if i = 0 then 1 else 0 :=
    (poloidal_traces i).1
  simp only [rowPolynomial, spatial, Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul, trace]
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · simp
  · intro i _ different
    simp [different]
  · simp

theorem poloidal_row_bed (row : RowWords) (theta : ℝ) :
    (rowPolynomial .poloidal row theta).eval 0 = 0 := by
  have trace (i : Fin 8) : (shape .poloidal i).eval 0 = 0 := (poloidal i).profile.bottom_value
  simp [rowPolynomial, spatial, Polynomial.eval_finsetSum, trace]

theorem topVerticalCoefficient_cast {receipt : Receipt} (endpoint : Endpoint receipt) (mode : Fin 3) (phase : Fin 2) :
    (topVerticalCoefficient endpoint.input mode phase : ℝ) =
      evaluateDepth (rowPolynomials .poloidal (capturedRows receipt) 1) mode 1 phase := by
  simp only [topVerticalCoefficient, captured_rows_eq endpoint.captured]
  change _ = (rowPolynomial .poloidal (capturedRows receipt mode phase) 1).eval 1
  rw [row_value_top, amplitude, cell_endpoint]
  simp only [show (0 : Fin 8).val = 0 from rfl]
  split_ifs <;> simp [rationalWord_cast, decoded]

theorem curlCoefficient_cast {receipt : Receipt} (admitted : AdmittedParameters receipt)
    (endpoint : Endpoint receipt) (mode axis : Fin 3) (phase : Fin 2) :
    (curlCoefficient endpoint.output mode axis phase : ℝ) =
      VolumeSource.receiptDepthCoefficient receipt admitted 1 1 mode axis phase := by
  have contact := CellSource.successful_curlPolynomial_contact receipt admitted endpointDepth endpointTime
    endpoint.input endpoint.output (VolumeSource.depthWord_admitted 9) (TimeQuadratic.nodeTime_admitted 2)
    endpoint.captured endpoint.evaluated mode axis phase
  rw [endpointDepth_value, endpointTime_value,
    CellSource.curlPolynomial_eval receipt admitted _ _ _ endpoint.captured] at contact
  exact contact.symm

theorem physicalDepthQ_cast {receipt : Receipt} (admitted : AdmittedParameters receipt)
    (endpoint : Endpoint receipt) : (physicalDepthQ endpoint.input : ℝ) =
      (originalParameters receipt admitted).physical.1.depth := by
  simp only [physicalDepthQ, captured_rows_eq endpoint.captured, rationalWord_cast]
  exact (captured_depth receipt admitted 0 0).symm

end
end Navier.FreeSurfaceResponseCurl.Transport.Source
