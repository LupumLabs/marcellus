import Navier.FreeSurfaceResponseCurl.Transport.SourceOperands

/-! The endpoint-only arithmetic specializes the original stage before
forming the depth polynomial. Specialization commutes with the cubic fold. -/

open Aeneas Aeneas.Std NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Transport.Source

open Polynomial Stretching
open Navier.FreeSurfaceResponse.ResidualWords (rationalWord)
open Navier.FreeSurfaceResponseDetail (Receipt RowWords Sector endpointWords sectorStage)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.FreeSurfaceResponseVerticalEnstrophy (captured_temporal integerWaveSquare)
open free_surface.response.vorticity
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def endpointAmplitude (row : RowWords) (sector : Sector) (i : Fin 8) : ℚ :=
  if i.val < (entry row.order sector.index).val then
    rationalWord (entry (endpointWords row sector) i).val
  else 0

private theorem endpointAmplitude_eq (row : RowWords) (sector : Sector) (i : Fin 8) :
    (amplitudePolynomialQ row sector i).eval 1 = endpointAmplitude row sector i := by
  unfold amplitudePolynomialQ endpointAmplitude endpointWords
  dsimp only
  split_ifs <;> (simp; try ring)

def endpointProfile (sector : Sector) (row : RowWords) : Polynomial ℚ :=
  ∑ i : Fin 8, C (endpointAmplitude row sector i) * shapeQ sector i

private abbrev atEnd : Polynomial ℚ →+* ℚ := evalRingHom 1

private theorem endpointConstant (q : ℚ) : (C (C q)).map atEnd = C q := by simp

private theorem endpointProfile_eq (sector : Sector) (row : RowWords) :
    (∑ i : Fin 8, C (amplitudePolynomialQ row sector i) * (shapeQ sector i).map C).map atEnd =
      endpointProfile sector row := by
  simp only [endpointProfile, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_map, coe_evalRingHom, endpointAmplitude_eq]
  have constants : atEnd.comp (C : ℚ →+* Polynomial ℚ) = RingHom.id ℚ := by
    ext
    simp
  simp [constants]

private def endpointGradient (input : VorticityWords) (mode i j : Fin 3) (phase : Fin 2) : Polynomial ℚ :=
  let rows := FreeSurfaceResponseCurl.Source.rows input
  let base := (rows 0 0).«parameters»
  let h := physicalDepthQ input
  let k₀ := rationalWord (entry base (5 : Fin 6)).val
  let k (axis : Fin 2) := k₀ * (rowWave (rows mode 0) axis : ℚ)
  let q := k₀ ^ 2 * (integerWaveSquare (rows mode 0) : ℚ)
  let w := fun ph => endpointProfile .poloidal (rows mode ph)
  let b := fun ph => endpointProfile .transverse (rows mode ph)
  scaledGradientEntry (C h⁻¹) (fun axis => C (k axis)) (fun axis => C (k axis / (q * h))) w
    (fun ph => (w ph).derivative) (fun ph => (w ph).derivative.derivative) b (fun ph => (b ph).derivative) i j phase

private theorem endpointGradient_eq (input : VorticityWords) (mode i j : Fin 3) (phase : Fin 2) :
    (Polynomial.mapRingHom atEnd) (CellSource.gradientPolynomial input mode i j phase) =
      endpointGradient input mode i j phase := by
  unfold CellSource.gradientPolynomial endpointGradient physicalDepthQ
  dsimp only
  rw [scaledGradientEntry_map]
  simp only [Function.comp_def, coe_mapRingHom, ← Polynomial.derivative_map]
  congr 1
  case e_inverseDepth => exact endpointConstant _
  case e_k => funext axis; exact endpointConstant _
  case e_poloidalScale => funext axis; exact endpointConstant _
  case e_w => funext ph; exact endpointProfile_eq .poloidal _
  case e_wr => funext ph; exact congrArg Polynomial.derivative (endpointProfile_eq .poloidal _)
  case e_wrr => funext ph; exact congrArg (fun p => p.derivative.derivative) (endpointProfile_eq .poloidal _)
  case e_b => funext ph; exact endpointProfile_eq .transverse _
  case e_br => funext ph; exact congrArg Polynomial.derivative (endpointProfile_eq .transverse _)

private def endpointCurl (input : VorticityWords) (mode i : Fin 3) (phase : Fin 2) : Polynomial ℚ :=
  curlEntry (fun component direction => endpointGradient input mode component direction phase) i

private theorem endpointCurl_eq (input : VorticityWords) (mode i : Fin 3) (phase : Fin 2) :
    (Polynomial.mapRingHom atEnd) (CellSource.curlPolynomial input mode i phase) = endpointCurl input mode i phase := by
  simp only [CellSource.curlPolynomial, curlEntry_map, endpointGradient_eq, endpointCurl]

private def endpointStretchingPolynomial (input : VorticityWords) : Polynomial ℚ :=
  ∑ i : Fin 3, ∑ j : Fin 3, triadFold (fun mode ph => endpointCurl input mode i ph)
    (fun mode ph => endpointGradient input mode i j ph) (fun mode ph => endpointCurl input mode j ph)

private theorem endpointStretchingPolynomial_eq (input : VorticityWords) :
    (Polynomial.mapRingHom atEnd) (CellSource.stretchingPolynomial input) = endpointStretchingPolynomial input := by
  simp only [CellSource.stretchingPolynomial, map_sum, triadFold_map, endpointCurl_eq, endpointGradient_eq,
    endpointStretchingPolynomial]

/-- A depth-only moment computed from the original endpoint coefficients. -/
def endpointColumnCoefficient (input : VorticityWords) : ℚ :=
  ∑ k : Fin 28, (endpointStretchingPolynomial input).coeff k.val / (k.val + 1 : ℚ)

theorem endpointColumnCoefficient_eq (input : VorticityWords) :
    endpointColumnCoefficient input = stretchingCoefficient input := by
  rw [endpointColumnCoefficient, stretchingCoefficient, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← endpointStretchingPolynomial_eq, coe_mapRingHom, Polynomial.coeff_map]
  let p := (CellSource.stretchingPolynomial input).coeff k.val
  change p.eval 1 / _ = _
  rw [Polynomial.eval_eq_sum, p.sum_over_range' (fun _ => by simp) 7
    (Nat.lt_succ_of_le ((CellSource.stretchingPolynomial_degree input).2 k.val)),
    ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
  simp [p]

/-- Rust takes stage `method.stages() - 1`. These are the same stage indices
as the receipt evaluator's endpoint selection. -/
def lastStage (receipt : Receipt) : Fin 2 :=
  match receipt.method with
  | .BackwardEuler => 0
  | .RadauIIA => 1

theorem endpointWords_stored_stage {receipt : Receipt} (endpoint : Endpoint receipt)
    (mode : Fin 3) (phase : Fin 2) (sector : Sector) :
    let row := FreeSurfaceResponseCurl.Source.rows endpoint.input mode phase
    endpointWords row sector = sectorStage row (lastStage receipt) sector := by
  dsimp only
  rw [captured_rows_eq endpoint.captured, endpointWords, captured_temporal]
  cases method : receipt.method <;> simp [lastStage, method, Navier.FreeSurfaceResponseSource.Capture.stageCount]

/-- On an active leading poloidal shape, the exact top operand is the
unmodified word at the last stage, as read by the native example. -/
theorem topVerticalCoefficient_stored_stage {receipt : Receipt} (endpoint : Endpoint receipt)
    (mode : Fin 3) (phase : Fin 2)
    (active : 0 < (entry (FreeSurfaceResponseCurl.Source.rows endpoint.input mode phase).order
      Sector.poloidal.index).val) :
    (topVerticalCoefficient endpoint.input mode phase) =
      rationalWord (entry (entry (FreeSurfaceResponseCurl.Source.rows endpoint.input mode phase).stage_poloidal
        (lastStage receipt)) (0 : Fin 8)).val := by
  rw [topVerticalCoefficient, if_pos active, endpointWords_stored_stage endpoint]
  rfl

private def storedTopVerticalCoefficient {receipt : Receipt} (endpoint : Endpoint receipt)
    (mode : Fin 3) (phase : Fin 2) : ℚ :=
  let row := FreeSurfaceResponseCurl.Source.rows endpoint.input mode phase
  rationalWord (entry (entry row.stage_poloidal (lastStage receipt)) (0 : Fin 8)).val

/-- The standalone native calculation takes one depth moment with the
original endpoint amplitudes and reads the leading poloidal word directly. -/
def endpointOnlyTendencyCoefficient {receipt : Receipt} (endpoint : Endpoint receipt) : ℚ :=
  endpointColumnCoefficient endpoint.input -
    (fluxFold (storedTopVerticalCoefficient endpoint) (curlCoefficient endpoint.output) / 2) /
      physicalDepthQ endpoint.input

theorem endpointOnlyTendencyCoefficient_eq {receipt : Receipt} (endpoint : Endpoint receipt)
    (active : 0 < receipt.operator.order.poloidal.val) :
    endpointOnlyTendencyCoefficient endpoint = tendencyCoefficient endpoint.input endpoint.output := by
  have top : topVerticalCoefficient endpoint.input = storedTopVerticalCoefficient endpoint := by
    funext mode phase
    apply topVerticalCoefficient_stored_stage endpoint mode phase
    rw [captured_rows_eq endpoint.captured]
    exact active
  rw [endpointOnlyTendencyCoefficient, endpointColumnCoefficient_eq, tendencyCoefficient, fluxCoefficient,
    topFluxCoefficient, top]

end
end Navier.FreeSurfaceResponseCurl.Transport.Source
