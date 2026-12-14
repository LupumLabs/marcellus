import Navier.Semantics.FreeSurfaceSourcePolynomialResidual

/-! Exact affine time reconstruction and rational source coefficient contacts.
No finite-register evaluator or native checking authority is asserted. -/

namespace Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab

open Polynomial MeasureTheory Set FreeSurfaceVertical FreeSurfacePrimitive
  FreeSurfaceModeFamily FreeSurfaceCellCertificate FreeSurfaceSourceCell FreeSurfaceSourceDual
  FreeSurfaceModalCandidateResidual FreeSurfaceSourcePolynomialResidual
  FreeSurfacePolynomialDenotation FreeSurfaceResidualCompletion FreeSurfaceResidualCoercivity
open Aeneas Aeneas.Std Result NavierFreeSurfaceSource Navier.FreeSurface
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

theorem ratMap (x : ℚ) : (algebraMap ℚ ℝ) x = (x : ℝ) := map_ratCast _ x

theorem densityPolynomial_affine (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (start t : ℝ) (i : Fin 2) :
    densityPolynomial r parameters k start t i =
      densityPolynomial r parameters k start start i + ((t - start) / step) •
        (densityPolynomial r parameters k start (start + step) i -
          densityPolynomial r parameters k start start i) := by
  simp only [densityPolynomial, targetQ, q, forcing, height, affine, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub_self, zero_div, zero_mul, add_zero,
    add_sub_cancel_left, div_self (show step ≠ 0 by norm_num [step]), one_mul]
  module

theorem density_affine (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (start t : ℝ) :
    density r parameters k start t = density r parameters k start start + ((t - start) / step) •
      (density r parameters k start (start + step) - density r parameters k start start) := by
  apply PiLp.ext
  intro i
  change toL2 (densityPolynomial r parameters k start t i) = _
  rw [densityPolynomial_affine, toL2_add, toL2_smul, toL2_sub]
  rfl

/-- The temporal coefficients are normalized to the entire actual 1/32 cell. -/
def auxiliary (y0 y1 : Fin 2 → Polynomial ℝ) (start t : ℝ) : PhaseCurvature :=
  WithLp.toLp 2 (fun i => toL2 (y0 i + ((t - start) / step) • y1 i))

theorem auxiliary_affine (y0 y1 : Fin 2 → Polynomial ℝ) (start t : ℝ) :
    auxiliary y0 y1 start t = auxiliary y0 y1 start start +
      ((t - start) / step) • WithLp.toLp 2 (fun i => toL2 (y1 i)) := by
  apply PiLp.ext
  intro i
  simp only [auxiliary, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, toL2_add, toL2_smul,
    sub_self, zero_div, zero_smul, add_zero]

theorem transverse_annihilation (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (start t : ℝ)
    (d : Fin 2 → L2) :
    residual r parameters k start t
      (WithLp.toLp 2 (fun i => strainCoordinates (actualPositivePoint r parameters) k
        (WithLp.toLp 2 ![0, d i]))) = 0 := by
  rw [represents_density r parameters k start t]
  have zeroCurvature : phaseCurvature (actualPositivePoint r parameters) k
      (WithLp.toLp 2 (fun i => strainCoordinates (actualPositivePoint r parameters) k
        (WithLp.toLp 2 ![0, d i]))) = 0 := by
    apply PiLp.ext
    intro i
    change scalarCurvature _ k (strainCoordinates _ k _) = 0
    rw [scalarCurvature_coordinates]
    rfl
  rw [zeroCurvature, inner_zero_right]

/-- Exact rational components come only from the emitted source words. -/
def ratio (r : free_surface.CellReconstruction) (index : ℕ) : ℚ :=
  Admission.ratioValue r.parameters.ratios index

def phaseWord (v : free_surface.Q44Phase) (i : Fin 2) : ℚ :=
  (Word.wordValue (Evolution.phaseWord v i) : ℚ) / 2 ^ 44

def waveSquareRat (k : Frequency) : ℚ := (k.wavevector 0 : ℚ) ^ 2 + (k.wavevector 1 : ℚ) ^ 2

def kappa1Rat (r : free_surface.CellReconstruction) : ℚ := ratio r 1 * ratio r 3 + ratio r 4
def kappaRat (r : free_surface.CellReconstruction) (k : Frequency) : ℚ :=
  ratio r 1 * ratio r 3 + ratio r 4 * waveSquareRat k
def alphaRat (r : free_surface.CellReconstruction) (k : Frequency) : ℚ :=
  ratio r 2 / (waveSquareRat k * ratio r 0 ^ 3)
def depthSquareRat (r : free_surface.CellReconstruction) (k : Frequency) : ℚ :=
  waveSquareRat k * ratio r 0 ^ 2

theorem phaseWord_cast (v : free_surface.Q44Phase) (i : Fin 2) :
    (phaseWord v i : ℝ) = decode v i := by
  simp only [phaseWord, decode_apply, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]

theorem ratio_cast (r : free_surface.CellReconstruction) (index : ℕ) :
    (ratio r index : ℝ) = (Admission.numerator r.parameters.ratios index : ℝ) /
      Admission.denominator r.parameters.ratios index := by
  simp only [ratio, Admission.ratioValue, Rat.cast_div, Rat.cast_natCast]

theorem waveSquareRat_cast (k : Frequency) : (waveSquareRat k : ℝ) = waveNumber k ^ 2 := by
  simp only [waveSquareRat, Rat.cast_add, Rat.cast_pow, Rat.cast_intCast, waveNumber_sq, waveSquare]

theorem kappa1Rat_cast (r : free_surface.CellReconstruction) :
    (kappa1Rat r : ℝ) = FreeSurfacePhysical.kappa (physicalParameters r.parameters) := by
  simp only [kappa1Rat, Rat.cast_add, Rat.cast_mul, ratio_cast]
  rfl

theorem kappaRat_cast (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) :
    (kappaRat r k : ℝ) = restoringWeight (actualPositivePoint r parameters) k := by
  simp only [kappaRat, Rat.cast_add, Rat.cast_mul, ratio_cast, waveSquareRat_cast]
  rfl

theorem alphaRat_cast (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) :
    (alphaRat r k : ℝ) = physicalScale (actualPositivePoint r parameters) k := by
  simp only [alphaRat, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, ratio_cast, waveSquareRat_cast]
  rfl

theorem depthSquareRat_cast (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) :
    (depthSquareRat r k : ℝ) = modeDepth (actualPositivePoint r parameters) k ^ 2 := by
  simp only [depthSquareRat, Rat.cast_mul, Rat.cast_pow, ratio_cast, waveSquareRat_cast,
    modeDepth, mul_pow]
  rfl

def chartRat (r : free_surface.CellReconstruction) : Polynomial ℚ :=
  (FreeSurfacePolynomial.storedPolynomial (Meaning.semanticWords r.chart)).derivative.derivative

theorem chartRat_from_source (r : free_surface.CellReconstruction) (coefficients : Meaning.Coefficients)
    (actual : free_surface.profile.Chart.coefficients_q48 r.chart = ok coefficients) :
    chartRat r = (FreeSurfacePolynomial.storedPolynomial (Meaning.coefficientWords coefficients)).derivative.derivative := by
  rw [Meaning.coefficient_words_of_success actual]
  rfl

theorem chartRat_source_success (r : free_surface.CellReconstruction) :
    ∃ coefficients, free_surface.profile.Chart.coefficients_q48 r.chart = ok coefficients ∧
      chartRat r = (FreeSurfacePolynomial.storedPolynomial (Meaning.coefficientWords coefficients)).derivative.derivative := by
  obtain ⟨coefficients, actual, _⟩ := Meaning.coefficients_success r.chart
  exact ⟨coefficients, actual, chartRat_from_source r coefficients actual⟩

theorem chartRat_map (r : free_surface.CellReconstruction) :
    (chartRat r).map (algebraMap ℚ ℝ) = chartCurvature r.chart := by
  simp only [chartRat, chartCurvature, FreeSurfacePolynomial.realPolynomial, Polynomial.derivative_map]

def curvatureRat (Q2 : ℚ) (c : Polynomial ℚ) : Polynomial ℚ :=
  let b := c + Q2 • forwardRat (forwardRat c)
  b + Q2 • backwardRat (backwardRat b) + (4 * Q2) • backwardRat (forwardRat c)

theorem curvatureRat_map (Q2 : ℚ) (c : Polynomial ℚ) :
    (curvatureRat Q2 c).map (algebraMap ℚ ℝ) =
      Poly.curvatureOperator (Q2 : ℝ) (c.map (algebraMap ℚ ℝ)) := by
  simp only [curvatureRat, Poly.curvatureOperator, Polynomial.map_add, Polynomial.map_smul,
    ← forward_map, ← backward_map, map_mul, map_ofNat, ratMap]

def massRat (r : free_surface.CellReconstruction) (k : Frequency) (c : Polynomial ℚ) : Polynomial ℚ :=
  (ratio r 1 * ratio r 0) • backwardRat (backwardRat (forwardRat (forwardRat c))) +
    (ratio r 1 / (waveSquareRat k * ratio r 0)) • backwardRat (forwardRat c)

theorem massRat_map (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (c : Polynomial ℚ) :
    (massRat r k c).map (algebraMap ℚ ℝ) =
      Poly.massOperator (actualPositivePoint r parameters) k (c.map (algebraMap ℚ ℝ)) := by
  simp only [massRat, Poly.massOperator, Polynomial.map_add, Polynomial.map_smul,
    ← forward_map, ← backward_map, map_mul, map_div₀, ratMap,
    ratio_cast, waveSquareRat_cast]
  rfl

def etaEndpoint (r : free_surface.CellReconstruction) (later : Bool) (i : Fin 2) : ℚ :=
  phaseWord (if later then r.eta_end else r.eta_start) i

def forceEndpoint (r : free_surface.CellReconstruction) (later : Bool) (i : Fin 2) : ℚ :=
  phaseWord (if later then r.force_end else r.force_start) i

def nativeEndpoint (r : free_surface.CellReconstruction) (later : Bool) (i : Fin 2) : ℚ :=
  forceEndpoint r later i - kappa1Rat r * etaEndpoint r later i

def targetEndpoint (r : free_surface.CellReconstruction) (k : Frequency) (later : Bool) (i : Fin 2) : ℚ :=
  forceEndpoint r later i - kappaRat r k * etaEndpoint r later i

def nativeRate (r : free_surface.CellReconstruction) (i : Fin 2) : ℚ :=
  32 * (nativeEndpoint r true i - nativeEndpoint r false i)

theorem nativeEndpoint_cast (r : free_surface.CellReconstruction) (later : Bool) (start : ℝ) (i : Fin 2) :
    (nativeEndpoint r later i : ℝ) = q r start (if later then start + step else start) i := by
  cases later <;> simp only [nativeEndpoint, forceEndpoint, etaEndpoint, Bool.false_eq_true,
    ↓reduceIte, Rat.cast_sub, Rat.cast_mul, phaseWord_cast, kappa1Rat_cast,
    q, forcing, height, affine_start, affine_end, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

theorem targetEndpoint_cast (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (later : Bool) (start : ℝ) (i : Fin 2) :
    (targetEndpoint r k later i : ℝ) = targetQ r parameters k start (if later then start + step else start) i := by
  cases later <;> simp only [targetEndpoint, forceEndpoint, etaEndpoint, Bool.false_eq_true,
    ↓reduceIte, Rat.cast_sub, Rat.cast_mul, phaseWord_cast, kappaRat_cast _ parameters,
    targetQ, forcing, height, affine_start, affine_end, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

theorem nativeRate_cast (r : free_surface.CellReconstruction) (i : Fin 2) :
    (nativeRate r i : ℝ) = qDot r i := by
  simp only [nativeRate, nativeEndpoint, forceEndpoint, etaEndpoint, ↓reduceIte,
    Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat, phaseWord_cast, kappa1Rat_cast,
    qDot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  norm_num [step]
  ring

/-- The endpoint density is built from exact emitted words, never a supplied density. -/
def densityRat (r : free_surface.CellReconstruction) (k : Frequency) (later : Bool) (i : Fin 2) : Polynomial ℚ :=
  targetEndpoint r k later i • backwardRat (C 1) -
    (alphaRat r k * nativeEndpoint r later i) • curvatureRat (depthSquareRat r k) (chartRat r) -
    nativeRate r i • massRat r k (chartRat r)

theorem densityRat_map (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (later : Bool) (start : ℝ) (i : Fin 2) :
    (densityRat r k later i).map (algebraMap ℚ ℝ) =
      densityPolynomial r parameters k start (if later then start + step else start) i := by
  simp only [densityRat, densityPolynomial, Polynomial.map_sub, Polynomial.map_smul,
    curvatureRat_map, massRat_map _ parameters, ← backward_map,
    ratMap, targetEndpoint_cast _ parameters _ _ start,
    Rat.cast_mul, alphaRat_cast _ parameters, nativeEndpoint_cast _ _ start,
    depthSquareRat_cast _ parameters, nativeRate_cast, chartRat_map, Poly.top]
  simp

theorem density_exact_affine_words (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (start t : ℝ) (i : Fin 2) :
    densityPolynomial r parameters k start t i =
      (densityRat r k false i).map (algebraMap ℚ ℝ) + ((t - start) / step) •
        ((densityRat r k true i - densityRat r k false i).map (algebraMap ℚ ℝ)) := by
  rw [Polynomial.map_sub, densityRat_map _ parameters _ false start,
    densityRat_map _ parameters _ true start]
  exact densityPolynomial_affine r parameters k start t i

def energyRat (Q2 : ℚ) (p : Polynomial ℚ) : ℚ :=
  FreeSurfacePolynomial.moment ((p + Q2 • forwardRat (forwardRat p)) ^ 2) +
    4 * Q2 * FreeSurfacePolynomial.moment ((forwardRat p) ^ 2)

theorem energyRat_denotes (Q2 : ℚ) (Q : ℝ) (same : (Q2 : ℝ) = Q ^ 2) (p : Polynomial ℚ) :
    curvatureEnergy Q (rational p) = (energyRat Q2 p : ℝ) := by
  rw [curvatureEnergy, ← same]
  simp only [K_rational]
  rw [← rational_smul, ← rational_add, rational_norm_sq, rational_norm_sq]
  simp only [energyRat, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]

theorem curvatureRat_denotes (Q2 : ℚ) (Q : ℝ) (same : (Q2 : ℝ) = Q ^ 2) (p : Polynomial ℚ) :
    rational (curvatureRat Q2 p) = curvatureOperator Q (rational p) := by
  rw [rational, curvatureRat_map, same, Poly.curvatureOperator_denotes]
  rfl

def phaseRational (p : Fin 2 → Polynomial ℚ) : PhaseCurvature :=
  WithLp.toLp 2 (fun i => rational (p i))

def pairRat (p q : Fin 2 → Polynomial ℚ) : ℚ :=
  ∑ i, FreeSurfacePolynomial.moment (p i * q i)

def squareRat (p : Fin 2 → Polynomial ℚ) : ℚ :=
  ∑ i, FreeSurfacePolynomial.moment (p i ^ 2)

def phaseEnergyRat (Q2 : ℚ) (p : Fin 2 → Polynomial ℚ) : ℚ := ∑ i, energyRat Q2 (p i)

theorem phaseRational_pair (p q : Fin 2 → Polynomial ℚ) :
    inner ℝ (phaseRational p) (phaseRational q) = (pairRat p q : ℝ) := by
  simp only [phaseRational, PiLp.inner_apply, rational_inner, pairRat, Rat.cast_sum]

theorem phaseRational_square (p : Fin 2 → Polynomial ℚ) :
    ‖phaseRational p‖ ^ 2 = (squareRat p : ℝ) := by
  simp only [phaseRational, PiLp.norm_sq_eq_of_L2, rational_norm_sq, squareRat, Rat.cast_sum]

theorem phaseRational_energy (Q2 : ℚ) (Q : ℝ) (same : (Q2 : ℝ) = Q ^ 2) (p : Fin 2 → Polynomial ℚ) :
    phaseEnergy Q (phaseRational p) = (phaseEnergyRat Q2 p : ℝ) := by
  simp only [phaseEnergy, phaseRational, PiLp.toLp_apply, energyRat_denotes Q2 Q same,
    phaseEnergyRat, Rat.cast_sum]

theorem phaseRational_defect (Q2 α : ℚ) (Q a : ℝ) (same : (Q2 : ℝ) = Q ^ 2) (scale : (α : ℝ) = a)
    (g y : Fin 2 → Polynomial ℚ) :
    phaseRational g - a • phaseOperator Q (phaseRational y) =
      phaseRational (fun i => g i - α • curvatureRat Q2 (y i)) := by
  apply PiLp.ext
  intro i
  change rational (g i) - a • curvatureOperator Q (rational (y i)) = _
  rw [phaseRational, PiLp.toLp_apply, rational_sub, rational_smul, curvatureRat_denotes Q2 Q same, scale]

/-- Exact rational scalar formulas for any represented full-space residual. -/
theorem rational_completion_bounds (p : Point) (k : Frequency) (R : StrongDual ℝ (V p k))
    (g y : Fin 2 → Polynomial ℚ) (Q2 α : ℚ)
    (depth : (Q2 : ℝ) = modeDepth p k ^ 2) (scale : (α : ℝ) = physicalScale p k)
    (represented : RepresentsPhaseResidual p k R (phaseRational g)) :
    max 0 ((2 * pairRat g y - α * phaseEnergyRat Q2 y : ℚ) : ℝ) ≤ ‖R‖ ^ 2 ∧
      ‖R‖ ^ 2 ≤ ((2 * pairRat g y - α * phaseEnergyRat Q2 y +
        squareRat (fun i => g i - α • curvatureRat Q2 (y i)) / (α * (118 / 125)) : ℚ) : ℝ) := by
  have bounds := phase_completion_of_action p k p.2.depth p.2.viscosity R (phaseRational g) (phaseRational y) represented
  rw [phaseRational_pair, phaseRational_energy Q2 _ depth,
    phaseRational_defect Q2 α _ _ depth scale, phaseRational_square, ← scale] at bounds
  simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, lower] using bounds

def densityAtRat (r : free_surface.CellReconstruction) (k : Frequency) (θ : ℚ) (i : Fin 2) : Polynomial ℚ :=
  densityRat r k false i + θ • (densityRat r k true i - densityRat r k false i)

theorem densityAtRat_map (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (θ : ℚ) (start : ℝ) (i : Fin 2) :
    (densityAtRat r k θ i).map (algebraMap ℚ ℝ) =
      densityPolynomial r parameters k start (start + step * (θ : ℝ)) i := by
  rw [density_exact_affine_words]
  have normalized : (start + step * (θ : ℝ) - start) / step = (θ : ℝ) := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (show step ≠ 0 by norm_num [step])]
  simp only [densityAtRat, Polynomial.map_add, Polynomial.map_smul, ratMap, normalized]

theorem densityAtRat_denotes (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (θ : ℚ) (start : ℝ) :
    phaseRational (densityAtRat r k θ) = density r parameters k start (start + step * (θ : ℝ)) := by
  apply PiLp.ext
  intro i
  change toL2 ((densityAtRat r k θ i).map (algebraMap ℚ ℝ)) = _
  rw [densityAtRat_map _ parameters _ _ start]
  rfl

theorem source_rational_completion_bounds (receipt : free_surface.CellReceipt)
    (parameters : Success.ParametersAdmitted receipt.reconstruction.parameters) (k : Frequency)
    (start : ℝ) (θ : ℚ) (y : Fin 2 → Polynomial ℚ) :
    let r := receipt.reconstruction
    let g := densityAtRat r k θ
    let α := alphaRat r k
    let Q2 := depthSquareRat r k
    let R := residual r parameters k start (start + step * (θ : ℝ))
    max 0 ((2 * pairRat g y - α * phaseEnergyRat Q2 y : ℚ) : ℝ) ≤ ‖R‖ ^ 2 ∧
      ‖R‖ ^ 2 ≤ ((2 * pairRat g y - α * phaseEnergyRat Q2 y +
        squareRat (fun i => g i - α • curvatureRat Q2 (y i)) / (α * (118 / 125)) : ℚ) : ℝ) := by
  apply rational_completion_bounds _ _ _ _ _ _ _ (depthSquareRat_cast _ parameters k)
    (alphaRat_cast _ parameters k)
  rw [densityAtRat_denotes _ parameters _ _ start]
  exact represents_density _ parameters k start _

end
end Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab
