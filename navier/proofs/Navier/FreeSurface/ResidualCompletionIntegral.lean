import Navier.FreeSurface.ResidualCompletion
import Navier.FreeSurface.ResidualKinematicIntegral
import Navier.Semantics.FreeSurfaceWeightedCandidateComparison

/-! The returned finite ratios denote one physical cell. Momentum is the full
vertical dual norm; kinematic discrepancy has its own plain square integral. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic Navier.FreeSurface.ResidualPolynomial
open Navier.FreeSurface.ResidualMoment Navier.FreeSurface.ResidualMomentIntegral
open Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime
open Navier.Semantics.FreeSurfaceModeFamily Navier.Semantics.FreeSurfaceCellCertificate
  Navier.Semantics.FreeSurfaceResidualCompletion Navier.Semantics.FreeSurfaceSourceDual
  Navier.Semantics.FreeSurfaceSourcePolynomialResidual Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab

namespace Navier.FreeSurface.ResidualCompletionIntegral

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

def auxiliaryWords (auxiliary : ResidualCompletion.Auxiliary) (slope : Bool) (phase : Fin 2) :
    Array Std.I64 8#usize :=
  arrayEntry (arrayEntry auxiliary.coefficients (if slope then ⟨1, by decide⟩ else ⟨0, by decide⟩)) phase

def auxiliaryRat (auxiliary : ResidualCompletion.Auxiliary) (slope : Bool) (phase : Fin 2) : Polynomial ℚ :=
  wordsPolynomial (auxiliaryWords auxiliary slope phase)

def auxiliaryPolynomial (auxiliary : ResidualCompletion.Auxiliary) (slope : Bool) (phase : Fin 2) : Polynomial ℝ :=
  (auxiliaryRat auxiliary slope phase).map (algebraMap ℚ ℝ)

theorem phase_rational_sub (a b : Fin 2 → Polynomial ℚ) :
    Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.phaseRational (fun i => a i - b i) =
      Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.phaseRational a -
        Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.phaseRational b := by
  apply PiLp.ext
  intro i
  exact Navier.Semantics.FreeSurfacePolynomialDenotation.rational_sub (a i) (b i)

theorem phase_rational_density_endpoint (receipt : free_surface.CellReceipt)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted receipt.reconstruction.parameters)
    (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (later : Bool) (start : ℝ) :
    Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.phaseRational
      (Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.densityRat receipt.reconstruction k later) =
    Navier.Semantics.FreeSurfaceSourcePolynomialResidual.density receipt.reconstruction parameters k start
      (if later then start + Navier.Semantics.FreeSurfaceCellCertificate.step else start) := by
  apply PiLp.ext
  intro i
  change Navier.Semantics.FreeSurfacePolynomialDenotation.toL2
    ((Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.densityRat receipt.reconstruction k later i).map
      (algebraMap ℚ ℝ)) = _
  rw [Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.densityRat_map _ parameters k later start]
  rfl

theorem phase_curvature_denotes (receipt : free_surface.CellReceipt)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted receipt.reconstruction.parameters)
    (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (p : Fin 2 → Polynomial ℚ) :
    Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.phaseRational (fun i =>
      Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.alphaRat receipt.reconstruction k •
        Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.curvatureRat
          (Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.depthSquareRat receipt.reconstruction k) (p i)) =
      Navier.Semantics.FreeSurfaceResidualCompletion.physicalScale
        (Navier.Semantics.FreeSurfaceSourceDual.actualPositivePoint receipt.reconstruction parameters) k •
      Navier.Semantics.FreeSurfaceResidualCompletion.phaseOperator
        (Navier.Semantics.FreeSurfaceResidualCompletion.modeDepth
          (Navier.Semantics.FreeSurfaceSourceDual.actualPositivePoint receipt.reconstruction parameters) k)
        (Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.phaseRational p) := by
  apply PiLp.ext
  intro i
  change Navier.Semantics.FreeSurfacePolynomialDenotation.rational (_ • _) = _
  rw [Navier.Semantics.FreeSurfacePolynomialDenotation.rational_smul,
    Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.curvatureRat_denotes _ _
      (Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.depthSquareRat_cast _ parameters k),
    Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.alphaRat_cast _ parameters k]
  rfl

theorem pair_integral_smul_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℝ) (g0 g1 y0 y1 : E) :
    pairIntegral (a • g0) (a • g1) y0 y1 = a * pairIntegral g0 g1 y0 y1 := by
  simp only [pairIntegral, real_inner_smul_left]
  ring

theorem inverse_alpha_correction (an ad : ℝ) (an_nonzero : an ≠ 0) (ad_nonzero : ad ≠ 0) :
    ad * 125 / (an * 118) = 1 / ((an / ad) * (118 / 125)) := by
  field_simp

theorem pair_integral_normalized (a0 a1 b0 b1 : PhaseArray) (dA dB : Denominator) :
    pairIntegral (phaseL2 a0 dA) (phaseL2 a1 dA) (phaseL2 b0 dB) (phaseL2 b1 dB) =
      (((1 / 32 : ℚ) * normalizedTime a0 a1 b0 b1 dA dB : ℚ) : ℝ) := by
  simp only [pairIntegral, phase_inner, normalizedTime, Rat.cast_mul, Rat.cast_add,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Navier.Semantics.FreeSurfaceCellCertificate.step]

theorem square_integral_normalized (a0 a1 : PhaseArray) (d : Denominator) :
    squareIntegral (phaseL2 a0 d) (phaseL2 a1 d) =
      (((1 / 32 : ℚ) * normalizedTime a0 a1 a0 a1 d d : ℚ) : ℝ) := by
  have same : squareIntegral (phaseL2 a0 d) (phaseL2 a1 d) =
      pairIntegral (phaseL2 a0 d) (phaseL2 a1 d) (phaseL2 a0 d) (phaseL2 a1 d) := by
    simp only [squareIntegral, pairIntegral, real_inner_comm (phaseL2 a1 d) (phaseL2 a0 d),
      real_inner_self_eq_norm_sq]
    ring
  exact same.trans (pair_integral_normalized a0 a1 a0 a1 d d)

def densityDenominator (context : ResidualCompletion.Context)
    (positive : 0 < natValue context.density_denominator) : Denominator :=
  ⟨natValue context.density_denominator, positive⟩

def auxiliaryDenominator : Denominator := ⟨ResidualFinish.scale, by unfold ResidualFinish.scale; positivity⟩

theorem integrated_center_denotes (context : ResidualCompletion.Context) (slab : ResidualCompletion.Slab)
    (positive : 0 < natValue context.density_denominator) :
    (ResidualFinish.integratedCenter context slab : ℝ) =
      2 * pairIntegral
        (phaseL2 slab.g0 (densityDenominator context positive))
        (phaseL2 slab.g1 (densityDenominator context positive))
        (phaseL2 slab.y0 auxiliaryDenominator) (phaseL2 slab.y1 auxiliaryDenominator) -
      pairIntegral
        (phaseL2 slab.ay0 (densityDenominator context positive))
        (phaseL2 slab.ay1 (densityDenominator context positive))
        (phaseL2 slab.y0 auxiliaryDenominator) (phaseL2 slab.y1 auxiliaryDenominator) := by
  rw [ResidualFinish.integrated_center_normalized context slab positive,
    pair_integral_normalized, pair_integral_normalized]
  simp only [densityDenominator, auxiliaryDenominator, Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat]
  ring

theorem correction_denotes (context : ResidualCompletion.Context) (slab : ResidualCompletion.Slab)
    (positive : 0 < natValue context.density_denominator) :
    (ResidualFinish.correction context slab : ℝ) =
      squareIntegral (phaseL2 slab.d0 (densityDenominator context positive))
        (phaseL2 slab.d1 (densityDenominator context positive)) *
      ((natValue context.alpha_denominator : ℝ) * 125 / ((natValue context.alpha_numerator : ℝ) * 118)) := by
  rw [ResidualFinish.correction_normalized context slab positive, square_integral_normalized]
  simp only [densityDenominator, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]

private theorem native_endpoint_calls (receipt : free_surface.CellReceipt) (mode : ResidualCompletion.Mode)
    (auxiliary : ResidualCompletion.Auxiliary) (out : ResidualCompletion.Completion)
    (calls : ResidualCompletion.SourceCalls receipt mode auxiliary out) :
    (∀ phase : Fin 2, free_surface.residual.Context.endpoint calls.context
      (Navier.FreeSurface.Evolution.phaseWord receipt.reconstruction.force_start phase)
      (Navier.FreeSurface.Evolution.phaseWord receipt.reconstruction.eta_start phase) false =
      ok (.Ok (arrayEntry (arrayEntry (ResidualCompletion.native calls.first calls.second) ⟨0, by decide⟩) phase))) ∧
    (∀ phase : Fin 2, free_surface.residual.Context.endpoint calls.context
      (Navier.FreeSurface.Evolution.phaseWord receipt.reconstruction.force_end phase)
      (Navier.FreeSurface.Evolution.phaseWord receipt.reconstruction.eta_end phase) false =
      ok (.Ok (arrayEntry (arrayEntry (ResidualCompletion.native calls.first calls.second) ⟨1, by decide⟩) phase))) := by
  have first := ResidualCompletion.phase_native_calls calls.context receipt.reconstruction auxiliary calls.curvature
    0#usize (by decide) calls.first calls.first_call
  have second := ResidualCompletion.phase_native_calls calls.context receipt.reconstruction auxiliary calls.curvature
    1#usize (by decide) calls.second calls.second_call
  constructor
  · intro phase
    fin_cases phase
    · simpa [ResidualCompletion.native, arrayEntry, Array.make, ResidualPhase.forceWord, ResidualPhase.etaWord] using first.1
    · simpa [ResidualCompletion.native, arrayEntry, Array.make, ResidualPhase.forceWord, ResidualPhase.etaWord] using second.1
  · intro phase
    fin_cases phase
    · simpa [ResidualCompletion.native, arrayEntry, Array.make, ResidualPhase.forceWord, ResidualPhase.etaWord] using first.2
    · simpa [ResidualCompletion.native, arrayEntry, Array.make, ResidualPhase.forceWord, ResidualPhase.etaWord] using second.2

/-- The public return denotes the separate, unscaled kinematic square on the actual 1/32 cell. -/
theorem source_kinematic_integral_success (receipt : free_surface.CellReceipt) (mode : ResidualCompletion.Mode)
    (auxiliary : ResidualCompletion.Auxiliary) (out : ResidualCompletion.Completion) (start : ℝ)
    (actual : free_surface.residual.check_completion receipt mode auxiliary = ok (.Ok out)) :
    (∫ t in start..start + Navier.Semantics.FreeSurfaceCellCertificate.step,
      ‖Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start t‖ ^ 2) =
        (ResidualRational.value out.kinematic_square : ℝ) := by
  obtain ⟨calls⟩ := ResidualCompletion.successful_source_calls receipt mode auxiliary out actual
  have endpoints := native_endpoint_calls receipt mode auxiliary out calls
  exact ResidualKinematicIntegral.source_kinematic_integral_success receipt calls.squared calls.context
    (arrayEntry (ResidualCompletion.native calls.first calls.second) ⟨0, by decide⟩)
    (arrayEntry (ResidualCompletion.native calls.first calls.second) ⟨1, by decide⟩)
    out.kinematic_square start calls.context_call endpoints.1 endpoints.2
      (ResidualCompletion.finish_kinematic_call receipt mode auxiliary calls.context
        (ResidualCompletion.native calls.first calls.second) (ResidualCompletion.slab calls.first calls.second) out calls.finish_call)

theorem source_kinematic_square_success (receipt : free_surface.CellReceipt) (mode : ResidualCompletion.Mode)
    (auxiliary : ResidualCompletion.Auxiliary) (out : ResidualCompletion.Completion) (start : ℝ)
    (actual : free_surface.residual.check_completion receipt mode auxiliary = ok (.Ok out)) :
    (ResidualRational.value out.kinematic_square : ℝ) =
      squareIntegral (Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start start)
        (Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start
          (start + Navier.Semantics.FreeSurfaceCellCertificate.step) -
          Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start start) := by
  rw [← source_kinematic_integral_success receipt mode auxiliary out start actual]
  exact source_kinematic_square_integral receipt start

private theorem assembled_phase_polynomials (first second : Stored) (d : Denominator)
    (p : Fin 2 → Polynomial ℚ)
    (first_value : rational first d = p ⟨0, by decide⟩)
    (second_value : rational second d = p ⟨1, by decide⟩) :
    phasePolynomials (Array.make 2#usize [first, second]) d = p := by
  funext i
  fin_cases i
  · simpa [phasePolynomials, arrayEntry, Array.make] using first_value
  · simpa [phasePolynomials, arrayEntry, Array.make] using second_value

def auxiliaryPhase (auxiliary : ResidualCompletion.Auxiliary) (slope : Bool) : PhaseCurvature :=
  phaseRational (auxiliaryRat auxiliary slope)

private structure SlabDenotation (receipt : free_surface.CellReceipt)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted receipt.reconstruction.parameters)
    (k : Frequency) (auxiliary : ResidualCompletion.Auxiliary) (context : ResidualCompletion.Context)
    (first second : ResidualCompletion.Phase) (positive : 0 < natValue context.density_denominator)
    (start : ℝ) : Prop where
  g0 : phaseL2 (ResidualCompletion.slab first second).g0 (densityDenominator context positive) =
    density receipt.reconstruction parameters k start start
  g1 : phaseL2 (ResidualCompletion.slab first second).g1 (densityDenominator context positive) =
    density receipt.reconstruction parameters k start (start + step) - density receipt.reconstruction parameters k start start
  y0 : phaseL2 (ResidualCompletion.slab first second).y0 auxiliaryDenominator = auxiliaryPhase auxiliary false
  y1 : phaseL2 (ResidualCompletion.slab first second).y1 auxiliaryDenominator = auxiliaryPhase auxiliary true
  ay0 : phaseL2 (ResidualCompletion.slab first second).ay0 (densityDenominator context positive) =
    physicalScale (actualPositivePoint receipt.reconstruction parameters) k •
      phaseOperator (modeDepth (actualPositivePoint receipt.reconstruction parameters) k) (auxiliaryPhase auxiliary false)
  ay1 : phaseL2 (ResidualCompletion.slab first second).ay1 (densityDenominator context positive) =
    physicalScale (actualPositivePoint receipt.reconstruction parameters) k •
      phaseOperator (modeDepth (actualPositivePoint receipt.reconstruction parameters) k) (auxiliaryPhase auxiliary true)
  d0 : phaseL2 (ResidualCompletion.slab first second).d0 (densityDenominator context positive) =
    phaseL2 (ResidualCompletion.slab first second).g0 (densityDenominator context positive) -
      phaseL2 (ResidualCompletion.slab first second).ay0 (densityDenominator context positive)
  d1 : phaseL2 (ResidualCompletion.slab first second).d1 (densityDenominator context positive) =
    phaseL2 (ResidualCompletion.slab first second).g1 (densityDenominator context positive) -
      phaseL2 (ResidualCompletion.slab first second).ay1 (densityDenominator context positive)

private theorem source_slab_denotation (receipt : free_surface.CellReceipt) (mode : ResidualCompletion.Mode)
    (auxiliary : ResidualCompletion.Auxiliary) (out : ResidualCompletion.Completion)
    (facts : ResidualCompletion.SuccessFacts receipt mode auxiliary out)
    (k : Frequency) (same_mode : waveSquareRat k = (facts.squared.val : ℚ)) (start : ℝ) :
    SlabDenotation receipt facts.context_meaning.parameters k auxiliary facts.context facts.first facts.second
      facts.finish.density_denominator_positive start := by
  obtain ⟨calls0, p0⟩ := ResidualPhase.phase_source_success receipt facts.squared facts.context k same_mode
    facts.mode_positive auxiliary facts.curvature 0#usize (by decide) facts.first
    facts.context_call facts.curvature_call facts.first_call
  obtain ⟨calls1, p1⟩ := ResidualPhase.phase_source_success receipt facts.squared facts.context k same_mode
    facts.mode_positive auxiliary facts.curvature 1#usize (by decide) facts.second
    facts.context_call facts.curvature_call facts.second_call
  let d := densityDenominator facts.context facts.finish.density_denominator_positive
  have g0poly : phasePolynomials (ResidualCompletion.slab facts.first facts.second).g0 d =
      densityRat receipt.reconstruction k false :=
    assembled_phase_polynomials facts.first.g0 facts.second.g0 d _ p0.density0_value p1.density0_value
  have g1poly : phasePolynomials (ResidualCompletion.slab facts.first facts.second).g1 d =
      fun i => densityRat receipt.reconstruction k true i - densityRat receipt.reconstruction k false i :=
    assembled_phase_polynomials facts.first.g1 facts.second.g1 d _ p0.density1_value p1.density1_value
  have first_y0 := p0.y0_value
  have second_y0 := p1.y0_value
  have first_y1 := p0.y1_value
  have second_y1 := p1.y1_value
  change rational facts.first.y0 auxiliaryDenominator = auxiliaryRat auxiliary false ⟨0, by decide⟩ at first_y0
  change rational facts.second.y0 auxiliaryDenominator = auxiliaryRat auxiliary false ⟨1, by decide⟩ at second_y0
  change rational facts.first.y1 auxiliaryDenominator = auxiliaryRat auxiliary true ⟨0, by decide⟩ at first_y1
  change rational facts.second.y1 auxiliaryDenominator = auxiliaryRat auxiliary true ⟨1, by decide⟩ at second_y1
  have y0poly : phasePolynomials (ResidualCompletion.slab facts.first facts.second).y0 auxiliaryDenominator =
      auxiliaryRat auxiliary false := assembled_phase_polynomials _ _ _ _ first_y0 second_y0
  have y1poly : phasePolynomials (ResidualCompletion.slab facts.first facts.second).y1 auxiliaryDenominator =
      auxiliaryRat auxiliary true := assembled_phase_polynomials _ _ _ _ first_y1 second_y1
  have first_ay0 := p0.ay0_value
  have second_ay0 := p1.ay0_value
  have first_ay1 := p0.ay1_value
  have second_ay1 := p1.ay1_value
  change rational facts.first.ay0 d = alphaRat receipt.reconstruction k •
    curvatureRat (depthSquareRat receipt.reconstruction k) (rational facts.first.y0 auxiliaryDenominator) at first_ay0
  change rational facts.second.ay0 d = alphaRat receipt.reconstruction k •
    curvatureRat (depthSquareRat receipt.reconstruction k) (rational facts.second.y0 auxiliaryDenominator) at second_ay0
  change rational facts.first.ay1 d = alphaRat receipt.reconstruction k •
    curvatureRat (depthSquareRat receipt.reconstruction k) (rational facts.first.y1 auxiliaryDenominator) at first_ay1
  change rational facts.second.ay1 d = alphaRat receipt.reconstruction k •
    curvatureRat (depthSquareRat receipt.reconstruction k) (rational facts.second.y1 auxiliaryDenominator) at second_ay1
  rw [first_y0] at first_ay0
  rw [second_y0] at second_ay0
  rw [first_y1] at first_ay1
  rw [second_y1] at second_ay1
  have ay0poly : phasePolynomials (ResidualCompletion.slab facts.first facts.second).ay0 d =
      fun i => alphaRat receipt.reconstruction k • curvatureRat (depthSquareRat receipt.reconstruction k)
        (auxiliaryRat auxiliary false i) := assembled_phase_polynomials _ _ _ _ first_ay0 second_ay0
  have ay1poly : phasePolynomials (ResidualCompletion.slab facts.first facts.second).ay1 d =
      fun i => alphaRat receipt.reconstruction k • curvatureRat (depthSquareRat receipt.reconstruction k)
        (auxiliaryRat auxiliary true i) := assembled_phase_polynomials _ _ _ _ first_ay1 second_ay1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change phaseRational (phasePolynomials _ d) = _
    rw [g0poly]
    exact phase_rational_density_endpoint receipt facts.context_meaning.parameters k false start
  · change phaseRational (phasePolynomials _ d) = _
    rw [g1poly, phase_rational_sub, phase_rational_density_endpoint receipt facts.context_meaning.parameters k true start,
      phase_rational_density_endpoint receipt facts.context_meaning.parameters k false start]
    rfl
  · change phaseRational (phasePolynomials _ auxiliaryDenominator) = phaseRational _
    rw [y0poly]
  · change phaseRational (phasePolynomials _ auxiliaryDenominator) = phaseRational _
    rw [y1poly]
  · change phaseRational (phasePolynomials _ d) = _
    rw [ay0poly]
    exact phase_curvature_denotes receipt facts.context_meaning.parameters k (auxiliaryRat auxiliary false)
  · change phaseRational (phasePolynomials _ d) = _
    rw [ay1poly]
    exact phase_curvature_denotes receipt facts.context_meaning.parameters k (auxiliaryRat auxiliary true)
  · apply PiLp.ext
    intro i
    fin_cases i
    · change Navier.Semantics.FreeSurfacePolynomialDenotation.rational (rational facts.first.d0 d) =
        Navier.Semantics.FreeSurfacePolynomialDenotation.rational (rational facts.first.g0 d) -
          Navier.Semantics.FreeSurfacePolynomialDenotation.rational (rational facts.first.ay0 d)
      have value : rational facts.first.d0 d = rational facts.first.g0 d - rational facts.first.ay0 d := p0.d0_value
      rw [value, Navier.Semantics.FreeSurfacePolynomialDenotation.rational_sub]
    · change Navier.Semantics.FreeSurfacePolynomialDenotation.rational (rational facts.second.d0 d) =
        Navier.Semantics.FreeSurfacePolynomialDenotation.rational (rational facts.second.g0 d) -
          Navier.Semantics.FreeSurfacePolynomialDenotation.rational (rational facts.second.ay0 d)
      have value : rational facts.second.d0 d = rational facts.second.g0 d - rational facts.second.ay0 d := p1.d0_value
      rw [value, Navier.Semantics.FreeSurfacePolynomialDenotation.rational_sub]
  · apply PiLp.ext
    intro i
    fin_cases i
    · change Navier.Semantics.FreeSurfacePolynomialDenotation.rational (rational facts.first.d1 d) =
        Navier.Semantics.FreeSurfacePolynomialDenotation.rational (rational facts.first.g1 d) -
          Navier.Semantics.FreeSurfacePolynomialDenotation.rational (rational facts.first.ay1 d)
      have value : rational facts.first.d1 d = rational facts.first.g1 d - rational facts.first.ay1 d := p0.d1_value
      rw [value, Navier.Semantics.FreeSurfacePolynomialDenotation.rational_sub]
    · change Navier.Semantics.FreeSurfacePolynomialDenotation.rational (rational facts.second.d1 d) =
        Navier.Semantics.FreeSurfacePolynomialDenotation.rational (rational facts.second.g1 d) -
          Navier.Semantics.FreeSurfacePolynomialDenotation.rational (rational facts.second.ay1 d)
      have value : rational facts.second.d1 d = rational facts.second.g1 d - rational facts.second.ay1 d := p1.d1_value
      rw [value, Navier.Semantics.FreeSurfacePolynomialDenotation.rational_sub]

def completionCenter (receipt : free_surface.CellReceipt)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted receipt.reconstruction.parameters)
    (k : Frequency) (start : ℝ) (auxiliary : ResidualCompletion.Auxiliary) : ℝ :=
  let g0 := density receipt.reconstruction parameters k start start
  let g1 := density receipt.reconstruction parameters k start (start + step) - g0
  let y0 := auxiliaryPhase auxiliary false
  let y1 := auxiliaryPhase auxiliary true
  let p := actualPositivePoint receipt.reconstruction parameters
  2 * pairIntegral g0 g1 y0 y1 - physicalScale p k *
    pairIntegral (phaseOperator (modeDepth p k) y0) (phaseOperator (modeDepth p k) y1) y0 y1

private def completionDefectSquare (receipt : free_surface.CellReceipt)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted receipt.reconstruction.parameters)
    (k : Frequency) (start : ℝ) (auxiliary : ResidualCompletion.Auxiliary) : ℝ :=
  let g0 := density receipt.reconstruction parameters k start start
  let g1 := density receipt.reconstruction parameters k start (start + step) - g0
  let p := actualPositivePoint receipt.reconstruction parameters
  squareIntegral
    (g0 - physicalScale p k • phaseOperator (modeDepth p k) (auxiliaryPhase auxiliary false))
    (g1 - physicalScale p k • phaseOperator (modeDepth p k) (auxiliaryPhase auxiliary true))

theorem existing_completion_upper_expression (receipt : free_surface.CellReceipt)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted receipt.reconstruction.parameters)
    (k : Frequency) (start : ℝ) (auxiliary : ResidualCompletion.Auxiliary) :
    Navier.Semantics.FreeSurfaceWeightedCandidateComparison.completionUpper receipt parameters k start
      (auxiliaryPolynomial auxiliary false) (auxiliaryPolynomial auxiliary true) =
      completionCenter receipt parameters k start auxiliary + completionDefectSquare receipt parameters k start auxiliary /
        (physicalScale (actualPositivePoint receipt.reconstruction parameters) k *
          Navier.Semantics.FreeSurfaceResidualCoercivity.lower) := rfl

private theorem source_center_equality (receipt : free_surface.CellReceipt) (mode : ResidualCompletion.Mode)
    (auxiliary : ResidualCompletion.Auxiliary) (out : ResidualCompletion.Completion)
    (facts : ResidualCompletion.SuccessFacts receipt mode auxiliary out)
    (k : Frequency) (same_mode : waveSquareRat k = (facts.squared.val : ℚ)) (start : ℝ) :
    (ResidualFinish.integratedCenter facts.context (ResidualCompletion.slab facts.first facts.second) : ℝ) =
      completionCenter receipt facts.context_meaning.parameters k start auxiliary := by
  have denotation := source_slab_denotation receipt mode auxiliary out facts k same_mode start
  rw [integrated_center_denotes _ _ facts.finish.density_denominator_positive,
    denotation.g0, denotation.g1, denotation.y0, denotation.y1, denotation.ay0, denotation.ay1,
    pair_integral_smul_left]
  rfl

private theorem source_correction_equality (receipt : free_surface.CellReceipt) (mode : ResidualCompletion.Mode)
    (auxiliary : ResidualCompletion.Auxiliary) (out : ResidualCompletion.Completion)
    (facts : ResidualCompletion.SuccessFacts receipt mode auxiliary out)
    (k : Frequency) (same_mode : waveSquareRat k = (facts.squared.val : ℚ)) (start : ℝ) :
    (ResidualFinish.correction facts.context (ResidualCompletion.slab facts.first facts.second) : ℝ) =
      completionDefectSquare receipt facts.context_meaning.parameters k start auxiliary /
        (physicalScale (actualPositivePoint receipt.reconstruction facts.context_meaning.parameters) k *
          Navier.Semantics.FreeSurfaceResidualCoercivity.lower) := by
  have denotation := source_slab_denotation receipt mode auxiliary out facts k same_mode start
  have an_nonzero : (natValue facts.context.alpha_numerator : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt facts.finish.alpha_numerator_positive
  have ad_nonzero : (natValue facts.context.alpha_denominator : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (ResidualDensity.alpha_denominator_positive facts.context_meaning facts.mode_positive)
  have physical_alpha : (natValue facts.context.alpha_numerator : ℝ) / natValue facts.context.alpha_denominator =
      physicalScale (actualPositivePoint receipt.reconstruction facts.context_meaning.parameters) k := by
    have casted := congrArg (fun x : ℚ => (x : ℝ))
      (ResidualDensity.alpha_rational facts.context_meaning facts.mode_positive k same_mode)
    simpa only [Rat.cast_div, Rat.cast_natCast, alphaRat_cast _ facts.context_meaning.parameters k] using casted
  have factor : (natValue facts.context.alpha_denominator : ℝ) * 125 /
      ((natValue facts.context.alpha_numerator : ℝ) * 118) =
      1 / (physicalScale (actualPositivePoint receipt.reconstruction facts.context_meaning.parameters) k *
        Navier.Semantics.FreeSurfaceResidualCoercivity.lower) := by
    rw [inverse_alpha_correction _ _ an_nonzero ad_nonzero, physical_alpha]
    rfl
  rw [correction_denotes _ _ facts.finish.density_denominator_positive,
    denotation.d0, denotation.d1, denotation.g0, denotation.g1, denotation.ay0, denotation.ay1, factor]
  simp only [completionDefectSquare, div_eq_mul_inv, one_mul]

private theorem source_ratio_equalities (receipt : free_surface.CellReceipt) (mode : ResidualCompletion.Mode)
    (auxiliary : ResidualCompletion.Auxiliary) (out : ResidualCompletion.Completion)
    (facts : ResidualCompletion.SuccessFacts receipt mode auxiliary out)
    (k : Frequency) (same_mode : waveSquareRat k = (facts.squared.val : ℚ)) (start : ℝ) :
    (ResidualRational.value out.momentum_lower : ℝ) =
        max 0 (completionCenter receipt facts.context_meaning.parameters k start auxiliary) ∧
    (ResidualRational.value out.momentum_upper : ℝ) =
      Navier.Semantics.FreeSurfaceWeightedCandidateComparison.completionUpper receipt facts.context_meaning.parameters k start
        (auxiliaryPolynomial auxiliary false) (auxiliaryPolynomial auxiliary true) := by
  constructor
  · rw [facts.finish.lower_value, ResidualFinish.lowerValue]
    push_cast
    rw [source_center_equality receipt mode auxiliary out facts k same_mode start, max_comm]
  · rw [facts.finish.upper_value, ResidualFinish.upperValue, Rat.cast_add,
      source_center_equality receipt mode auxiliary out facts k same_mode start,
      source_correction_equality receipt mode auxiliary out facts k same_mode start]
    exact (existing_completion_upper_expression receipt facts.context_meaning.parameters k start auxiliary).symm

/-- A source-bound certificate for exactly one returned cell and its requested signed frequency. -/
structure Certificate (receipt : free_surface.CellReceipt) (mode : ResidualCompletion.Mode)
    (auxiliary : ResidualCompletion.Auxiliary) (out : ResidualCompletion.Completion) (start : ℝ) : Prop where
  source_calls : Nonempty (ResidualCompletion.SourceCalls receipt mode auxiliary out)
  receipt_exact : out.receipt = receipt
  mode_exact : out.mode = mode
  auxiliary_exact : out.auxiliary = auxiliary
  parameters : Navier.FreeSurface.Success.ParametersAdmitted receipt.reconstruction.parameters
  nonzero : 0 < ResidualContext.modeSquare mode
  mode_bound : ResidualContext.modeSquare mode ≤ 2 ^ 63
  lower_result : ResidualCompletion.RationalResult out.momentum_lower
  upper_result : ResidualCompletion.RationalResult out.momentum_upper
  kinematic_result : ResidualCompletion.RationalResult out.kinematic_square
  lower_le_upper : ResidualRational.value out.momentum_lower ≤ ResidualRational.value out.momentum_upper
  lower_eq : (ResidualRational.value out.momentum_lower : ℝ) =
    max 0 (completionCenter receipt parameters (ResidualContext.modeFrequency mode nonzero) start auxiliary)
  upper_eq : (ResidualRational.value out.momentum_upper : ℝ) =
    Navier.Semantics.FreeSurfaceWeightedCandidateComparison.completionUpper receipt parameters
      (ResidualContext.modeFrequency mode nonzero) start
      (auxiliaryPolynomial auxiliary false) (auxiliaryPolynomial auxiliary true)
  momentum_bounds : (ResidualRational.value out.momentum_lower : ℝ) ≤
      (∫ t in start..start + step,
        ‖Navier.Semantics.FreeSurfaceModalCandidateResidual.residual receipt.reconstruction parameters
          (ResidualContext.modeFrequency mode nonzero) start t‖ ^ 2) ∧
    (∫ t in start..start + step,
      ‖Navier.Semantics.FreeSurfaceModalCandidateResidual.residual receipt.reconstruction parameters
        (ResidualContext.modeFrequency mode nonzero) start t‖ ^ 2) ≤
        (ResidualRational.value out.momentum_upper : ℝ)
  momentum_energy_bound : Navier.Semantics.FreeSurfaceWeightedCandidateComparison.residualEnergy receipt.reconstruction
    parameters (ResidualContext.modeFrequency mode nonzero) start ≤ (ResidualRational.value out.momentum_upper : ℝ)
  kinematic_square_eq : (ResidualRational.value out.kinematic_square : ℝ) =
    squareIntegral (Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start start)
      (Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start (start + step) -
        Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start start)
  kinematic_integral_eq : (∫ t in start..start + step,
    ‖Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start t‖ ^ 2) =
      (ResidualRational.value out.kinematic_square : ℝ)

theorem check_source_certificate (receipt : free_surface.CellReceipt) (mode : ResidualCompletion.Mode)
    (auxiliary : ResidualCompletion.Auxiliary) (out : ResidualCompletion.Completion) (start : ℝ)
    (actual : free_surface.residual.check_completion receipt mode auxiliary = ok (.Ok out)) :
    Certificate receipt mode auxiliary out start := by
  obtain ⟨facts⟩ := ResidualCompletion.check_success receipt mode auxiliary out actual
  obtain ⟨nonzero, same_mode⟩ := ResidualContext.mode_frequency_success mode facts.squared facts.squared_call
  let k := ResidualContext.modeFrequency mode nonzero
  have ratios := source_ratio_equalities receipt mode auxiliary out facts k same_mode start
  have rational_results := ResidualCompletion.check_rational_results receipt mode auxiliary out actual
  have physical_bounds := source_affine_completion_integral receipt facts.context_meaning.parameters k start
    (auxiliaryPolynomial auxiliary false) (auxiliaryPolynomial auxiliary true)
  change max 0 (completionCenter receipt facts.context_meaning.parameters k start auxiliary) ≤
      (∫ t in start..start + step, ‖Navier.Semantics.FreeSurfaceModalCandidateResidual.residual
        receipt.reconstruction facts.context_meaning.parameters k start t‖ ^ 2) ∧
    (∫ t in start..start + step, ‖Navier.Semantics.FreeSurfaceModalCandidateResidual.residual
      receipt.reconstruction facts.context_meaning.parameters k start t‖ ^ 2) ≤
      Navier.Semantics.FreeSurfaceWeightedCandidateComparison.completionUpper receipt facts.context_meaning.parameters k start
        (auxiliaryPolynomial auxiliary false) (auxiliaryPolynomial auxiliary true) at physical_bounds
  refine {
    source_calls := ⟨facts.toSourceCalls⟩
    receipt_exact := facts.finish.receipt_exact
    mode_exact := facts.finish.mode_exact
    auxiliary_exact := facts.finish.auxiliary_exact
    parameters := facts.context_meaning.parameters
    nonzero := nonzero
    mode_bound := ResidualContext.mode_square_bound mode
    lower_result := rational_results.1
    upper_result := rational_results.2.1
    kinematic_result := rational_results.2.2.1
    lower_le_upper := rational_results.2.2.2
    lower_eq := ratios.1
    upper_eq := ratios.2
    momentum_bounds := ⟨?_, ?_⟩
    momentum_energy_bound := ?_
    kinematic_square_eq := source_kinematic_square_success receipt mode auxiliary out start actual
    kinematic_integral_eq := source_kinematic_integral_success receipt mode auxiliary out start actual }
  · rw [ratios.1]
    exact physical_bounds.1
  · rw [ratios.2]
    exact physical_bounds.2
  · rw [ratios.2]
    exact Navier.Semantics.FreeSurfaceWeightedCandidateComparison.residualEnergy_le_completion receipt
      facts.context_meaning.parameters k start (auxiliaryPolynomial auxiliary false) (auxiliaryPolynomial auxiliary true)

def CompletionReply (receipt : free_surface.CellReceipt) (mode : ResidualCompletion.Mode)
    (auxiliary : ResidualCompletion.Auxiliary) (start : ℝ)
    (reply : core.result.Result ResidualCompletion.Completion Refusal) : Prop :=
  match reply with
  | .Ok out => Certificate receipt mode auxiliary out start
  | .Err error => ResidualCompletion.FailurePath receipt mode auxiliary error

/-- No fit, endpoint-meaning, residual-representation or context-meaning premise is supplied. -/
theorem check_completion_source_spec (receipt : free_surface.CellReceipt) (mode : ResidualCompletion.Mode)
    (auxiliary : ResidualCompletion.Auxiliary) (start : ℝ) :
    free_surface.residual.check_completion receipt mode auxiliary ⦃ reply => CompletionReply receipt mode auxiliary start reply ⦄ := by
  obtain ⟨reply, called⟩ := ResidualCompletion.check_total receipt mode auxiliary
  rw [called]
  cases reply with
  | Ok out => exact check_source_certificate receipt mode auxiliary out start called
  | Err error => exact (ResidualCompletion.refusal_path_iff receipt mode auxiliary error).mp called

end
end Navier.FreeSurface.ResidualCompletionIntegral
