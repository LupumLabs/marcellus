import Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime
import Navier.Semantics.FreeSurfaceModalCandidateRegressions

/-! Source-realizable controls for the complete polynomial residual semantics. -/

namespace Navier.Semantics.FreeSurfaceSourcePolynomialResidualRegressions

open Polynomial MeasureTheory Set FreeSurfaceVertical FreeSurfacePrimitive
  FreeSurfaceModeFamily FreeSurfaceModeIndex FreeSurfaceCellCertificate FreeSurfaceSourceCell
  FreeSurfaceSourceDual FreeSurfaceModalCandidateLift FreeSurfaceModalCandidateResidual
  FreeSurfaceModeTraction FreeSurfacePolynomialDenotation FreeSurfaceResidualCoercivity
  FreeSurfaceResidualCompletion FreeSurfaceSourcePolynomialResidual FreeSurfaceSourcePolynomialResidualSlab
  FreeSurfaceModalCandidateFixtures FreeSurfaceModalCandidateRegressions
open Aeneas Aeneas.Std Result NavierFreeSurfaceSource Navier.FreeSurface
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

noncomputable section

def q5 : Frequency := frequency (xAxis 4)
def unit : Frequency := frequency (xAxis 0)

theorem q5_number : waveNumber q5 = 5 := by
  norm_num [q5, waveNumber, waveSquare, frequency, xAxis, Real.sqrt_eq_iff_eq_sq]

theorem unit_number : waveNumber unit = 1 := by
  norm_num [unit, waveNumber, waveSquare, frequency, xAxis]

theorem q5_gap : restoringGap stationaryPoint q5 = 24 := by
  rw [restoringGap_eq, ← waveNumber_sq, q5_number, stationary_fields.2.2.2.2]
  norm_num

theorem stationary_unit_zero (start t : ℝ) :
    residual stationaryReconstruction stationaryParameters unit start t = 0 := by
  rw [stationary_residual _ _ _ _ _ (stationary_q start t) stationary_rate,
    restoringGap, restoringWeight_unit _ _ unit_number, sub_self, zero_smul, neg_zero]

theorem stationary_q5_nonzero (start t : ℝ) :
    residual stationaryReconstruction stationaryParameters q5 start t ≠ 0 := by
  have formula := stationary_residual stationaryReconstruction stationaryParameters q5 start t
    (stationary_q start t) stationary_rate
  rw [stationary_height, q5_gap] at formula
  have evaluated := congrArg (fun f => f (chartLift stationaryPoint q5 .Cubic (decode stationaryHeight))) formula
  simp only [neg_apply, smul_apply, normalLoad_apply, normalVelocityTrace_inclusion,
    chartLift_normalTrace, inner_smul_right, real_inner_self_eq_norm_sq, stationary_height_norm] at evaluated
  intro zero
  rw [zero, zero_apply] at evaluated
  norm_num [Meaning.semanticWords, FreeSurfacePolynomial.cubic_beta] at evaluated

/-- The same actual committed receipt has zero unit residual and nonzero q=5 residual. -/
theorem actual_stationary_unit_vs_q5 :
    ∃ receipt after remaining,
      free_surface.commit.Producer.advance stationaryOwner stationaryPacket ⟨1#u32⟩ =
        ok (.Ok receipt, after, remaining) ∧
      Success.ReceiptMeaning stationaryOwner stationaryPacket receipt ∧
      receipt.reconstruction = stationaryReconstruction ∧
      (∀ start t, residual stationaryReconstruction stationaryParameters unit start t = 0 ∧
        residual stationaryReconstruction stationaryParameters q5 start t ≠ 0) := by
  obtain ⟨receipt, after, remaining, actual, meaning, shape⟩ := stationary_actual
  exact ⟨receipt, after, remaining, actual, meaning, shape,
    fun start t => ⟨stationary_unit_zero start t, stationary_q5_nonzero start t⟩⟩

theorem stationary_native_endpoint_zero (later : Bool) (i : Fin 2) :
    nativeEndpoint stationaryReconstruction later i = 0 := by
  have value := nativeEndpoint_cast stationaryReconstruction later 0 i
  rw [stationary_q, PiLp.zero_apply] at value
  exact_mod_cast value

theorem stationary_native_rate_zero (i : Fin 2) : nativeRate stationaryReconstruction i = 0 := by
  simp [nativeRate, stationary_native_endpoint_zero]

theorem stationary_densityRat (later : Bool) :
    densityRat stationaryReconstruction q5 later 0 =
      (-24 / 2 ^ 44 : ℚ) • backwardRat (C 1) ∧
    densityRat stationaryReconstruction q5 later 1 = 0 := by
  simp only [densityRat, stationary_native_endpoint_zero, mul_zero, zero_smul, sub_zero,
    stationary_native_rate_zero]
  norm_num [targetEndpoint, forceEndpoint, etaEndpoint, kappaRat, ratio, Admission.ratioValue,
    Admission.numerator, Admission.denominator, Admission.ratioWord, ObservationRegressions.unitParameters,
    AdmissionRegressions.uniformRatios, stationaryReconstruction, stationaryForce, stationaryHeight,
    phaseWord, Evolution.phaseWord, Array.make, Word.wordValue, waveSquareRat, q5, frequency, xAxis]

theorem stationary_kinematic_zero (start t : ℝ) :
    FreeSurfaceSourceCharges.kinematicDiscrepancy stationaryReconstruction start t = 0 := by
  rw [FreeSurfaceSourceCharges.kinematicDiscrepancy, stationary_q]
  simp [FreeSurfaceSourceCharges.heightRate, stationaryReconstruction]

theorem zero_auxiliary_source_bound (receipt : free_surface.CellReceipt)
    (parameters : Success.ParametersAdmitted receipt.reconstruction.parameters) (k : Frequency) (start t : ℝ) :
    ‖residual receipt.reconstruction parameters k start t‖ ^ 2 ≤
      ‖density receipt.reconstruction parameters k start t‖ ^ 2 /
        (physicalScale (actualPositivePoint receipt.reconstruction parameters) k * lower) := by
  have bounds := phase_completion_of_action _ _ (actualPositivePoint _ parameters).2.depth
    (actualPositivePoint _ parameters).2.viscosity
    (residual receipt.reconstruction parameters k start t)
    (density receipt.reconstruction parameters k start t) 0
    (represents_density _ parameters k start t)
  have zeroOp : phaseOperator (modeDepth (actualPositivePoint receipt.reconstruction parameters) k) 0 = 0 := by
    apply PiLp.ext
    intro i
    exact map_zero _
  simpa [phaseEnergy, curvatureEnergy, zeroOp] using bounds.2

def stationaryG : Fin 2 → Polynomial ℚ := ![(-24 / 2 ^ 44 : ℚ) • backwardRat (C 1), 0]
/-- One nonzero constant Q48 word already improves the zero-auxiliary enclosure. -/
def smallAux : Fin 2 → Polynomial ℚ := ![C (-6 / 2 ^ 48), 0]
def poorAux : Fin 2 → Polynomial ℚ := ![C 1, 0]
def improvedCenter : ℚ := 2 * pairRat stationaryG smallAux - (1 / 25) * phaseEnergyRat 25 smallAux
def improvedUpper : ℚ := improvedCenter +
  squareRat (fun i => stationaryG i - (1 / 25 : ℚ) • curvatureRat 25 (smallAux i)) /
    ((1 / 25) * (118 / 125))
def baselineUpper : ℚ := squareRat stationaryG / ((1 / 25) * (118 / 125))

def constantImage (a : ℚ) : Polynomial ℚ :=
  C (1133 / 8 * a) + monomial 1 (-775 / 6 * a) + monomial 2 (-25 * a) + monomial 4 (625 / 24 * a)

theorem curvature_constant_image (a : ℚ) : curvatureRat 25 (C a) = constantImage a := by
  simp only [curvatureRat, backwardRat, forwardRat_add, forwardRat_sub,
    forwardRat_C, forwardRat_monomial, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_monomial, Polynomial.smul_monomial, smul_eq_mul, one_pow, mul_one]
  apply Polynomial.ext
  intro n
  simp only [constantImage, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_smul,
    Polynomial.coeff_C, Polynomial.coeff_monomial, smul_eq_mul]
  split_ifs <;> ring

theorem smallAux_action (i : Fin 2) : curvatureRat 25 (smallAux i) =
    if i = 0 then constantImage (-6 / 2 ^ 48) else 0 := by
  fin_cases i
  · exact curvature_constant_image _
  · norm_num [smallAux, curvatureRat, backwardRat, forwardRat_zero]

theorem stationary_density_exact (start t : ℝ) :
    density stationaryReconstruction stationaryParameters q5 start t = phaseRational stationaryG := by
  apply PiLp.ext
  intro i
  change toL2 (densityPolynomial _ _ _ _ _ i) = _
  rw [density_exact_affine_words]
  have first : densityRat stationaryReconstruction q5 false i = stationaryG i := by
    fin_cases i
    · exact (stationary_densityRat false).1
    · exact (stationary_densityRat false).2
  have last : densityRat stationaryReconstruction q5 true i = stationaryG i := by
    fin_cases i
    · exact (stationary_densityRat true).1
    · exact (stationary_densityRat true).2
  rw [first, last, sub_self, Polynomial.map_zero, smul_zero, add_zero]
  rfl

theorem stationary_q5_scales : physicalScale stationaryPoint q5 = (1 / 25 : ℝ) ∧
    modeDepth stationaryPoint q5 ^ 2 = 25 := by
  rw [physicalScale, modeDepth, q5_number, stationary_fields.1, stationary_fields.2.2.1]
  norm_num

theorem small_auxiliary_improves : 0 < improvedCenter ∧ improvedUpper < baselineUpper := by
  unfold improvedUpper
  simp_rw [smallAux_action]
  norm_num [improvedCenter, baselineUpper, stationaryG, smallAux, constantImage, pairRat, squareRat,
    phaseEnergyRat, energyRat, backwardRat, Fin.sum_univ_two,
    forwardRat_add, forwardRat_sub, forwardRat_neg, forwardRat_smul, forwardRat_C, forwardRat_one,
    forwardRat_monomial, forwardRat_zero, smul_add, smul_sub, smul_smul, Polynomial.smul_monomial,
    pow_two, mul_add, add_mul, mul_sub, sub_mul, Polynomial.monomial_mul_monomial,
    ← Polynomial.C_mul, Polynomial.C_mul_monomial, Polynomial.monomial_mul_C,
    FreeSurfacePolynomial.moment_add, moment_sub, moment_neg, moment_smul, moment_monomial, moment_C, moment_zero, moment_one]

/-- The improvement is attached to the actual source residual, not just scalar polynomial formulas. -/
theorem stationary_improved_full_dual (start t : ℝ) :
    (0 : ℝ) < (improvedCenter : ℝ) ∧
      (improvedCenter : ℝ) ≤ ‖residual stationaryReconstruction stationaryParameters q5 start t‖ ^ 2 ∧
      ‖residual stationaryReconstruction stationaryParameters q5 start t‖ ^ 2 ≤ (improvedUpper : ℝ) ∧
      (improvedUpper : ℝ) < (baselineUpper : ℝ) := by
  have represented : RepresentsPhaseResidual stationaryPoint q5
      (residual stationaryReconstruction stationaryParameters q5 start t) (phaseRational stationaryG) := by
    rw [← stationary_density_exact start t]
    exact represents_density _ stationaryParameters q5 start t
  have bounds := rational_completion_bounds stationaryPoint q5
    (residual stationaryReconstruction stationaryParameters q5 start t) stationaryG smallAux
    25 (1 / 25) (by norm_num [stationary_q5_scales.2])
    (by norm_num [stationary_q5_scales.1]) represented
  have positive : (0 : ℝ) < (improvedCenter : ℝ) := by exact_mod_cast small_auxiliary_improves.1
  have improvement : (improvedUpper : ℝ) < (baselineUpper : ℝ) := by exact_mod_cast small_auxiliary_improves.2
  exact ⟨positive, (le_max_right _ _).trans bounds.1, bounds.2, improvement⟩

theorem poor_auxiliary_center_negative :
    (2 * pairRat (fun _ => 0) poorAux - phaseEnergyRat 1 poorAux : ℚ) = -163 / 60 := by
  norm_num [poorAux, pairRat, phaseEnergyRat, energyRat, Fin.sum_univ_two,
    forwardRat_add, forwardRat_smul, forwardRat_C, forwardRat_one, forwardRat_monomial,
    forwardRat_zero, smul_add, Polynomial.smul_monomial, pow_two, mul_add, add_mul,
    Polynomial.monomial_mul_monomial, FreeSurfacePolynomial.moment_add, moment_smul, moment_monomial,
    moment_C, moment_zero, moment_one]

theorem stationary_unit_poor_auxiliary_clips (start t : ℝ) :
    max 0 (((2 * pairRat (fun _ => 0) poorAux - phaseEnergyRat 1 poorAux : ℚ)) : ℝ) = 0 ∧
      ‖residual stationaryReconstruction stationaryParameters unit start t‖ ^ 2 = 0 := by
  rw [poor_auxiliary_center_negative, stationary_unit_zero]
  norm_num

def poorUpper : ℚ := 2 * pairRat (fun _ => 0) poorAux - phaseEnergyRat 1 poorAux +
  squareRat (fun i => 0 - (1 : ℚ) • curvatureRat 1 (poorAux i)) / (118 / 125)

theorem stationary_unit_poor_auxiliary_full_dual (start t : ℝ) :
    max 0 (((2 * pairRat (fun _ => 0) poorAux - phaseEnergyRat 1 poorAux : ℚ)) : ℝ) ≤
      ‖residual stationaryReconstruction stationaryParameters unit start t‖ ^ 2 ∧
      ‖residual stationaryReconstruction stationaryParameters unit start t‖ ^ 2 ≤ (poorUpper : ℝ) := by
  have zeroPhase : phaseRational (fun _ => 0) = 0 := by
    apply PiLp.ext
    intro i
    exact rational_zero
  have represented : RepresentsPhaseResidual stationaryPoint unit
      (residual stationaryReconstruction stationaryParameters unit start t) (phaseRational (fun _ => 0)) := by
    intro v
    rw [stationary_unit_zero, zero_apply, zeroPhase, inner_zero_left]
  have bounds := rational_completion_bounds stationaryPoint unit
    (residual stationaryReconstruction stationaryParameters unit start t) (fun _ => 0) poorAux 1 1
    (by norm_num [modeDepth, unit_number, stationary_fields.1])
    (by norm_num [physicalScale, unit_number, stationary_fields.1, stationary_fields.2.2.1]) represented
  simpa only [poorUpper, one_mul] using bounds

def quinticRamp : free_surface.CellReconstruction :=
  ⟨ObservationRegressions.unitParameters, rampInitial .Quintic,
    AdmissionRegressions.zeroPhase, AdmissionRegressions.zeroPhase,
    AdmissionRegressions.zeroPhase, tinyForce, .Quintic, .Quintic, 0#u16⟩

theorem quintic_ramp_actual :
    ∃ receipt after remaining,
      free_surface.commit.Producer.advance (rampOwner .Quintic) (rampPacket false false) ⟨1#u32⟩ =
        ok (.Ok receipt, after, remaining) ∧
      Success.ReceiptMeaning (rampOwner .Quintic) (rampPacket false false) receipt ∧
      receipt.reconstruction = quinticRamp := by
  have events : SuccessWindow.events (rampOwner .Quintic).ledger = List.replicate 513 0 :=
    SuccessWindow.new_events _ (by rfl)
  have window : (SuccessWindow.events (rampOwner .Quintic).ledger).tail.sum +
      (Success.swap (rampPacket false false)).toNat ≤ 4 := by
    simp [events, ramp_swap]
  obtain ⟨receipt, after, remaining, actual, _, _, _, _, _, _, _, meaning⟩ :=
    Success.step_total (rampOwner .Quintic) (rampPacket false false) ⟨1#u32⟩
      (ramp_invariant .Quintic) (ramp_admitted false false) (by decide) window
  have saved := meaning
  have etaEnd := zero_initial_rounding .Quintic false receipt meaning
  obtain ⟨piece, _, _, pm, parameters, origin, etaStart, forceStart, forceEnd,
    oldChart, sequence, chartCall, _, _, _, _, _⟩ := meaning
  have chart : receipt.reconstruction.chart = .Quintic := by
    have noSwap : piece.swap = false := pm.2.2.trans (ramp_swap false false)
    rw [noSwap] at chartCall
    exact Result.ok.inj chartCall.symm
  have force0 : receipt.reconstruction.force_start = AdmissionRegressions.zeroPhase := by
    simpa only [ramp_start, Bool.false_eq_true, ↓reduceIte] using forceStart.trans pm.1
  have force1 : receipt.reconstruction.force_end = tinyForce := by
    simpa only [ramp_end, Bool.false_eq_true, ↓reduceIte] using forceEnd.trans pm.2.1
  have shape : receipt.reconstruction = quinticRamp := by
    cases h : receipt.reconstruction
    simp_all [quinticRamp, rampOwner, rampInitial, ObservationRegressions.zeroOwner]
  exact ⟨receipt, after, remaining, actual, saved, shape⟩

/-- Both phases and the highest omitted natural-boundary coefficient are exercised. -/
theorem quintic_ramp_top_degree_control :
    (densityRat quinticRamp q5 true 0 - densityRat quinticRamp q5 false 0).coeff 7 =
      25 * 2863337990938 / (42 * 2 ^ 92) ∧
    (densityRat quinticRamp q5 true 1 - densityRat quinticRamp q5 false 1).coeff 7 =
      -(25 * 2863337990938 / (42 * 2 ^ 92)) := by
  norm_num [densityRat, targetEndpoint, nativeEndpoint, nativeRate, forceEndpoint, etaEndpoint,
    alphaRat, depthSquareRat, kappaRat, kappa1Rat, massRat, ratio, Admission.ratioValue,
    Admission.numerator, Admission.denominator, Admission.ratioWord, ObservationRegressions.unitParameters,
    AdmissionRegressions.uniformRatios, quinticRamp, tinyForce, AdmissionRegressions.zeroPhase,
    phaseWord, Evolution.phaseWord, Array.make, Word.wordValue, waveSquareRat, q5, frequency, xAxis,
    curvatureRat, backwardRat, chartRat, Meaning.semanticWords,
    FreeSurfacePolynomial.storedPolynomial, FreeSurfacePolynomial.quinticWords,
    Fin.sum_univ_succ, forwardRat_add, forwardRat_sub, forwardRat_neg, forwardRat_smul,
    forwardRat_C, forwardRat_one, forwardRat_monomial, forwardRat_zero, Polynomial.coeff_monomial, Polynomial.coeff_one]

theorem quintic_ramp_both_phases_change :
    densityRat quinticRamp q5 true 0 ≠ densityRat quinticRamp q5 false 0 ∧
      densityRat quinticRamp q5 true 1 ≠ densityRat quinticRamp q5 false 1 := by
  constructor
  · intro same
    have coeff := quintic_ramp_top_degree_control.1
    rw [same, sub_self, Polynomial.coeff_zero] at coeff
    norm_num at coeff
  · intro same
    have coeff := quintic_ramp_top_degree_control.2
    rw [same, sub_self, Polynomial.coeff_zero] at coeff
    norm_num at coeff

theorem omitted_top_degree_cannot_match (p : Polynomial ℚ) (omitted : p.coeff 7 = 0) :
    p ≠ densityRat quinticRamp q5 true 0 - densityRat quinticRamp q5 false 0 := by
  intro same
  have coeff := congrArg (fun q : Polynomial ℚ => q.coeff 7) same
  rw [omitted, quintic_ramp_top_degree_control.1] at coeff
  norm_num at coeff

end
end Navier.Semantics.FreeSurfaceSourcePolynomialResidualRegressions
