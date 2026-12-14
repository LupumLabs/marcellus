import Navier.Semantics.FreeSurfaceModalCandidatePhysical
import Navier.Semantics.FreeSurfaceModalCandidateReference
import Navier.Semantics.FreeSurfaceModalCandidateActions
import Navier.Semantics.FreeSurfaceModalCandidateFixtures

/-! Unit agreement, genuine non-unit mismatch and actual source controls. -/

namespace Navier.Semantics.FreeSurfaceModalCandidateRegressions

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
  FreeSurfaceSourceCell FreeSurfaceSourceDual FreeSurfaceModalCandidateLift FreeSurfaceModalCandidateResidual
  FreeSurfaceModalCandidateBounds FreeSurfaceModalCandidateUnit FreeSurfaceModalCandidateComparison
  FreeSurfaceModalCandidatePrefix FreeSurfaceModalCandidatePhysical FreeSurfaceModalCandidateReference
  FreeSurfaceModalCandidateActions FreeSurfaceModalCandidateFixtures FreeSurfaceModeIndex
  FreeSurfaceModeTraction FreeSurfaceSourcePrefix FreeSurfacePhysicalFourier FreeSurfaceHorizontalRealization
open Aeneas Aeneas.Std Result NavierFreeSurfaceSource Navier.FreeSurface ObservationRegressions
open scoped Topology ENNReal RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

noncomputable section

def diagonal : Index := ⟨![1, 1], Or.inl (by norm_num)⟩

theorem diagonal_square : waveSquare (frequency diagonal) = 2 := by
  norm_num [waveSquare, frequency, diagonal]

theorem axis_unit (axis : Bool) : waveNumber (frequency (if axis then yAxis 0 else xAxis 0)) = 1 := by
  cases axis <;> norm_num [waveNumber, waveSquare, frequency, xAxis, yAxis]

theorem both_unit_identifications (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (axis : Bool) (start t : ℝ) :
    stateUnit _ (frequency (if axis then yAxis 0 else xAxis 0)) (axis_unit axis)
      (candidateState r parameters (frequency (if axis then yAxis 0 else xAxis 0)) start t) =
        FreeSurfaceSourceReconstruction.sourceState r parameters start t ∧
    ‖residual r parameters (frequency (if axis then yAxis 0 else xAxis 0)) start t‖ =
      ‖FreeSurfaceSourceDual.residualDual r parameters start t‖ :=
  ⟨candidateState_unit r parameters _ (axis_unit axis) start t,
    residual_unit_norm r parameters _ (axis_unit axis) start t⟩

abbrev stationaryParameters : Success.ParametersAdmitted stationaryReconstruction.parameters := unit_parameters_admitted
abbrev stationaryPoint : Point := actualPositivePoint stationaryReconstruction stationaryParameters

theorem stationary_fields : stationaryPoint.1.depth = 1 ∧ stationaryPoint.1.density = 1 ∧
    stationaryPoint.1.viscosity = 1 ∧ stationaryPoint.1.gravity = 1 ∧ stationaryPoint.1.surfaceTension = 1 := by
  norm_num [stationaryPoint, actualPositivePoint, actualPhysicalPoint, FreeSurfaceHilbert.toPositivePoint, stationaryReconstruction, physicalParameters,
    FreeSurfacePhysical.parametersOfRatios, unitParameters, Admission.numerator, Admission.denominator,
    Admission.ratioWord, AdmissionRegressions.uniformRatios, Array.make]

theorem stationary_kappa : FreeSurfacePhysical.kappa (physicalParameters unitParameters) = 2 := by
  exact (kappa_denotes unit_parameters_admitted).symm.trans (by norm_num [Evolution.kappa, unitParameters])

theorem stationary_decode : decode stationaryForce = (2 : ℝ) • decode stationaryHeight := by
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [decode_apply, stationaryHeight, stationaryForce, Evolution.phaseWord,
    Array.make, Word.wordValue, PiLp.smul_apply]

theorem stationary_q (start t : ℝ) : q stationaryReconstruction start t = 0 := by
  simp only [q, FreeSurfaceSourceCell.height, forcing, stationaryReconstruction, affine, sub_self, smul_zero, add_zero,
    stationary_kappa, stationary_decode]

theorem stationary_rate : qDot stationaryReconstruction = 0 := by
  simp [qDot, stationaryReconstruction]

theorem stationary_height (start t : ℝ) :
    FreeSurfaceSourceCell.height stationaryReconstruction start t = decode stationaryHeight := by
  simp [FreeSurfaceSourceCell.height, stationaryReconstruction, affine]

theorem stationary_height_norm : ‖decode stationaryHeight‖ = (1 : ℝ) / 2 ^ 44 := by
  have square := EvolutionBounds.norm_sq (decode stationaryHeight)
  have first : decode stationaryHeight 0 = (1 : ℝ) / 2 ^ 44 := by
    norm_num [decode_apply, stationaryHeight, Evolution.phaseWord, Array.make, Word.wordValue]
  have second : decode stationaryHeight 1 = 0 := by
    norm_num [decode_apply, stationaryHeight, Evolution.phaseWord, Array.make, Word.wordValue]
  rw [first, second] at square
  nlinarith [norm_nonneg (decode stationaryHeight)]

/-- The mismatch itself, evaluated on an actual chart test, is strictly negative.
A positive conservative upper bound alone would not establish this separation. -/
theorem diagonal_stationary_mismatch (start t : ℝ) :
    residual stationaryReconstruction stationaryParameters (frequency diagonal) start t
      (chartLift stationaryPoint (frequency diagonal) .Cubic (decode stationaryHeight)) =
        -((FreeSurfacePolynomial.beta (Meaning.semanticWords .Cubic) : ℝ) * ((1 : ℝ) / 2 ^ 44) ^ 2) ∧
    residual stationaryReconstruction stationaryParameters (frequency diagonal) start t ≠ 0 := by
  have gap : restoringGap stationaryPoint (frequency diagonal) = 1 := by
    rw [restoringGap_eq, diagonal_square, stationary_fields.2.2.2.2]
    norm_num
  have formula := stationary_residual stationaryReconstruction stationaryParameters (frequency diagonal) start t
    (stationary_q start t) stationary_rate
  rw [stationary_height, gap, one_smul] at formula
  have evaluated := congrArg (fun f => f (chartLift stationaryPoint (frequency diagonal) .Cubic (decode stationaryHeight))) formula
  simp only [neg_apply, normalLoad_apply, normalVelocityTrace_inclusion,
    chartLift_normalTrace, inner_smul_right, real_inner_self_eq_norm_mul_norm, stationary_height_norm] at evaluated
  have exactValue : residual stationaryReconstruction stationaryParameters (frequency diagonal) start t
      (chartLift stationaryPoint (frequency diagonal) .Cubic (decode stationaryHeight)) =
        -((FreeSurfacePolynomial.beta (Meaning.semanticWords .Cubic) : ℝ) * ((1 : ℝ) / 2 ^ 44) ^ 2) := by
    convert evaluated using 1
    ring
  refine ⟨exactValue, ?_⟩
  intro zero
  rw [zero, zero_apply] at exactValue
  norm_num [Meaning.semanticWords, FreeSurfacePolynomial.cubic_beta] at exactValue

theorem stationary_actual_nonunit :
    ∃ receipt after remaining,
      free_surface.commit.Producer.advance stationaryOwner stationaryPacket ⟨1#u32⟩ = ok (.Ok receipt, after, remaining) ∧
      receipt.reconstruction = stationaryReconstruction ∧
      ∀ start t, residual stationaryReconstruction stationaryParameters (frequency diagonal) start t ≠ 0 := by
  obtain ⟨receipt, after, remaining, actual, _, shape⟩ := stationary_actual
  exact ⟨receipt, after, remaining, actual, shape, fun start t => (diagonal_stationary_mismatch start t).2⟩

theorem stationary_primary_residual_zero (start t : ℝ) :
    residual stationaryReconstruction stationaryParameters (frequency (xAxis 0)) start t = 0 := by
  rw [stationary_residual _ _ _ _ _ (stationary_q start t) stationary_rate, restoringGap_eq]
  have square : waveSquare (frequency (xAxis 0)) = 1 := by norm_num [waveSquare, frequency, xAxis]
  simp [square]

theorem stationary_target_cap : targetCap stationaryReconstruction stationaryParameters (frequency diagonal) =
    (1 : ℝ) / 2 ^ 44 := by
  have K : restoringWeight stationaryPoint (frequency diagonal) = 3 := by
    rw [restoringWeight, waveNumber_sq, diagonal_square, stationary_fields.2.1,
      stationary_fields.2.2.2.1, stationary_fields.2.2.2.2]
    norm_num
  have target : decode stationaryForce - restoringWeight stationaryPoint (frequency diagonal) • decode stationaryHeight =
      -(decode stationaryHeight) := by
    rw [K, stationary_decode]
    module
  change max ‖decode stationaryForce - restoringWeight stationaryPoint (frequency diagonal) • decode stationaryHeight‖
    ‖decode stationaryForce - restoringWeight stationaryPoint (frequency diagonal) • decode stationaryHeight‖ = _
  rw [target, norm_neg, max_self, stationary_height_norm]

theorem stationary_residual_cap : residualCap stationaryReconstruction stationaryParameters (frequency diagonal) =
    traceCap stationaryPoint (frequency diagonal) / 2 ^ 44 := by
  have qc : qCap stationaryReconstruction = 0 := by
    have endpoint : endpointQ unitParameters stationaryForce stationaryHeight = 0 := by
      simp only [endpointQ, stationary_kappa, stationary_decode, sub_self]
    simp only [qCap, stationaryReconstruction, endpoint, norm_zero, max_self]
  rw [residualCap, stationary_target_cap, qc, stationary_rate, norm_zero]
  ring

theorem stationary_kinematic_cap : kinematicCap stationaryReconstruction stationaryParameters (frequency diagonal) = 0 := by
  have qc : qCap stationaryReconstruction = 0 := by
    have endpoint : endpointQ unitParameters stationaryForce stationaryHeight = 0 := by
      simp only [endpointQ, stationary_kappa, stationary_decode, sub_self]
    simp only [qCap, stationaryReconstruction, endpoint, norm_zero, max_self]
  have rate : FreeSurfaceSourceCharges.heightRate stationaryReconstruction = 0 := by
    simp [FreeSurfaceSourceCharges.heightRate, stationaryReconstruction]
  rw [kinematicCap, qc, rate]
  simp only [norm_zero, mul_zero, add_zero]

theorem diagonal_residual_is_small : residualCap stationaryReconstruction stationaryParameters (frequency diagonal) ≤
    (1 : ℝ) / 2 ^ 44 := by
  have lam := waveNumber_ge_one (frequency diagonal)
  have trace : traceCap stationaryPoint (frequency diagonal) ≤ 1 := by
    rw [traceCap, stationary_fields.2.2.1]
    have root : 1 ≤ Real.sqrt (2 * 1 * waveNumber (frequency diagonal)) := by
      apply (Real.le_sqrt (by norm_num) (by positivity)).2
      nlinarith
    exact (inv_le_one₀ (Real.sqrt_pos.2 (by nlinarith))).2 root
  rw [stationary_residual_cap]
  exact div_le_div_of_nonneg_right trace (by positivity)

theorem stationary_comparison_useful :
    ∃ (u : ℝ → W stationaryPoint (frequency diagonal)) (U : ℝ → X stationaryPoint (frequency diagonal)),
      MemLp u 2 (FreeSurfaceHilbertTimeRegularization.timeMeasure 0 step) ∧
      FreeSurfaceModeWeakEnergy.HasWeakTimeDerivative stationaryPoint (frequency diagonal) 0 step u
        (FreeSurfaceModeWeakEnergy.evolutionRhs stationaryPoint (frequency diagonal)
          (displacedLoad stationaryReconstruction stationaryParameters (frequency diagonal) 0 0) u) ∧
      U 0 = candidateState stationaryReconstruction stationaryParameters (frequency diagonal) 0 0 ∧
      ∀ t ∈ Icc (0 : ℝ) step,
        ‖U t - candidateState stationaryReconstruction stationaryParameters (frequency diagonal) 0 t‖ ≤
          (1 : ℝ) / 2 ^ 46 := by
  obtain ⟨u, U, hu, weak, _, _, initial, bound⟩ := cell_reference_exists stationaryReconstruction stationaryParameters
    (frequency diagonal) 0 (candidateState stationaryReconstruction stationaryParameters (frequency diagonal) 0 0) 0
  have load : loadCharge stationaryReconstruction stationaryParameters (frequency diagonal) 0
      (displacedLoad stationaryReconstruction stationaryParameters (frequency diagonal) 0 0) = 0 := by
    simp [loadCharge, displacedLoad_defect]
  refine ⟨u, U, by simpa only [zero_add] using hu, by simpa only [zero_add] using weak, initial, ?_⟩
  intro t ht
  have result := bound t (by simpa only [zero_add] using ht)
  rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, load,
    add_zero, stationary_kinematic_cap, mul_zero, add_zero] at result
  refine result.trans ?_
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  have square := (sq_le_sq₀ (residualCap_nonneg _ _ _) (by positivity : 0 ≤ (1 : ℝ) / 2 ^ 44)).2 diagonal_residual_is_small
  norm_num [step] at *
  linarith

def testPhase : PhaseVector := WithLp.toLp 2 ![1, 0]

theorem normal_testPhase_nonzero (p : Point) (k : Frequency) : normalLoad p k testPhase ≠ 0 := by
  intro zero
  have paired := congrArg (fun f => f (chartLift p k .Cubic testPhase)) zero
  simp only [normalLoad_apply, normalVelocityTrace_inclusion, chartLift_normalTrace,
    zero_apply, inner_smul_right] at paired
  norm_num [testPhase, PiLp.inner_apply, Fin.sum_univ_two, Meaning.semanticWords,
    FreeSurfacePolynomial.cubic_beta] at paired

/-- Actual refusal/success/refusal attempts reach the terminal with a constructed
reference, unit physical initial height and an independent nonzero normal mismatch. -/
theorem actual_mixed_constructed_reference :
    ∃ receipt final,
      ObservationExecution.Transcript initialHistory ⟨2#u32⟩
        [BoundaryRegressions.emptyPacket, zeroPacket, BoundaryRegressions.emptyPacket]
        [zeroPacket] [receipt] final ⟨0#u32⟩ ∧
      ∃ debit, ∃ wrapper : Observation.Executed initialHistory ⟨513#u32⟩ [zeroPacket] [receipt] final debit,
        ∃ view : ExecutionView (Observation.executed_source wrapper), ∃ nonempty : 0 < [receipt].length,
          ∃ (external : (i : Fin [receipt].length) → ℝ → StrongDual ℝ (V (view.positivePoint i) (frequency diagonal)))
            (reference : (i : Fin [receipt].length) → ℝ → W (view.positivePoint i) (frequency diagonal))
            (U : ℝ → X (view.positivePoint ⟨0, nonempty⟩) (frequency diagonal)),
            CompatiblePrefix view nonempty (frequency diagonal) 0 external reference U ∧
            physicalHeight _ (frequency diagonal) (U 0) 0 = 1 ∧
            (∀ t, loadDefect (view.receipt ⟨0, nonempty⟩).reconstruction (view.parameters ⟨0, nonempty⟩)
              (frequency diagonal) 0 (external ⟨0, nonempty⟩) t = normalLoad _ (frequency diagonal) testPhase) ∧
            normalLoad (view.positivePoint ⟨0, nonempty⟩) (frequency diagonal) testPhase ≠ 0 ∧
            (∀ i : Fin [receipt].length, ∀ t ∈ Icc (cellStart 0 i.val) (cellStart 0 i.val + step), ∀ x,
              ‖gradient diagonal.1 (physicalHeight _ (frequency diagonal) (U t)) x -
                gradient diagonal.1 (FreeSurfaceSourceCell.height (view.receipt i).reconstruction (cellStart 0 i.val) t) x‖ ≤
              slopeFactor (view.positivePoint ⟨0, nonempty⟩) (frequency diagonal) *
                (Real.sqrt (‖U 0 - prefixBefore view nonempty (frequency diagonal) ⟨0, nonempty⟩‖ ^ 2 +
                  accumulated (energyCost view (frequency diagonal) 0 external) (i.val + 1)) +
                  accumulated (linearCost view (frequency diagonal)) (i.val + 1) +
                    jumpCost view (frequency diagonal) ⟨0, nonempty⟩)) := by
  obtain ⟨receipt, final, transcript, _, _, completed, _, shutter⟩ := mixed_attempts_pass
  have complete : final.completed = final.shutter.length := by rw [completed, shutter]; rfl
  obtain ⟨debit, wrapper, view, nonempty, _, _, _, certified⟩ := transcript_modal_comparison
    zeroOwner singleMass singleShutter initialHistory final ⟨2#u32⟩ ⟨0#u32⟩
    [BoundaryRegressions.emptyPacket, zeroPacket, BoundaryRegressions.emptyPacket] [zeroPacket] [receipt]
    single_shutter_actual initial_history_actual transcript complete zero_owner_invariant zero_packet_legal
  let initial := encodeState (view.positivePoint ⟨0, nonempty⟩) (frequency diagonal) 0 testPhase
  obtain ⟨external, reference, U, compatible, atInitial, load⟩ :=
    singleton_reference_exists view nonempty (frequency diagonal) 0 initial testPhase
  have bounded := certified diagonal 0 external reference U compatible
  refine ⟨receipt, final, transcript, debit, wrapper, view, nonempty, external, reference, U,
    compatible, ?_, ?_, normal_testPhase_nonzero _ _, bounded.2.2⟩
  · rw [atInitial, encodeState_physicalHeight]
    rfl
  · intro t
    rw [load]
    exact displacedLoad_defect _ _ _ _ _ _

theorem diagonal_mass_change (f g : FreeSurfaceVertical.L2) :
    massAction stationaryPoint (frequency diagonal) f g - massAction stationaryPoint (frequency (xAxis 0)) f g =
      -((1 : ℝ) / 2) * inner ℝ (FreeSurfacePrimitive.K f) (FreeSurfacePrimitive.K g) := by
  rw [massAction_difference stationaryPoint (frequency diagonal) (frequency (xAxis 0)) (axis_unit false) f g,
    waveNumber_sq, diagonal_square,
    stationary_fields.1, stationary_fields.2.1]
  ring

theorem diagonal_strain_change (f g : FreeSurfaceVertical.L2) :
    strainAction stationaryPoint (frequency diagonal) f g - strainAction stationaryPoint (frequency (xAxis 0)) f g =
      -((1 : ℝ) / 2) * inner ℝ f g +
        inner ℝ (FreeSurfacePrimitive.K (FreeSurfacePrimitive.K f)) (FreeSurfacePrimitive.K (FreeSurfacePrimitive.K g)) := by
  rw [strainAction_difference stationaryPoint (frequency diagonal) (frequency (xAxis 0)) (axis_unit false) f g,
    waveNumber_sq, diagonal_square,
    stationary_fields.1, stationary_fields.2.2.1]
  ring

def jumpTrace (r : free_surface.CellReconstruction) (parameters : Success.ParametersAdmitted r.parameters)
    (k : Frequency) : PhaseVector :=
  normalTrace _ k (velocity _ k (boundaryState r parameters k r.chart - boundaryState r parameters k r.old_chart))

theorem jumpTrace_formula (r : free_surface.CellReconstruction) (parameters : Success.ParametersAdmitted r.parameters)
    (k : Frequency) : jumpTrace r parameters k =
      ((FreeSurfacePolynomial.beta (Meaning.semanticWords r.chart) : ℝ) -
        FreeSurfacePolynomial.beta (Meaning.semanticWords r.old_chart)) •
          endpointQ r.parameters r.force_start r.eta_start := by
  simp only [jumpTrace, map_sub, boundaryState, encodeState_velocity, chartLift_normalTrace]
  module

/-- Both actual affine source phases are nonzero, and a subsequent actual swap
changes both velocity traces. The generic mass/strain changes are not omitted. -/
theorem actual_affine_and_swapped_phases (chart : free_surface.Chart) :
    ∃ first second final remaining,
      ∃ execution : Success.Executed (rampOwner chart) ⟨2#u32⟩
        [rampPacket false false, rampPacket true true] [first, second] final remaining,
      ∃ view : ExecutionView execution,
        qDot first.reconstruction 0 = (32 : ℝ) / 2 ^ 44 ∧
        qDot first.reconstruction 1 = -(32 : ℝ) / 2 ^ 44 ∧
        (jumpTrace second.reconstruction (view.parameters 1) (frequency diagonal)) 0 ≠ 0 ∧
        (jumpTrace second.reconstruction (view.parameters 1) (frequency diagonal)) 1 ≠ 0 ∧
        ‖boundaryState second.reconstruction (view.parameters 1) (frequency diagonal) second.reconstruction.chart -
          boundaryState second.reconstruction (view.parameters 1) (frequency diagonal) second.reconstruction.old_chart‖ ≤
            jumpCap second.reconstruction (view.parameters 1) (frequency diagonal) ∧
        prefixCandidate view (by simp) (frequency diagonal) 0 ⟨0, by simp⟩ step =
          prefixBefore view (by simp) (frequency diagonal) ⟨1, by simp⟩ := by
  obtain ⟨first, second, final, remaining, execution, ⟨view⟩, eta0, eta1, eta2,
    force0, force1, force2, force3, _, _, oldChart, newChart⟩ := ramp_actual chart false true
  have q0 : qDot first.reconstruction 0 = (32 : ℝ) / 2 ^ 44 := by
    norm_num [qDot, eta0, eta1, force0, force1, decode_apply, Evolution.phaseWord,
      tinyForce, AdmissionRegressions.zeroPhase, Array.make, Word.wordValue, PiLp.smul_apply, PiLp.sub_apply, step]
  have q1 : qDot first.reconstruction 1 = -(32 : ℝ) / 2 ^ 44 := by
    norm_num [qDot, eta0, eta1, force0, force1, decode_apply, Evolution.phaseWord,
      tinyForce, AdmissionRegressions.zeroPhase, Array.make, Word.wordValue, PiLp.smul_apply, PiLp.sub_apply, step]
  have change : second.reconstruction.chart = FreeSurfaceSourceCharges.oppositeChart second.reconstruction.old_chart := by
    simpa only [↓reduceIte, ← oldChart] using newChart
  have each (i : Fin 2) : jumpTrace second.reconstruction (view.parameters 1) (frequency diagonal) i ≠ 0 := by
    rw [jumpTrace_formula, change]
    change ((_ : ℝ) - _) * (endpointQ second.reconstruction.parameters second.reconstruction.force_start
      second.reconstruction.eta_start i) ≠ 0
    rw [force2, eta2]
    cases old : second.reconstruction.old_chart <;> fin_cases i <;>
      norm_num [old, FreeSurfaceSourceCharges.oppositeChart, Meaning.semanticWords, FreeSurfacePolynomial.cubic_beta,
        FreeSurfacePolynomial.quintic_beta, endpointQ, AdmissionRegressions.zeroPhase,
        decode_apply, tinyForce, Evolution.phaseWord, Array.make, Word.wordValue, PiLp.smul_apply, PiLp.sub_apply]
  refine ⟨first, second, final, remaining, execution, view, q0, q1, each 0, each 1, jump_bound _ _ _, ?_⟩
  simpa only [cellStart, Nat.cast_one, Nat.cast_zero, zero_mul, zero_add, one_mul] using
    adjacent_join view (by simp) (frequency diagonal) 0 0 (by simp)

end
end Navier.Semantics.FreeSurfaceModalCandidateRegressions
