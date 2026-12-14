import Navier.Semantics.FreeSurfaceSourceReconstruction
import Navier.Semantics.FreeSurfaceSourceDualRegressions

/-! Actual chart trajectories, signs and cell-start remaps. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceReconstructionRegressions

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfacePolynomial FreeSurfacePrimitive
  FreeSurfacePhysical FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceTimeRegularization
  FreeSurfaceCellCertificate FreeSurfaceTimeCertificate FreeSurfaceSourceCell
  FreeSurfaceSourceCharges FreeSurfaceSourceDual FreeSurfaceSourceDualRegressions
  FreeSurfaceSourceChargesRegressions FreeSurfaceSourceReconstruction
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem both_charts_all_test_pairings (p : Point) (chart : free_surface.Chart)
    (q : PhaseVector) (v : V p) :
    inner ℝ (chartLift p chart q) v =
      ∑ i, q i * form p.1 (profile (Meaning.semanticWords chart)) (projectProfiles p v i) ∧
    inner ℝ (inclusion p (chartLift p chart q)) (inclusion p v) =
      ∑ i, q i * mass p.1 (profile (Meaning.semanticWords chart)) (projectProfiles p v i) :=
  ⟨chartLift_form p chart q v, chartLift_mass p chart q v⟩

theorem cubic_normal_trace (p : Point) (q : PhaseVector) :
    normalTrace p (inclusion p (chartLift p .Cubic q)) =
      (33831096821131 / 281474976710656 : ℝ) • q := by
  simpa only [Meaning.semanticWords, cubic_beta, Rat.cast_div, Rat.cast_ofNat] using
    chartLift_normalTrace p .Cubic q

theorem quintic_normal_trace (p : Point) (q : PhaseVector) :
    normalTrace p (inclusion p (chartLift p .Quintic q)) =
      (33858860199658 / 281474976710656 : ℝ) • q := by
  simpa only [Meaning.semanticWords, quintic_beta, Rat.cast_div, Rat.cast_ofNat] using
    chartLift_normalTrace p .Quintic q

def signedPhase : PhaseVector := WithLp.toLp 2 ![(1 : ℝ), -1]

private theorem signedPhase_norm_sq : ‖signedPhase‖ ^ 2 = 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  norm_num [signedPhase]

theorem signed_two_phase_lift (p : Point) (chart : free_surface.Chart) :
    normalTrace p (inclusion p (chartLift p chart signedPhase)) 0 =
      (beta (Meaning.semanticWords chart) : ℝ) ∧
    normalTrace p (inclusion p (chartLift p chart signedPhase)) 1 =
      -(beta (Meaning.semanticWords chart) : ℝ) ∧
    chartLift p chart signedPhase ≠ 0 := by
  have trace := chartLift_normalTrace p chart signedPhase
  have first := congrArg (fun v : PhaseVector => v 0) trace
  have second := congrArg (fun v : PhaseVector => v 1) trace
  simp only [PiLp.smul_apply, signedPhase] at first second
  norm_num at first second
  refine ⟨first, second, ?_⟩
  intro zero
  change normalTrace p (inclusion p (chartLift p chart signedPhase)) 0 =
    (beta (Meaning.semanticWords chart) : ℝ) at first
  rw [zero, map_zero, map_zero, PiLp.zero_apply] at first
  cases chart <;> norm_num [Meaning.semanticWords, cubic_beta, quintic_beta] at first

theorem arbitrary_transverse_tests (p : Point) (chart : free_surface.Chart)
    (q : PhaseVector) (b : Fin 2 → L2) :
    inner ℝ (chartLift p chart q) (transverseTest p b) = 0 ∧
    inner ℝ (inclusion p (chartLift p chart q)) (inclusion p (transverseTest p b)) = 0 := by
  have projected (i : Fin 2) : projectProfiles p (transverseTest p b) i = ofSecond 0 := by
    simp only [projectProfiles, transverseTest, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [chartLift_form, chartLift_mass]
  simp [projected, form, mass, depthCurvature, ofSecond_second, ofSecond_value, ofSecond_slope]

theorem q_height_and_state_derivatives_at_real_start (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) :
    HasDerivAt (q r start) (qDot r) t ∧
    HasDerivAt (height r start) (heightRate r) t ∧
    HasDerivAt (sourceForm r parameters start) (sourceRate r parameters) t ∧
    HasDerivAt (sourceState r parameters start)
      (stateInclusion (actualPhysicalPoint r parameters) (sourceRate r parameters)) t :=
  ⟨q_deriv r start t, kinematic_uses_height_derivative r start t,
    sourceForm_deriv r parameters start t, sourceState_deriv r parameters start t⟩

theorem source_momentum_test_has_force_minus_residual (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ)
    (v : V (actualPhysicalPoint r parameters)) :
    formPivot (actualPhysicalPoint r parameters) (sourceRate r parameters)
        (encodeForm (actualPhysicalPoint r parameters) v 0) +
      coupledForm (actualPhysicalPoint r parameters) (sourceForm r parameters start t)
        (encodeForm (actualPhysicalPoint r parameters) v 0) =
      announcedForceDual r parameters start t v - residualDual r parameters start t v := by
  have balance := congrArg (fun f : StrongDual ℝ (W (actualPhysicalPoint r parameters)) =>
    f (encodeForm (actualPhysicalPoint r parameters) v 0)) (reconstruction_balance r parameters start t)
  simpa [momentumInsert_apply, pivot_apply, physicalKinematicInsert_apply, state_inner,
    stateInclusion_velocity, stateInclusion_heightEnergy, encodeForm_velocity, encodeForm_heightEnergy,
    encodeState_velocity, encodeState_heightEnergy] using balance

theorem source_height_test_has_positive_defect (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) (z : PhaseVector) :
    formPivot (actualPhysicalPoint r parameters) (sourceRate r parameters)
        (energyForm (actualPhysicalPoint r parameters) 0 z) +
      coupledForm (actualPhysicalPoint r parameters) (sourceForm r parameters start t)
        (energyForm (actualPhysicalPoint r parameters) 0 z) =
      inner ℝ (heightScale (actualPhysicalPoint r parameters) • kinematicDiscrepancy r start t) z := by
  have balance := congrArg (fun f : StrongDual ℝ (W (actualPhysicalPoint r parameters)) =>
    f (energyForm (actualPhysicalPoint r parameters) 0 z)) (reconstruction_balance r parameters start t)
  simpa [momentumInsert_apply, pivot_apply, physicalKinematicInsert_apply, state_inner,
    stateInclusion_velocity, stateInclusion_heightEnergy, formVelocity_energyForm, formHeightEnergy_energyForm,
    encodeState_velocity, encodeState_heightEnergy] using balance

def nonzeroLoadDifference (p : Point) : StrongDual ℝ (V p) := normalForceDual p signedPhase

theorem nonzero_load_difference_enters_once (p : Point) (R : StrongDual ℝ (V p)) :
    nonzeroLoadDifference p ≠ 0 ∧
      (R + nonzeroLoadDifference p) (chartLift p .Cubic signedPhase) =
        R (chartLift p .Cubic signedPhase) + 2 * (beta (Meaning.semanticWords .Cubic) : ℝ) := by
  have evaluation : nonzeroLoadDifference p (chartLift p .Cubic signedPhase) =
      2 * (beta (Meaning.semanticWords .Cubic) : ℝ) := by
    change inner ℝ signedPhase (normalTrace p (inclusion p (chartLift p .Cubic signedPhase))) = _
    rw [chartLift_normalTrace, inner_smul_right, real_inner_self_eq_norm_sq, signedPhase_norm_sq]
    ring
  constructor
  · intro zero
    rw [zero, zero_apply] at evaluation
    norm_num [Meaning.semanticWords, cubic_beta] at evaluation
  · rw [add_apply, evaluation]

theorem exact_announced_load_subtraction_signs (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ)
    (reference : ℝ → W (actualPhysicalPoint r parameters))
    (reference_memLp : MemLp reference 2 (cellMeasure start))
    (reference_weak : HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      reference (fun t => -coupledForm (actualPhysicalPoint r parameters) (reference t) +
        momentumInsert (actualPhysicalPoint r parameters) (announcedForceDual r parameters start t))) :
    HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      (reference - sourceForm r parameters start)
      (fun t => -coupledForm (actualPhysicalPoint r parameters) (reference t - sourceForm r parameters start t) +
        momentumInsert (actualPhysicalPoint r parameters) (residualDual r parameters start t) -
        pivot (actualPhysicalPoint r parameters)
          (physicalKinematicInsert (actualPhysicalPoint r parameters) (kinematicDiscrepancy r start t))) :=
  exact_load_reference_subtraction r parameters start reference reference_memLp reference_weak

theorem constant_nonzero_load_reference_error (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ)
    (reference : ℝ → W (actualPhysicalPoint r parameters))
    (reference_memLp : MemLp reference 2 (cellMeasure start))
    (reference_weak : HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      reference (fun t => -coupledForm (actualPhysicalPoint r parameters) (reference t) +
        momentumInsert (actualPhysicalPoint r parameters)
          (announcedForceDual r parameters start t + nonzeroLoadDifference (actualPhysicalPoint r parameters)))) :
    nonzeroLoadDifference (actualPhysicalPoint r parameters) ≠ 0 ∧
      HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
        (reference - sourceForm r parameters start)
        (fun t => -coupledForm (actualPhysicalPoint r parameters) (reference t - sourceForm r parameters start t) +
          momentumInsert (actualPhysicalPoint r parameters)
            (residualDual r parameters start t + nonzeroLoadDifference (actualPhysicalPoint r parameters)) -
          pivot (actualPhysicalPoint r parameters)
            (physicalKinematicInsert (actualPhysicalPoint r parameters) (kinematicDiscrepancy r start t))) :=
  ⟨(nonzero_load_difference_enters_once _ 0).1,
    reference_subtraction r parameters start reference (fun _ => nonzeroLoadDifference (actualPhysicalPoint r parameters))
      reference_memLp (memLp_const _) reference_weak⟩

theorem remap_uses_start_and_cell_end_uses_end (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    sourceState r parameters start start = boundaryX r parameters r.chart ∧
    sourceState r parameters start (start + step) = encodeState (actualPhysicalPoint r parameters)
      (inclusion (actualPhysicalPoint r parameters)
        (chartLift (actualPhysicalPoint r parameters) r.chart
          (endpointQ r.parameters r.force_end r.eta_end))) (decode r.eta_end) :=
  ⟨sourceState_cell_start r parameters start, sourceState_cell_end r parameters start⟩

theorem encoded_remap_preserves_height_force_and_coefficient (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) :
    physicalHeight (actualPhysicalPoint r parameters) (boundaryX r parameters r.chart) =
      physicalHeight (actualPhysicalPoint r parameters) (boundaryX r parameters r.old_chart) ∧
    (boundaryState r r.chart).forcing = (boundaryState r r.old_chart).forcing ∧
    (boundaryState r r.chart).coefficient = (boundaryState r r.old_chart).coefficient := by
  exact ⟨(boundaryX_physicalHeight r parameters r.chart).trans
    (boundaryX_physicalHeight r parameters r.old_chart).symm,
    (boundary_state_preserved r).2.1, (boundary_state_preserved r).2.2.1⟩

theorem cubic_to_quintic_encoded_start_remap (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters)
    (old : r.old_chart = .Cubic) (new : r.chart = .Quintic) :
    ‖boundaryX r parameters .Quintic - boundaryX r parameters .Cubic‖ = chartJumpNorm r := by
  simpa only [old, new] using boundaryX_jump_norm r parameters

theorem quintic_to_cubic_encoded_start_remap (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters)
    (old : r.old_chart = .Quintic) (new : r.chart = .Cubic) :
    ‖boundaryX r parameters .Cubic - boundaryX r parameters .Quintic‖ = chartJumpNorm r := by
  simpa only [old, new] using boundaryX_jump_norm r parameters

theorem no_swap_encoded_start_remap_is_zero
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (noSwap : Success.swap bytes = false) :
    let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
    boundaryX receipt.reconstruction parameters receipt.reconstruction.chart -
      boundaryX receipt.reconstruction parameters receipt.reconstruction.old_chart = 0 := by
  dsimp only
  have same : receipt.reconstruction.chart = receipt.reconstruction.old_chart := by
    simpa only [noSwap, Bool.false_eq_true, ↓reduceIte] using receipt_chart_transition owner bytes receipt meaning
  rw [same, sub_self]

theorem unchanged_reference_has_negative_remap (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (reference : X (actualPhysicalPoint r parameters)) :
    (reference - boundaryX r parameters r.chart) - (reference - boundaryX r parameters r.old_chart) =
      -(boundaryX r parameters r.chart - boundaryX r parameters r.old_chart) :=
  (same_reference_boundary_error_jump r parameters reference).1

theorem both_charts_signed_actual_call (chart : free_surface.Chart) (event : Bool) (start : ℝ) :
    ∃ owner receipt after remaining,
      free_surface.commit.Producer.advance owner (signedPacket event) ⟨1#u32⟩ = ok (.Ok receipt, after, remaining) ∧
      receipt.reconstruction.old_chart = chart ∧
      receipt.reconstruction.chart = (if event then oppositeChart chart else chart) ∧
      endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start receipt.reconstruction.eta_start 0 =
        1 / 16384 ∧
      endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start receipt.reconstruction.eta_start 1 =
        -(1 / 16384) ∧
      ∃ parameters : Success.ParametersAdmitted receipt.reconstruction.parameters,
        sourceState receipt.reconstruction parameters start start =
          boundaryX receipt.reconstruction parameters receipt.reconstruction.chart ∧
        HasWeakTimeDerivative (actualPhysicalPoint receipt.reconstruction parameters) start (start + step)
          (sourceForm receipt.reconstruction parameters start)
          (fun _ => formPivot (actualPhysicalPoint receipt.reconstruction parameters)
            (sourceRate receipt.reconstruction parameters)) ∧
        ‖boundaryX receipt.reconstruction parameters receipt.reconstruction.chart -
          boundaryX receipt.reconstruction parameters receipt.reconstruction.old_chart‖ =
            chartJumpNorm receipt.reconstruction ∧
        (∫ t, ‖residualDual receipt.reconstruction parameters start t‖ ^ 2 ∂cellMeasure start) ≤
          (receipt.charge.residual_squared.val : ℝ) / 2 ^ 80 := by
  obtain ⟨_, owner, receipt, after, remaining, _, _, call, old, new, _, _, positive, negative,
    parameters, _, bound⟩ := signed_both_charts_actual_call chart event start
  exact ⟨owner, receipt, after, remaining, call, old, new, positive, negative, parameters,
    sourceState_cell_start _ _ _, source_weak_time_derivative _ _ _, boundaryX_jump_norm _ _, bound⟩


section PublicContracts

set_option linter.unusedVariables false

example : ∀ (p : Point) (chart : free_surface.Chart),
    PhaseVector →L[ℝ] V p :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.chartLift

example : ∀ (p : Point) (chart : free_surface.Chart) (q : PhaseVector) (i : Fin 2),
    chartLift p chart q i = q i •
      strainCoordinates p (WithLp.toLp 2 ![(profile (Meaning.semanticWords chart)).secondL2, 0]) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.chartLift_apply

example : ∀ (p : Point) (chart : free_surface.Chart) (q : PhaseVector) (v : V p),
    inner ℝ (chartLift p chart q) v =
      ∑ i, q i * form p.1 (profile (Meaning.semanticWords chart)) (projectProfiles p v i) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.chartLift_form

example : ∀ (p : Point) (chart : free_surface.Chart) (q : PhaseVector) (v : V p),
    inner ℝ (inclusion p (chartLift p chart q)) (inclusion p v) =
      ∑ i, q i * mass p.1 (profile (Meaning.semanticWords chart)) (projectProfiles p v i) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.chartLift_mass

example : ∀ (p : Point) (chart : free_surface.Chart) (q : PhaseVector),
    normalTrace p (inclusion p (chartLift p chart q)) =
      (beta (Meaning.semanticWords chart) : ℝ) • q :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.chartLift_normalTrace

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ),
    W (actualPhysicalPoint r parameters) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.sourceForm

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters),
    W (actualPhysicalPoint r parameters) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.sourceRate

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ),
    X (actualPhysicalPoint r parameters) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ),
    sourceState r parameters start t = encodeState (actualPhysicalPoint r parameters)
      (inclusion (actualPhysicalPoint r parameters)
        (chartLift (actualPhysicalPoint r parameters) r.chart (q r start t))) (height r start t) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState_encode

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ),
    HasDerivAt (sourceForm r parameters start) (sourceRate r parameters) t :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.sourceForm_deriv

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ),
    HasDerivAt (sourceState r parameters start)
      (stateInclusion (actualPhysicalPoint r parameters) (sourceRate r parameters)) t :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState_deriv

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ),
    Continuous (sourceForm r parameters start) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.sourceForm_continuous

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ),
    Continuous (sourceState r parameters start) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState_continuous

example : ∀ (start : ℝ),
    timeMeasure start (start + step) = cellMeasure start :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.cell_timeMeasure

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ),
    MemLp (sourceForm r parameters start) 2 (cellMeasure start) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.sourceForm_memLp

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ),
    MemLp (sourceState r parameters start) 2 (cellMeasure start) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState_memLp

example : ∀ (r : free_surface.CellReconstruction) (start : ℝ),
    Continuous (kinematicDiscrepancy r start) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.kinematicDiscrepancy_continuous

example : ∀ (r : free_surface.CellReconstruction) (start : ℝ),
    MemLp (kinematicDiscrepancy r start) 2 (cellMeasure start) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.kinematicDiscrepancy_memLp

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ),
    MemLp (fun _ : ℝ => sourceRate r parameters) 2 (cellMeasure start) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.sourceRate_memLp

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ),
    heightRate r - normalTrace (actualPhysicalPoint r parameters)
      (velocity (actualPhysicalPoint r parameters) (sourceState r parameters start t)) =
        kinematicDiscrepancy r start t :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.source_kinematic_defect

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ),
    ‖physicalKinematicInsert (actualPhysicalPoint r parameters) (kinematicDiscrepancy r start t)‖ =
      kinematicDensity r start t :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.physicalKinematicInsert_density

example : ∀ (p : Point),
    PhaseVector →L[ℝ] StrongDual ℝ (V p) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.normalForceDual

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ),
    StrongDual ℝ (V (actualPhysicalPoint r parameters)) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.announcedForceDual

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ)
    (v : V (actualPhysicalPoint r parameters)),
    announcedForceDual r parameters start t v = forcingAction r start t
      (projectProfiles (actualPhysicalPoint r parameters) v) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.announcedForceDual_apply

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ),
    Continuous (announcedForceDual r parameters start) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.announcedForceDual_continuous

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ),
    MemLp (announcedForceDual r parameters start) 2 (cellMeasure start) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.announcedForceDual_memLp

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ),
    formPivot (actualPhysicalPoint r parameters) (sourceRate r parameters) +
      coupledForm (actualPhysicalPoint r parameters) (sourceForm r parameters start t) =
        momentumInsert (actualPhysicalPoint r parameters)
          (announcedForceDual r parameters start t - residualDual r parameters start t) +
        pivot (actualPhysicalPoint r parameters)
          (physicalKinematicInsert (actualPhysicalPoint r parameters) (kinematicDiscrepancy r start t)) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.reconstruction_balance

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ),
    HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      (sourceForm r parameters start)
      (fun _ => formPivot (actualPhysicalPoint r parameters) (sourceRate r parameters)) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.source_weak_time_derivative

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ),
    HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      (sourceForm r parameters start)
      (fun t => -coupledForm (actualPhysicalPoint r parameters) (sourceForm r parameters start t) +
        momentumInsert (actualPhysicalPoint r parameters)
          (announcedForceDual r parameters start t - residualDual r parameters start t) +
        pivot (actualPhysicalPoint r parameters)
          (physicalKinematicInsert (actualPhysicalPoint r parameters) (kinematicDiscrepancy r start t))) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.source_coupled_weak_identity

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ)
    (reference : ℝ → W (actualPhysicalPoint r parameters))
    (DeltaF : ℝ → StrongDual ℝ (V (actualPhysicalPoint r parameters)))
    (reference_memLp : MemLp reference 2 (cellMeasure start))
    (difference_memLp : MemLp DeltaF 2 (cellMeasure start))
    (reference_weak : HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      reference (fun t => -coupledForm (actualPhysicalPoint r parameters) (reference t) +
        momentumInsert (actualPhysicalPoint r parameters) (announcedForceDual r parameters start t + DeltaF t))),
    HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      (reference - sourceForm r parameters start)
      (fun t => -coupledForm (actualPhysicalPoint r parameters) (reference t - sourceForm r parameters start t) +
        momentumInsert (actualPhysicalPoint r parameters) (residualDual r parameters start t + DeltaF t) -
        pivot (actualPhysicalPoint r parameters)
          (physicalKinematicInsert (actualPhysicalPoint r parameters) (kinematicDiscrepancy r start t))) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.reference_subtraction

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ)
    (reference : ℝ → W (actualPhysicalPoint r parameters))
    (reference_memLp : MemLp reference 2 (cellMeasure start))
    (reference_weak : HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      reference (fun t => -coupledForm (actualPhysicalPoint r parameters) (reference t) +
        momentumInsert (actualPhysicalPoint r parameters) (announcedForceDual r parameters start t))),
    HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      (reference - sourceForm r parameters start)
      (fun t => -coupledForm (actualPhysicalPoint r parameters) (reference t - sourceForm r parameters start t) +
        momentumInsert (actualPhysicalPoint r parameters) (residualDual r parameters start t) -
        pivot (actualPhysicalPoint r parameters)
          (physicalKinematicInsert (actualPhysicalPoint r parameters) (kinematicDiscrepancy r start t))) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.exact_load_reference_subtraction

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ)
    (reference : ℝ → W (actualPhysicalPoint r parameters))
    (U : ℝ → X (actualPhysicalPoint r parameters))
    (continuousU : ContinuousOn U (Icc start (start + step)))
    (represents : U =ᵐ[cellMeasure start]
      fun t => stateInclusion (actualPhysicalPoint r parameters) (reference t)),
    ContinuousOn (U - sourceState r parameters start) (Icc start (start + step)) ∧
      (U - sourceState r parameters start =ᵐ[cellMeasure start]
        fun t => stateInclusion (actualPhysicalPoint r parameters)
          (reference t - sourceForm r parameters start t)) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.same_reference_error_representative

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (chart : free_surface.Chart),
    X (actualPhysicalPoint r parameters) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.boundaryX

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ),
    sourceState r parameters start start = boundaryX r parameters r.chart :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState_cell_start

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ),
    sourceState r parameters start (start + step) = encodeState (actualPhysicalPoint r parameters)
      (inclusion (actualPhysicalPoint r parameters)
        (chartLift (actualPhysicalPoint r parameters) r.chart
          (endpointQ r.parameters r.force_end r.eta_end))) (decode r.eta_end) :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState_cell_end

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (chart : free_surface.Chart),
    physicalHeight (actualPhysicalPoint r parameters) (boundaryX r parameters chart) = decode r.eta_start :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.boundaryX_physicalHeight

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters),
    ‖boundaryX r parameters r.chart - boundaryX r parameters r.old_chart‖ = chartJumpNorm r :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.boundaryX_jump_norm

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (same : r.chart = r.old_chart),
    boundaryX r parameters r.chart = boundaryX r parameters r.old_chart :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.boundaryX_no_swap

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (reference : X (actualPhysicalPoint r parameters)),
    (reference - boundaryX r parameters r.chart) - (reference - boundaryX r parameters r.old_chart) =
      -(boundaryX r parameters r.chart - boundaryX r parameters r.old_chart) ∧
      ‖(reference - boundaryX r parameters r.chart) - (reference - boundaryX r parameters r.old_chart)‖ =
        chartJumpNorm r :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.same_reference_boundary_error_jump

example : ∀ (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt),
    let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
    ‖boundaryX receipt.reconstruction parameters receipt.reconstruction.chart -
      boundaryX receipt.reconstruction parameters receipt.reconstruction.old_chart‖ ≤
        (receipt.charge.jump.val : ℝ) / 2 ^ 64 :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.receipt_boundaryX_jump_bound

example : ∀ (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (start : ℝ),
    let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
    let p := actualPhysicalPoint receipt.reconstruction parameters
    ∀ (reference : ℝ → W p) (DeltaF : ℝ → StrongDual ℝ (V p)),
      MemLp reference 2 (cellMeasure start) → MemLp DeltaF 2 (cellMeasure start) →
      HasWeakTimeDerivative p start (start + step) reference
        (fun t => -coupledForm p (reference t) +
          momentumInsert p (announcedForceDual receipt.reconstruction parameters start t + DeltaF t)) →
      HasWeakTimeDerivative p start (start + step)
        (reference - sourceForm receipt.reconstruction parameters start)
        (fun t => -coupledForm p (reference t - sourceForm receipt.reconstruction parameters start t) +
          momentumInsert p (residualDual receipt.reconstruction parameters start t + DeltaF t) -
          pivot p (physicalKinematicInsert p (kinematicDiscrepancy receipt.reconstruction start t))) ∧
        MemLp (reference - sourceForm receipt.reconstruction parameters start) 2 (cellMeasure start) ∧
        MemLp (residualDual receipt.reconstruction parameters start) 2 (cellMeasure start) ∧
        MemLp (kinematicDiscrepancy receipt.reconstruction start) 2 (cellMeasure start) ∧
        (∫ t, ‖residualDual receipt.reconstruction parameters start t‖ ^ 2 ∂cellMeasure start) ≤
          (receipt.charge.residual_squared.val : ℝ) / 2 ^ 80 ∧
        (∫ t, ‖physicalKinematicInsert p (kinematicDiscrepancy receipt.reconstruction start t)‖
          ∂cellMeasure start) ≤ (receipt.charge.kinematic.val : ℝ) / 2 ^ 64 :=
  @Navier.Semantics.FreeSurfaceSourceReconstruction.receipt_reference_error

example : ∀ (p : Point) (chart : free_surface.Chart)
    (q : PhaseVector) (v : V p),
    inner ℝ (chartLift p chart q) v =
      ∑ i, q i * form p.1 (profile (Meaning.semanticWords chart)) (projectProfiles p v i) ∧
    inner ℝ (inclusion p (chartLift p chart q)) (inclusion p v) =
      ∑ i, q i * mass p.1 (profile (Meaning.semanticWords chart)) (projectProfiles p v i) :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.both_charts_all_test_pairings

example : ∀ (p : Point) (q : PhaseVector),
    normalTrace p (inclusion p (chartLift p .Cubic q)) =
      (33831096821131 / 281474976710656 : ℝ) • q :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.cubic_normal_trace

example : ∀ (p : Point) (q : PhaseVector),
    normalTrace p (inclusion p (chartLift p .Quintic q)) =
      (33858860199658 / 281474976710656 : ℝ) • q :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.quintic_normal_trace

example : PhaseVector :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.signedPhase

example : ∀ (p : Point) (chart : free_surface.Chart),
    normalTrace p (inclusion p (chartLift p chart signedPhase)) 0 =
      (beta (Meaning.semanticWords chart) : ℝ) ∧
    normalTrace p (inclusion p (chartLift p chart signedPhase)) 1 =
      -(beta (Meaning.semanticWords chart) : ℝ) ∧
    chartLift p chart signedPhase ≠ 0 :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.signed_two_phase_lift

example : ∀ (p : Point) (chart : free_surface.Chart)
    (q : PhaseVector) (b : Fin 2 → L2),
    inner ℝ (chartLift p chart q) (transverseTest p b) = 0 ∧
    inner ℝ (inclusion p (chartLift p chart q)) (inclusion p (transverseTest p b)) = 0 :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.arbitrary_transverse_tests

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ),
    HasDerivAt (q r start) (qDot r) t ∧
    HasDerivAt (height r start) (heightRate r) t ∧
    HasDerivAt (sourceForm r parameters start) (sourceRate r parameters) t ∧
    HasDerivAt (sourceState r parameters start)
      (stateInclusion (actualPhysicalPoint r parameters) (sourceRate r parameters)) t :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.q_height_and_state_derivatives_at_real_start

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ)
    (v : V (actualPhysicalPoint r parameters)),
    formPivot (actualPhysicalPoint r parameters) (sourceRate r parameters)
        (encodeForm (actualPhysicalPoint r parameters) v 0) +
      coupledForm (actualPhysicalPoint r parameters) (sourceForm r parameters start t)
        (encodeForm (actualPhysicalPoint r parameters) v 0) =
      announcedForceDual r parameters start t v - residualDual r parameters start t v :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.source_momentum_test_has_force_minus_residual

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) (z : PhaseVector),
    formPivot (actualPhysicalPoint r parameters) (sourceRate r parameters)
        (energyForm (actualPhysicalPoint r parameters) 0 z) +
      coupledForm (actualPhysicalPoint r parameters) (sourceForm r parameters start t)
        (energyForm (actualPhysicalPoint r parameters) 0 z) =
      inner ℝ (heightScale (actualPhysicalPoint r parameters) • kinematicDiscrepancy r start t) z :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.source_height_test_has_positive_defect

example : ∀ (p : Point),
    StrongDual ℝ (V p) :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.nonzeroLoadDifference

example : ∀ (p : Point) (R : StrongDual ℝ (V p)),
    nonzeroLoadDifference p ≠ 0 ∧
      (R + nonzeroLoadDifference p) (chartLift p .Cubic signedPhase) =
        R (chartLift p .Cubic signedPhase) + 2 * (beta (Meaning.semanticWords .Cubic) : ℝ) :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.nonzero_load_difference_enters_once

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ)
    (reference : ℝ → W (actualPhysicalPoint r parameters))
    (reference_memLp : MemLp reference 2 (cellMeasure start))
    (reference_weak : HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      reference (fun t => -coupledForm (actualPhysicalPoint r parameters) (reference t) +
        momentumInsert (actualPhysicalPoint r parameters) (announcedForceDual r parameters start t))),
    HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      (reference - sourceForm r parameters start)
      (fun t => -coupledForm (actualPhysicalPoint r parameters) (reference t - sourceForm r parameters start t) +
        momentumInsert (actualPhysicalPoint r parameters) (residualDual r parameters start t) -
        pivot (actualPhysicalPoint r parameters)
          (physicalKinematicInsert (actualPhysicalPoint r parameters) (kinematicDiscrepancy r start t))) :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.exact_announced_load_subtraction_signs

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ)
    (reference : ℝ → W (actualPhysicalPoint r parameters))
    (reference_memLp : MemLp reference 2 (cellMeasure start))
    (reference_weak : HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
      reference (fun t => -coupledForm (actualPhysicalPoint r parameters) (reference t) +
        momentumInsert (actualPhysicalPoint r parameters)
          (announcedForceDual r parameters start t + nonzeroLoadDifference (actualPhysicalPoint r parameters)))),
    nonzeroLoadDifference (actualPhysicalPoint r parameters) ≠ 0 ∧
      HasWeakTimeDerivative (actualPhysicalPoint r parameters) start (start + step)
        (reference - sourceForm r parameters start)
        (fun t => -coupledForm (actualPhysicalPoint r parameters) (reference t - sourceForm r parameters start t) +
          momentumInsert (actualPhysicalPoint r parameters)
            (residualDual r parameters start t + nonzeroLoadDifference (actualPhysicalPoint r parameters)) -
          pivot (actualPhysicalPoint r parameters)
            (physicalKinematicInsert (actualPhysicalPoint r parameters) (kinematicDiscrepancy r start t))) :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.constant_nonzero_load_reference_error

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ),
    sourceState r parameters start start = boundaryX r parameters r.chart ∧
    sourceState r parameters start (start + step) = encodeState (actualPhysicalPoint r parameters)
      (inclusion (actualPhysicalPoint r parameters)
        (chartLift (actualPhysicalPoint r parameters) r.chart
          (endpointQ r.parameters r.force_end r.eta_end))) (decode r.eta_end) :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.remap_uses_start_and_cell_end_uses_end

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters),
    physicalHeight (actualPhysicalPoint r parameters) (boundaryX r parameters r.chart) =
      physicalHeight (actualPhysicalPoint r parameters) (boundaryX r parameters r.old_chart) ∧
    (boundaryState r r.chart).forcing = (boundaryState r r.old_chart).forcing ∧
    (boundaryState r r.chart).coefficient = (boundaryState r r.old_chart).coefficient :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.encoded_remap_preserves_height_force_and_coefficient

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters)
    (old : r.old_chart = .Cubic) (new : r.chart = .Quintic),
    ‖boundaryX r parameters .Quintic - boundaryX r parameters .Cubic‖ = chartJumpNorm r :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.cubic_to_quintic_encoded_start_remap

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters)
    (old : r.old_chart = .Quintic) (new : r.chart = .Cubic),
    ‖boundaryX r parameters .Cubic - boundaryX r parameters .Quintic‖ = chartJumpNorm r :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.quintic_to_cubic_encoded_start_remap

example : ∀ (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (noSwap : Success.swap bytes = false),
    let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
    boundaryX receipt.reconstruction parameters receipt.reconstruction.chart -
      boundaryX receipt.reconstruction parameters receipt.reconstruction.old_chart = 0 :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.no_swap_encoded_start_remap_is_zero

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (reference : X (actualPhysicalPoint r parameters)),
    (reference - boundaryX r parameters r.chart) - (reference - boundaryX r parameters r.old_chart) =
      -(boundaryX r parameters r.chart - boundaryX r parameters r.old_chart) :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.unchanged_reference_has_negative_remap

example : ∀ (chart : free_surface.Chart) (event : Bool) (start : ℝ),
    ∃ owner receipt after remaining,
      free_surface.commit.Producer.advance owner (signedPacket event) ⟨1#u32⟩ = ok (.Ok receipt, after, remaining) ∧
      receipt.reconstruction.old_chart = chart ∧
      receipt.reconstruction.chart = (if event then oppositeChart chart else chart) ∧
      endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start receipt.reconstruction.eta_start 0 =
        1 / 16384 ∧
      endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start receipt.reconstruction.eta_start 1 =
        -(1 / 16384) ∧
      ∃ parameters : Success.ParametersAdmitted receipt.reconstruction.parameters,
        sourceState receipt.reconstruction parameters start start =
          boundaryX receipt.reconstruction parameters receipt.reconstruction.chart ∧
        HasWeakTimeDerivative (actualPhysicalPoint receipt.reconstruction parameters) start (start + step)
          (sourceForm receipt.reconstruction parameters start)
          (fun _ => formPivot (actualPhysicalPoint receipt.reconstruction parameters)
            (sourceRate receipt.reconstruction parameters)) ∧
        ‖boundaryX receipt.reconstruction parameters receipt.reconstruction.chart -
          boundaryX receipt.reconstruction parameters receipt.reconstruction.old_chart‖ =
            chartJumpNorm receipt.reconstruction ∧
        (∫ t, ‖residualDual receipt.reconstruction parameters start t‖ ^ 2 ∂cellMeasure start) ≤
          (receipt.charge.residual_squared.val : ℝ) / 2 ^ 80 :=
  @Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.both_charts_signed_actual_call

end PublicContracts

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.chartLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.chartLift

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.chartLift_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.chartLift_apply

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.chartLift_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.chartLift_form

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.chartLift_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.chartLift_mass

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.chartLift_normalTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.chartLift_normalTrace

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.sourceForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.sourceForm

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.sourceRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.sourceRate

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState_encode

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.sourceForm_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.sourceForm_deriv

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState_deriv

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.sourceForm_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.sourceForm_continuous

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState_continuous

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.cell_timeMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.cell_timeMeasure

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.sourceForm_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.sourceForm_memLp

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState_memLp

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.kinematicDiscrepancy_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.kinematicDiscrepancy_continuous

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.kinematicDiscrepancy_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.kinematicDiscrepancy_memLp

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.sourceRate_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.sourceRate_memLp

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.source_kinematic_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.source_kinematic_defect

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.physicalKinematicInsert_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.physicalKinematicInsert_density

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.normalForceDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.normalForceDual

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.announcedForceDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.announcedForceDual

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.announcedForceDual_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.announcedForceDual_apply

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.announcedForceDual_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.announcedForceDual_continuous

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.announcedForceDual_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.announcedForceDual_memLp

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.reconstruction_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.reconstruction_balance

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.source_weak_time_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.source_weak_time_derivative

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.source_coupled_weak_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.source_coupled_weak_identity

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.reference_subtraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.reference_subtraction

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.exact_load_reference_subtraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.exact_load_reference_subtraction

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.same_reference_error_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.same_reference_error_representative

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.boundaryX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.boundaryX

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState_cell_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState_cell_start

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState_cell_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState_cell_end

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.boundaryX_physicalHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.boundaryX_physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.boundaryX_jump_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.boundaryX_jump_norm

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.boundaryX_no_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.boundaryX_no_swap

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.same_reference_boundary_error_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.same_reference_boundary_error_jump

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.receipt_boundaryX_jump_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.receipt_boundaryX_jump_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstruction.receipt_reference_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstruction.receipt_reference_error

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.both_charts_all_test_pairings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.both_charts_all_test_pairings

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.cubic_normal_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.cubic_normal_trace

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.quintic_normal_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.quintic_normal_trace

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.signedPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.signedPhase

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.signed_two_phase_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.signed_two_phase_lift

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.arbitrary_transverse_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.arbitrary_transverse_tests

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.q_height_and_state_derivatives_at_real_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.q_height_and_state_derivatives_at_real_start

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.source_momentum_test_has_force_minus_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.source_momentum_test_has_force_minus_residual

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.source_height_test_has_positive_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.source_height_test_has_positive_defect

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.nonzeroLoadDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.nonzeroLoadDifference

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.nonzero_load_difference_enters_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.nonzero_load_difference_enters_once

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.exact_announced_load_subtraction_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.exact_announced_load_subtraction_signs

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.constant_nonzero_load_reference_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.constant_nonzero_load_reference_error

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.remap_uses_start_and_cell_end_uses_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.remap_uses_start_and_cell_end_uses_end

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.encoded_remap_preserves_height_force_and_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.encoded_remap_preserves_height_force_and_coefficient

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.cubic_to_quintic_encoded_start_remap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.cubic_to_quintic_encoded_start_remap

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.quintic_to_cubic_encoded_start_remap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.quintic_to_cubic_encoded_start_remap

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.no_swap_encoded_start_remap_is_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.no_swap_encoded_start_remap_is_zero

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.unchanged_reference_has_negative_remap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.unchanged_reference_has_negative_remap

/-- info: 'Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.both_charts_signed_actual_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReconstructionRegressions.both_charts_signed_actual_call

end
end Navier.Semantics.FreeSurfaceSourceReconstructionRegressions
