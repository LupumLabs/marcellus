import Navier.Semantics.FreeSurfaceWeightedCandidateObservation
import Navier.Semantics.FreeSurfaceModalCandidateRegressions
import Navier.Semantics.FreeSurfaceWeightedTemporalPulseRegressions

/-! Omitted initial modes, separate kinematics, actual events and original-mass controls. -/

namespace Navier.Semantics.FreeSurfaceWeightedCandidateRegressions

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
  FreeSurfaceSourceCell FreeSurfaceSourceDual FreeSurfaceModalCandidateLift
  FreeSurfaceModalCandidateResidual FreeSurfaceModalCandidateComparison FreeSurfaceModalCandidatePrefix
  FreeSurfaceSourcePrefix FreeSurfaceWeightedCandidateComparison FreeSurfaceWeightedCandidateHistory
  FreeSurfaceWeightedCandidateObservation FreeSurfaceModeIndex FreeSurfaceWeightedStateSpace
  FreeSurfaceWeightedEvolution FreeSurfaceWeightedPointSlope FreeSurfaceWeightedPointSlopeEvolution
  FreeSurfaceWeightedTemporal FreeSurfaceWeightedObservation FreeSurfaceWeightedObservationMeasure
  FreeSurfaceWeightedSquareBand FreeSurfaceWeightedRegressions FreeSurfaceModalCandidateFixtures
  FreeSurfaceModalCandidateRegressions FreeSurfaceWeightedObservationRegressions
open Aeneas Aeneas.Std Result NavierFreeSurfaceSource Navier.FreeSurface
open scoped Topology ENNReal BigOperators BoundedContinuousFunction

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768

noncomputable section

def unitMix : Mixing := ⟨1, by norm_num⟩

def omittedInitial (p : Point) (R : ℕ) : State p :=
  ⟨lp.single 2 (xAxis R) (heightUnit p (xAxis R))⟩

theorem retained_zero_initial_tail_nonzero (p : Point) (R : ℕ) :
    truncate (squareBand R) (omittedInitial p R) = 0 ∧
      ‖(omittedInitial p R - (0 : State p)) -
        truncate (squareBand R) (omittedInitial p R - 0)‖ ^ 2 = 1 := by
  have outside : xAxis R ∉ squareBand R := by
    rw [mem_squareBand]
    norm_num [FreeSurfaceWeightedSquareBand.radius, xAxis]
    omega
  have zero : truncate (squareBand R) (omittedInitial p R) = 0 := by
    apply (stateEquiv p).injective
    apply lp.ext
    funext i
    change FreeSurfaceGlobalStateSpace.truncate (squareBand R) (omittedInitial p R).scaled i = 0
    rw [FreeSurfaceGlobalStateSpace.truncate_apply]
    split_ifs with inside
    · exact lp.single_apply_ne _ _ _ (by intro same; exact outside (same ▸ inside))
    · rfl
  refine ⟨zero, ?_⟩
  rw [sub_zero, zero, sub_zero]
  change ‖lp.single (E := fun i : Index => X p (frequency i)) 2 (xAxis R) (heightUnit p (xAxis R))‖ ^ 2 = 1
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), heightUnit_norm]
  norm_num

/-- Squaring the exact modal radius retains the half coefficient. -/
theorem matched_half_coefficient (data : Accounting) (mix : Mixing) (i : Index)
    (matched : data.mismatch i = 0) (kinematic : data.kinematic i = 0) (jump : data.jump i = 0) :
    data.squaredBound mix i = weight i ^ 2 * (data.initial i ^ 2 + data.momentum i / 2) := by
  rw [Accounting.squaredBound, Accounting.envelope, matched, combinedEnergy_matched, kinematic, jump,
    add_zero, add_zero, Real.sq_sqrt (add_nonneg (sq_nonneg _) (div_nonneg (data.momentum_nonneg i) (by norm_num)))]

theorem zero_residual_matched_sharp (data : Accounting) (mix : Mixing)
    (residual : ∀ i, data.momentum i = 0) (matched : ∀ i, data.mismatch i = 0)
    (kinematic : ∀ i, data.kinematic i = 0) (jump : ∀ i, data.jump i = 0) :
    (∑' i, data.squaredBound mix i) = ∑' i, weight i ^ 2 * data.initial i ^ 2 := by
  apply tsum_congr
  intro i
  rw [matched_half_coefficient data mix i (matched i) (kinematic i) (jump i), residual, zero_div, add_zero]

theorem nonzero_mismatch_charge {R L : ℝ} (mismatch : L ≠ 0) : combinedEnergy unitMix R L = R + L := by
  rw [combinedEnergy, if_neg mismatch]
  norm_num [unitMix]
  ring

theorem separate_nonzero_kinematic_radius (data : Accounting) (mix : Mixing) (i : Index)
    (initial : data.initial i = 0) (momentum : data.momentum i = 0) (mismatch : data.mismatch i = 0)
    (kinematic : data.kinematic i = 1) (jump : data.jump i = 0) :
    data.envelope mix i = 1 ∧ data.squaredBound mix i = weight i ^ 2 := by
  simp [Accounting.envelope, Accounting.squaredBound, initial, momentum, mismatch, kinematic, jump,
    combinedEnergy_matched]

theorem actual_stationary_zero_charges :
    ∃ receipt after remaining,
      free_surface.commit.Producer.advance stationaryOwner stationaryPacket ⟨1#u32⟩ = ok (.Ok receipt, after, remaining) ∧
      receipt.reconstruction = stationaryReconstruction ∧
      ∀ start, residualEnergy stationaryReconstruction stationaryParameters (frequency (xAxis 0)) start = 0 ∧
        loadCharge stationaryReconstruction stationaryParameters (frequency (xAxis 0)) start
          (announced stationaryReconstruction stationaryParameters (frequency (xAxis 0)) start) = 0 ∧
        kinematicEnergy stationaryReconstruction stationaryParameters (frequency (xAxis 0)) start = 0 := by
  obtain ⟨receipt, after, remaining, actual, _, shape⟩ := stationary_actual
  refine ⟨receipt, after, remaining, actual, shape, ?_⟩
  intro start
  have kin (t : ℝ) : FreeSurfaceSourceCharges.kinematicDiscrepancy stationaryReconstruction start t = 0 := by
    rw [FreeSurfaceSourceCharges.kinematicDiscrepancy, stationary_q, smul_zero, sub_zero]
    simp only [FreeSurfaceSourceCharges.heightRate, stationaryReconstruction, sub_self, smul_zero]
  simp [residualEnergy, stationary_primary_residual_zero, loadCharge, loadDefect, kinematicEnergy, kin]

/-- Actual zero rounding does not erase the affine kinematic discrepancy. -/
theorem actual_separate_kinematic_charge (chart : free_surface.Chart) :
    ∃ first second final remaining,
      ∃ execution : Success.Executed (rampOwner chart) ⟨2#u32⟩
        [rampPacket false false, rampPacket true true] [first, second] final remaining,
      ∃ view : ExecutionView execution,
        0 < kinematicEnergy first.reconstruction (view.parameters 0) (frequency diagonal) 0 ∧
        0 < kinematicSquareUpper first (view.parameters 0) (frequency diagonal) 0 := by
  obtain ⟨first, second, final, remaining, execution, ⟨view⟩, eta0, eta1, _, force0, force1, _⟩ :=
    ramp_actual chart false true
  have nonzero : FreeSurfaceSourceCharges.kinematicDiscrepancy first.reconstruction 0 step ≠ 0 := by
    intro zero
    have coordinateZero := congrArg (fun z : PhaseVector => z 0) zero
    cases hc : first.reconstruction.chart <;>
      norm_num [FreeSurfaceSourceCharges.kinematicDiscrepancy, FreeSurfaceSourceCharges.heightRate,
        q, FreeSurfaceSourceCell.height, forcing, affine, eta0, eta1, force0, force1,
        decode_apply, tinyForce, AdmissionRegressions.zeroPhase, Evolution.phaseWord, Array.make,
        Word.wordValue, PiLp.sub_apply, PiLp.smul_apply, Meaning.semanticWords, hc,
        FreeSurfacePolynomial.cubic_beta, FreeSurfacePolynomial.quintic_beta, step] at coordinateZero
  let g := fun t => ‖physicalKinematicInsert (actualPositivePoint first.reconstruction (view.parameters 0))
    (frequency diagonal) (FreeSurfaceSourceCharges.kinematicDiscrepancy first.reconstruction 0 t)‖
  have continuousG : Continuous g :=
    ((physicalKinematicInsert _ _).continuous.comp
      (FreeSurfaceSourceReconstruction.kinematicDiscrepancy_continuous _ _)).norm
  have positiveEnd : 0 < g step := by
    dsimp [g]
    rw [physicalKinematicInsert_norm]
    exact mul_pos (Real.sqrt_pos.mpr (restoringWeight_pos _ _)) (norm_pos_iff.mpr nonzero)
  have integralPositive := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := (0 : ℝ)) (b := step) (f := fun _ => (0 : ℝ)) (g := g)
    (by norm_num [step]) continuous_const.continuousOn continuousG.continuousOn
    (fun _ _ => norm_nonneg _) ⟨step, ⟨by norm_num [step], le_rfl⟩, positiveEnd⟩
  simp only [intervalIntegral.integral_zero] at integralPositive
  have positiveCharge : 0 < kinematicEnergy first.reconstruction (view.parameters 0) (frequency diagonal) 0 := by
    unfold kinematicEnergy
    change 0 < ∫ t in Icc (0 : ℝ) (0 + step), g t
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num [step] : (0 : ℝ) ≤ 0 + step)]
    simpa only [zero_add] using integralPositive
  exact ⟨first, second, final, remaining, execution, view, positiveCharge,
    positiveCharge.trans_le (kinematicEnergy_le_square first (view.parameters 0) (frequency diagonal) 0)⟩

/-- The actual chart change has a nonzero pre/post state jump. -/
theorem chart_switch_preserves_instantaneous_height (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) :
    physicalHeight (actualPositivePoint r parameters) k
      (boundaryState r parameters k r.chart - boundaryState r parameters k r.old_chart) = 0 := by
  simp only [map_sub, boundaryState, encodeState_physicalHeight, sub_self]

theorem actual_chart_jump_cannot_be_omitted (chart : free_surface.Chart) :
    ∃ first second final remaining,
      ∃ execution : Success.Executed (rampOwner chart) ⟨2#u32⟩
        [rampPacket false false, rampPacket true true] [first, second] final remaining,
      ∃ view : ExecutionView execution,
        0 < jumpCost view (frequency diagonal) 1 ∧
        prefixCandidate view (by simp) (frequency diagonal) 0 ⟨0, by simp⟩ step =
          prefixBefore view (by simp) (frequency diagonal) ⟨1, by simp⟩ := by
  obtain ⟨first, second, final, remaining, execution, view, _, _, firstPhase, _, jump, joined⟩ :=
    actual_affine_and_swapped_phases chart
  have nonzero : boundaryState second.reconstruction (view.parameters 1) (frequency diagonal) second.reconstruction.chart -
      boundaryState second.reconstruction (view.parameters 1) (frequency diagonal) second.reconstruction.old_chart ≠ 0 := by
    intro same
    apply firstPhase
    simp only [jumpTrace, same, map_zero, PiLp.zero_apply]
  exact ⟨first, second, final, remaining, execution, view, (norm_pos_iff.mpr nonzero).trans_le jump, joined⟩

theorem partial_original_mass_nonzero (p : Point) :
    let o := half (atom (a := 0) (b := 1) 0 (by norm_num) 0)
    let v := pointSlope p (FreeSurfaceWeightedPointSlopeRegressions.weightedSingle p (xAxis 0)
      FreeSurfaceWeightedPointSlopeRegressions.sinePhase) 0
    o.mass = 1 ∧ o.fraction = 1 / 2 ∧ E2 o (fun _ => v) = 1 := by
  dsimp only
  rw [FreeSurfaceWeightedPointSlopeRegressions.sine_origin]
  simp [E2, half, atom, Observation.mass, Observation.fraction, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two, Real.sq_sqrt]

theorem reversed_comparison {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (R : ℕ) (s t : ℝ) (dataS dataT : Accounting) (mix : Mixing) :
    comparisonRadius solution R s t dataS dataT mix = comparisonRadius solution R t s dataT dataS mix :=
  comparisonRadius_symm solution R s t dataS dataT mix

theorem coincident_same_event_side {p : Point} {a b s : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (histories : Index → ReceiptHistory p a b)
    (summability : ReceiptSummability histories f initial) (mix : Mixing) (selection : CoveredSelection histories s)
    {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b) :
    E1 o (FreeSurfaceWeightedCandidateObservation.fixedHitIncrement solution histories histories summability summability mix selection selection o) = 0 ∧
    E2 o (FreeSurfaceWeightedCandidateObservation.fixedHitIncrement solution histories histories summability summability mix selection selection o) = 0 := by
  simp [FreeSurfaceWeightedCandidateObservation.fixedHitIncrement, candidateIncrement, E1, E2]

/-- Reuse the physical pulse witness; a late full work budget cannot be time-prorated. -/
theorem late_physical_work_not_prorated {start width : ℝ} (fresh : 0 < start) (late : start ≤ 1)
    (positive : 0 < width) (narrow : width < 1) :
    let f := FreeSurfaceWeightedTemporalPulseRegressions.pulseInput
      FreeSurfacePositiveParametersRegressions.waterPoint (xAxis 0) start width (1 / 1000)
      FreeSurfaceWeightedTemporalPulseRegressions.unitPhase
    energyBudget f 0 = 1 / 500 ∧
      (∫ r in start..start + width, ∑' i, FreeSurfaceWeightedEvolution.budgetDensity f i r) = 1 / 500 ∧
      energyBudget f 0 * width / 2 <
        (∫ r in start..start + width, ∑' i, FreeSurfaceWeightedEvolution.budgetDensity f i r) :=
  FreeSurfaceWeightedTemporalPulseRegressions.pulse_not_prorated fresh late positive narrow

end
end Navier.Semantics.FreeSurfaceWeightedCandidateRegressions
