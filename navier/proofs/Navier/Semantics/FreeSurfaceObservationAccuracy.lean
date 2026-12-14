import Navier.FreeSurface.ObservationAccuracy
import Navier.FreeSurface.ObservationExecution
import Navier.Semantics.FreeSurfaceObservationShutter

/-! Accuracy of actual source-bound finite shutter readings. Physical preparation,
external-load discrepancy and scalar physical discrepancy remain separate premises. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceObservationSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceObservationAccuracy

open MeasureTheory Set FreeSurfaceCellCertificate FreeSurfaceSourceCell
  FreeSurfaceSourceDual FreeSurfaceSourcePrefix FreeSurfaceSourceGlobalCertificate
  FreeSurfaceSourceLoadComparison FreeSurfaceSourceHeightExposure FreeSurfaceSourceSpatialObservation
  FreeSurfaceObservationShutter FreeSurfaceSourceObservationEnvelope
  FreeSurfaceHorizontalRealization FreeSurfaceFiniteFootprint FreeSurfaceHilbert FreeSurfaceStateSpace
  FreeSurfaceTimeRegularization FreeSurfaceEvolutionWeakSolution
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

def stateEnvelope (initial : ℝ) (residual defects : ℕ) (mismatch : ℝ) : ℝ :=
  Real.sqrt (initial ^ 2 + (residual : ℝ) / 2 ^ 81) + (defects : ℝ) / 2 ^ 64 + mismatch

theorem ceil_real_bound (n d : ℕ) (positive : 0 < d) :
    (n : ℝ) / d ≤ ObservationArithmetic.ceilQuotient n d := by
  have bound := (ObservationArithmetic.ceilQuotient_bounds n d positive).1
  have boundReal : (n : ℝ) ≤ (ObservationArithmetic.ceilQuotient n d : ℝ) * d := by exact_mod_cast bound
  exact (div_le_iff₀ (by exact_mod_cast positive : (0 : ℝ) < d)).2 boundReal

theorem numeric_state_radius_bound (history : Observation.History)
    (initial mismatch root : Std.U32) (jumps state : Std.U128)
    (computed : ObservationStateRadius.NumericState history initial mismatch root jumps state) :
    stateEnvelope ((initial.val : ℝ) / 2 ^ 32) history.accumulation.residual_q80.val
      (history.accumulation.kinematic_q64.val + jumps.val) ((mismatch.val : ℝ) / 2 ^ 32) ≤
        (state.val : ℝ) / 2 ^ 32 := by

  have rootReal : (initial.val : ℝ) ^ 2 * 2 ^ 17 + history.accumulation.residual_q80.val ≤
      (root.val : ℝ) ^ 2 * 2 ^ 17 := by exact_mod_cast computed.root_bound
  have rootBound : Real.sqrt (((initial.val : ℝ) / 2 ^ 32) ^ 2 +
      (history.accumulation.residual_q80.val : ℝ) / 2 ^ 81) ≤
        (root.val : ℝ) / 2 ^ 32 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · norm_num at rootReal ⊢
      nlinarith
  have defectsBound := ceil_real_bound
    (history.accumulation.kinematic_q64.val + jumps.val) (2 ^ 32) (by positivity)
  have scaledDefects : ((history.accumulation.kinematic_q64.val + jumps.val : ℕ) : ℝ) / 2 ^ 64 ≤
      (ObservationArithmetic.ceilQuotient (history.accumulation.kinematic_q64.val + jumps.val) (2 ^ 32) : ℝ) / 2 ^ 32 := by
    norm_num at defectsBound ⊢
    linarith
  have stateEq : (state.val : ℝ) = (root.val : ℝ) +
      ObservationArithmetic.ceilQuotient (history.accumulation.kinematic_q64.val + jumps.val) (2 ^ 32) + mismatch.val := by
    exact_mod_cast computed.state_exact
  unfold stateEnvelope
  rw [stateEq]
  linarith

theorem numeric_state_bound (history : Observation.History) (request : Observation.Request)
    (initial mismatch : Std.U32) (jumps : Std.U128) (physical state : Std.U64)
    (data : free_surface.observation.AccuracyData)
    (computed : ObservationAccuracy.NumericCore history request initial mismatch jumps physical state data) :
    stateEnvelope ((initial.val : ℝ) / 2 ^ 32) history.accumulation.residual_q80.val
      (history.accumulation.kinematic_q64.val + jumps.val) ((mismatch.val : ℝ) / 2 ^ 32) ≤
        (state.val : ℝ) / 2 ^ 32 := by
  have numeric : ObservationStateRadius.NumericState history initial mismatch request.premises.residual_root_q32
      jumps (core.convert.num.FromU128U64.from state) :=
    ⟨computed.root, by simpa only [ObservationArithmetic.cast64_128] using computed.state_exact⟩
  simpa only [ObservationArithmetic.cast64_128] using
    numeric_state_radius_bound history initial mismatch request.premises.residual_root_q32 jumps _ numeric

theorem numeric_components_bound (history : Observation.History) (request : Observation.Request)
    (initial mismatch : Std.U32) (jumps : Std.U128) (physical state : Std.U64)
    (data : free_surface.observation.AccuracyData)
    (positive : 0 < history.shutter.original.val)
    (computed : ObservationAccuracy.NumericCore history request initial mismatch jumps physical state data) :
    2 * ((state.val : ℝ) / 2 ^ 32) * history.shutter.covered.val / history.shutter.original.val ≤
      (data.covered_q32.val : ℝ) / 2 ^ 32 ∧
    2 * (((history.accumulation.height_q32.val : ℝ) + state.val) / 2 ^ 32) *
      (history.shutter.original.val - history.shutter.covered.val : ℕ) / history.shutter.original.val ≤
        (data.missing_q32.val : ℝ) / 2 ^ 32 := by
  have coveredBound := ceil_real_bound (state.val * history.shutter.covered.val) history.shutter.original.val positive
  have coveredEq : (data.covered_q32.val : ℝ) = 2 *
      ObservationArithmetic.ceilQuotient (state.val * history.shutter.covered.val) history.shutter.original.val := by
    exact_mod_cast computed.covered
  have missingBound := ceil_real_bound ((history.accumulation.height_q32.val + state.val) *
    (history.shutter.original.val - history.shutter.covered.val)) history.shutter.original.val positive
  have missingEq : (data.missing_q32.val : ℝ) = 2 * ObservationArithmetic.ceilQuotient
      ((history.accumulation.height_q32.val + state.val) *
        (history.shutter.original.val - history.shutter.covered.val)) history.shutter.original.val := by
    exact_mod_cast computed.missing
  push_cast at coveredBound missingBound
  constructor
  · rw [coveredEq]
    convert mul_le_mul_of_nonneg_left coveredBound (by positivity : (0 : ℝ) ≤ 2 / 2 ^ 32) using 1 <;> first | rfl | ring
  · rw [missingEq]
    convert mul_le_mul_of_nonneg_left missingBound (by positivity : (0 : ℝ) ≤ 2 / 2 ^ 32) using 1 <;> first | rfl | ring

theorem phase_norm_le_l1 (a : PhaseVector) : ‖a‖ ≤ |a 0| + |a 1| := by
  have square := EvolutionBounds.norm_sq a
  have first := sq_abs (a 0)
  have second := sq_abs (a 1)
  nlinarith [norm_nonneg a, abs_nonneg (a 0), abs_nonneg (a 1),
    mul_nonneg (abs_nonneg (a 0)) (abs_nonneg (a 1))]

theorem decoded_height_bound (phase : free_surface.Q44Phase) (bound : Std.U64)
    (encoded : ObservationAccumulation.heightMagnitude phase ≤ bound.val * 2 ^ 12) :
    ‖decode phase‖ ≤ (bound.val : ℝ) / 2 ^ 32 := by
  have magnitude : |decode phase 0| + |decode phase 1| =
      (ObservationAccumulation.heightMagnitude phase : ℝ) / 2 ^ 44 := by
    simp only [ObservationAccumulation.heightMagnitude, decode_apply, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 44), Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
    ring
  have realBound : (ObservationAccumulation.heightMagnitude phase : ℝ) ≤ bound.val * 2 ^ 12 := by
    exact_mod_cast encoded
  exact (phase_norm_le_l1 (decode phase)).trans (by rw [magnitude]; norm_num at realBound ⊢; linarith)

theorem charge_prefix_le (receipts : List free_surface.CellReceipt) (count : ℕ)
    (field : free_surface.CellCharge → ℕ) :
    ObservationHistory.chargeSum (receipts.take count) field ≤ ObservationHistory.chargeSum receipts field := by
  have partition := congrArg (fun xs : List free_surface.CellReceipt => ObservationHistory.chargeSum xs field)
    (List.take_append_drop count receipts)
  simp only [ObservationHistory.chargeSum, List.map_append, List.sum_append] at partition
  change ((receipts.take count).map (fun r => field r.charge)).sum ≤ (receipts.map (fun r => field r.charge)).sum
  omega

theorem stateEnvelope_mono (distance initial mismatchActual mismatch : ℝ)
    (residualActual residual defectsActual defects : ℕ)
    (nonnegative : 0 ≤ distance) (initialBound : distance ≤ initial)
    (residualBound : residualActual ≤ residual) (defectsBound : defectsActual ≤ defects)
    (loadBound : mismatchActual ≤ mismatch) :
    stateEnvelope distance residualActual defectsActual mismatchActual ≤
      stateEnvelope initial residual defects mismatch := by
  have r : (residualActual : ℝ) ≤ residual := by exact_mod_cast residualBound
  have d : (defectsActual : ℝ) ≤ defects := by exact_mod_cast defectsBound
  have square : distance ^ 2 ≤ initial ^ 2 := by nlinarith
  have root := Real.sqrt_le_sqrt (add_le_add square
    (div_le_div_of_nonneg_right r (by positivity : (0 : ℝ) ≤ 2 ^ 81)))
  unfold stateEnvelope
  exact add_le_add (add_le_add root
    (div_le_div_of_nonneg_right d (by positivity : (0 : ℝ) ≤ 2 ^ 64))) loadBound

section Source
variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets receipts final remaining}

structure InitialInterpretation (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (request : Observation.Request) (initial : X (view.point ⟨0, nonempty⟩)) : Prop where
  before : ∀ radius, request.premises.initial = some (.BeforeFirstEvent radius) →
    ‖initial - prefixOldBoundary view nonempty ⟨0, nonempty⟩‖ ≤ (radius.val : ℝ) / 2 ^ 32
  after : ∀ radius, request.premises.initial = some (.AfterFirstEvent radius) →
    ‖initial - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ≤ (radius.val : ℝ) / 2 ^ 32

def LoadInterpretation (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (request : Observation.Request)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩))) : Prop :=
  ∀ radius, request.premises.load_mismatch_q32 = some radius →
    Real.sqrt ((1 / 2 : ℝ) * ∫ t in start..cellStart start receipts.length,
      ‖announcedLoad view nonempty start t - external t‖ ^ 2) ≤ (radius.val : ℝ) / 2 ^ 32

def StateInitialInterpretation {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (premises : free_surface.observation.StatePremises) (initial : X (view.point ⟨0, nonempty⟩)) : Prop :=
  match premises.initial with
  | .BeforeFirstEvent radius =>
    ‖initial - prefixOldBoundary view nonempty ⟨0, nonempty⟩‖ ≤ (radius.val : ℝ) / 2 ^ 32
  | .AfterFirstEvent radius =>
    ‖initial - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ≤ (radius.val : ℝ) / 2 ^ 32

def StateLoadInterpretation {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (premises : free_surface.observation.StatePremises)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩))) : Prop :=
  Real.sqrt ((1 / 2 : ℝ) * ∫ t in start..cellStart start receipts.length,
    ‖announcedLoad view nonempty start t - external t‖ ^ 2) ≤ (premises.load_mismatch_q32.val : ℝ) / 2 ^ 32

theorem state_mismatch_prefix_le (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
    (radius : Std.U32)
    (load : Real.sqrt ((1 / 2 : ℝ) * ∫ t in start..cellStart start receipts.length,
      ‖announcedLoad view nonempty start t - external t‖ ^ 2) ≤ (radius.val : ℝ) / 2 ^ 32)
    (t : ℝ) (inside : t ∈ Icc start (cellStart start receipts.length)) :
    Real.sqrt ((1 / 2 : ℝ) * ∫ x in start..t,
      ‖announcedLoad view nonempty start x - external x‖ ^ 2) ≤ (radius.val : ℝ) / 2 ^ 32 := by

  have ordered : start ≤ cellStart start receipts.length := by
    simpa only [cellStart_zero] using cellStart_mono start (Nat.zero_le receipts.length)
  have integrable : IntegrableOn (fun t => ‖announcedLoad view nonempty start t - external t‖ ^ 2)
      (Icc start (cellStart start receipts.length)) := by
    simpa only [FreeSurfaceTimeRegularization.timeMeasure, IntegrableOn, Pi.sub_apply] using
      ((announcedLoad_memLp view nonempty start).sub hf).norm.integrable_sq
  have interval := (intervalIntegrable_iff_integrableOn_Icc_of_le ordered).2 integrable
  have prefixIntegral := intervalIntegral.integral_mono_interval le_rfl inside.1 inside.2
    (Filter.Eventually.of_forall (fun x => sq_nonneg ‖announcedLoad view nonempty start x - external x‖)) interval
  exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left prefixIntegral (by norm_num))).trans load

theorem mismatch_prefix_le (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (request : Observation.Request)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
    (load : LoadInterpretation view nonempty start request external)
    (radius : Std.U32) (declared : request.premises.load_mismatch_q32 = some radius)
    (t : ℝ) (inside : t ∈ Icc start (cellStart start receipts.length)) :
    Real.sqrt ((1 / 2 : ℝ) * ∫ x in start..t,
      ‖announcedLoad view nonempty start x - external x‖ ^ 2) ≤ (radius.val : ℝ) / 2 ^ 32 :=
  state_mismatch_prefix_le view nonempty start external hf radius (load radius declared) t inside

theorem cell_in_global (start : ℝ) (i : Fin receipts.length) (t : ℝ)
    (inside : t ∈ Icc (cellStart start i.val) (cellStart start i.val + step)) :
    t ∈ Icc start (cellStart start receipts.length) := by
  constructor
  · exact (show start ≤ cellStart start i.val from by
      simpa only [cellStart_zero] using cellStart_mono start (Nat.zero_le i.val)).trans inside.1
  · apply inside.2.trans
    rw [← cellStart_succ]
    exact cellStart_mono start i.isLt

theorem finite_density_enclosure (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (cells : Slice free_surface.observation.CellMass) (shutter : free_surface.observation.Shutter)
    (shutterCall : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    (length : receipts.length = shutter.length.val) (start : ℝ) (r : Rectangle) (observable : Observable)
    (rowBound : ∀ a : PhaseVector, |observation r observable a| ≤ 2 * ‖a‖)
    (U : ℝ → X (view.point ⟨0, nonempty⟩))
    (continuous : ContinuousOn U (Icc start (cellStart start receipts.length))) (H E : ℝ)
    (stateError : ∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
      ‖U t - prefixSource view nonempty start i t‖ ≤ E)
    (sourceHeight : ∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
      ‖height (view.receipt i).reconstruction (cellStart start i.val) t‖ ≤ H) :
    |referenceSpatialExposure view nonempty r observable
        (density start (weights receipts.length shutter ObservationShutter.originalWord))
        (density start (weights receipts.length shutter ObservationShutter.originalWord)) U -
      sourceSpatialExposure view start r observable
        (density start (weights receipts.length shutter ObservationShutter.originalWord))
        (density start (weights receipts.length shutter ObservationShutter.coveredWord))| ≤
      2 * E * shutter.covered.val / shutter.original.val +
        2 * (H + E) * (shutter.original.val - shutter.covered.val : ℕ) / shutter.original.val := by
  let original := density start (weights receipts.length shutter ObservationShutter.originalWord)
  let covered := density start (weights receipts.length shutter ObservationShutter.coveredWord)
  let reference := fun t => observation r observable (physicalHeight (view.point ⟨0, nonempty⟩) (U t))
  let source := fun t => observation r observable (heightHistory view start t)
  have originalInt : Integrable original := density_integrable _ _
  have coveredInt : Integrable covered := density_integrable _ _
  have originalSupport : ∀ t ∉ Icc start (cellStart start receipts.length), original t = 0 :=
    fun t ht => density_outside _ _ ht
  have coveredSupport : ∀ t ∉ Icc start (cellStart start receipts.length), covered t = 0 :=
    fun t ht => density_outside _ _ ht
  obtain ⟨coveredRef, coveredSource⟩ := exposure_integrable view nonempty start covered coveredInt coveredSupport U continuous
  obtain ⟨fullRef, _⟩ := exposure_integrable view nonempty start original originalInt originalSupport U continuous
  have coveredRefScalar : Integrable (fun t => covered t * reference t) := by
    simpa only [reference, map_smul, smul_eq_mul] using (observation r observable).integrable_comp coveredRef
  have coveredSourceScalar : Integrable (fun t => covered t * source t) := by
    simpa only [source, map_smul, smul_eq_mul] using (observation r observable).integrable_comp coveredSource
  have fullRefScalar : Integrable (fun t => original t * reference t) := by
    simpa only [reference, map_smul, smul_eq_mul] using (observation r observable).integrable_comp fullRef
  have coverage := admitted_coverage cells shutter shutterCall receipts.length length start
  have admitted := ObservationShutter.new_success cells shutter shutterCall
  obtain ⟨originalMassEq, coveredMassEq⟩ := admitted_mass cells shutter shutterCall receipts.length length start
  have mass : 0 < originalMass original := by
    rw [originalMassEq]
    exact mul_pos (by norm_num [step]) (by exact_mod_cast admitted.positive_mass)
  have difference (i : Fin receipts.length) (t : ℝ)
      (inside : t ∈ Ico (cellStart start i.val) (cellStart start i.val + step)) :
      ‖physicalHeight (view.point ⟨0, nonempty⟩) (U t) - heightHistory view start t‖ ≤ E := by
    rw [heightHistory_cell_Ico view start i inside, ← prefixSource_physicalHeight view nonempty start i t]
    exact (physicalHeight_error_le_state _ _ _).trans (stateError i t ⟨inside.1, inside.2.le⟩)
  have coveredError (t : ℝ) (nonzero : covered t ≠ 0) : |reference t - source t| ≤ 2 * E := by
    obtain ⟨i, inside⟩ := density_nonzero_cell _ _ t nonzero
    change |observation r observable _ - observation r observable _| ≤ _
    rw [← map_sub]
    exact (rowBound _).trans (mul_le_mul_of_nonneg_left (difference i t inside) (by norm_num))
  have missingHeight (t : ℝ) (nonzero : original t - covered t ≠ 0) : |reference t| ≤ 2 * (H + E) := by
    have originalNonzero : original t ≠ 0 := by
      intro zero
      have coveredLe : covered t ≤ original t := (coverage t).2
      rw [zero] at coveredLe
      have zeroCovered : covered t = 0 := le_antisymm coveredLe (coverage t).1
      exact nonzero (by rw [zero, zeroCovered, sub_self])
    obtain ⟨i, inside⟩ := density_nonzero_cell _ _ t originalNonzero
    have heightBound : ‖physicalHeight (view.point ⟨0, nonempty⟩) (U t)‖ ≤ H + E := by
      calc
        _ ≤ ‖heightHistory view start t‖ + ‖physicalHeight (view.point ⟨0, nonempty⟩) (U t) - heightHistory view start t‖ :=
          norm_le_insert' _ _
        _ ≤ H + E := add_le_add (by
          rw [heightHistory_cell_Ico view start i inside]
          exact sourceHeight i t ⟨inside.1, inside.2.le⟩) (difference i t inside)
    exact (rowBound _).trans (mul_le_mul_of_nonneg_left heightBound (by norm_num))
  have bounded := density_accuracy original covered reference source coveredRefScalar coveredSourceScalar
    fullRefScalar originalInt coveredInt coverage mass 2 H E coveredError missingHeight
  have missingMassEq : (∫ t, original t - covered t) = step * (shutter.original.val - shutter.covered.val : ℕ) := by
    rw [integral_sub originalInt coveredInt]
    change originalMass original - originalMass covered = _
    rw [originalMassEq, coveredMassEq, Nat.cast_sub admitted.coverage]
    ring
  change |(originalMass original)⁻¹ * (∫ t, original t * reference t) -
      (originalMass original)⁻¹ * (∫ t, covered t * source t)| ≤ _ at bounded
  have coveredIntegralEq : (∫ t, covered t) = step * shutter.covered.val := coveredMassEq
  rw [originalMassEq, coveredIntegralEq, missingMassEq] at bounded
  have coefficientIdentity :
      (2 * E * (step * shutter.covered.val) + 2 * (H + E) * (step * (shutter.original.val - shutter.covered.val : ℕ))) /
        (step * shutter.original.val) =
      2 * E * shutter.covered.val / shutter.original.val +
        2 * (H + E) * (shutter.original.val - shutter.covered.val : ℕ) / shutter.original.val := by
    unfold step
    ring
  rw [coefficientIdentity] at bounded
  simpa only [referenceSpatialExposure, sourceSpatialExposure, spatialExposure, observation_denotes,
    original, covered, reference, source, originalMassEq] using bounded

end Source

def phaseReadout (history : Observation.History) : PhaseVector := WithLp.toLp 2
  ![(Word.signedValue history.accumulation.phase0 : ℝ) / ((history.shutter.original.val : ℝ) * 2 ^ 45),
    (Word.signedValue history.accumulation.phase1 : ℝ) / ((history.shutter.original.val : ℝ) * 2 ^ 45)]

section Wrapper
variable {history final : Observation.History} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {wrapper : Observation.Executed history budget packets receipts final remaining}

theorem source_readout_denotes (producer : free_surface.Producer)
    (cells : Slice free_surface.observation.CellMass) (shutter : free_surface.observation.Shutter)
    (shutterCall : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    (historyCall : free_surface.observation.History.new producer shutter = ok history)
    (view : ExecutionView (Observation.executed_source wrapper)) (nonempty : 0 < receipts.length)
    (length : receipts.length = shutter.length.val) (start : ℝ) (r : Rectangle) (observable : Observable) :
    sourceSpatialExposure view start r observable
        (density start (weights receipts.length shutter ObservationShutter.originalWord))
        (density start (weights receipts.length shutter ObservationShutter.coveredWord)) =
      observation r observable (phaseReadout final) := by
  have admitted := ObservationShutter.new_success cells shutter shutterCall
  obtain ⟨_, fixedShutter, _, _, _, _, _, phase0, phase1⟩ := ObservationHistory.fresh_meaning
    producer shutter history final budget remaining packets receipts historyCall wrapper admitted.length_bound
  have sourceInt := (exposure_integrable view nonempty start
    (density start (weights receipts.length shutter ObservationShutter.coveredWord))
    (density_integrable _ _) (fun t ht => density_outside _ _ ht) (fun _ => 0) continuousOn_const).2
  rw [sourceSpatialExposure_denotes view start r observable _ _ sourceInt (fun t ht => density_outside _ _ ht)]
  congr 1
  apply PiLp.ext
  intro phase
  rw [sourceExposure_coefficients view cells shutter shutterCall length start phase]
  fin_cases phase
  · change (ObservationHistory.phaseSum shutter 0 receipts 0 : ℝ) / ((shutter.original.val : ℝ) * 2 ^ 45) =
      (Word.signedValue final.accumulation.phase0 : ℝ) / ((final.shutter.original.val : ℝ) * 2 ^ 45)
    rw [fixedShutter, phase0]
  · change (ObservationHistory.phaseSum shutter 0 receipts 1 : ℝ) / ((shutter.original.val : ℝ) * 2 ^ 45) =
      (Word.signedValue final.accumulation.phase1 : ℝ) / ((final.shutter.original.val : ℝ) * 2 ^ 45)
    rw [fixedShutter, phase1]

theorem external_state_envelope_exists (producer : free_surface.Producer)
    (cells : Slice free_surface.observation.CellMass) (shutter : free_surface.observation.Shutter)
    (shutterCall : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    (historyCall : free_surface.observation.History.new producer shutter = ok history)
    (view : ExecutionView (Observation.executed_source wrapper)) (nonempty : 0 < receipts.length)
    (start : ℝ) (premises : free_surface.observation.StatePremises)
    (radius : Std.U32) (jumps state : Std.U128)
    (selected : ObservationStateRadius.Selected final (some premises.initial) radius jumps)
    (core : ObservationStateRadius.NumericState final radius premises.load_mismatch_q32 premises.residual_root_q32 jumps state)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
    (initial : X (view.point ⟨0, nonempty⟩))
    (initialBound : StateInitialInterpretation view nonempty start premises initial)
    (loadBound : StateLoadInterpretation view nonempty start premises external) :
    ∃ (u : ℝ → W (view.point ⟨0, nonempty⟩))
      (U : ℝ → X (view.point ⟨0, nonempty⟩)),
      MemLp u 2 (timeMeasure start (cellStart start receipts.length)) ∧
      HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start
        (cellStart start receipts.length) u (FreeSurfaceEvolutionWeakSolution.evolutionRhs _ external u) ∧
      ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
      (U =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (u t)) ∧
      U start = initial ∧
      (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
        ‖U t - prefixSource view nonempty start i t‖ ≤ (state.val : ℝ) / 2 ^ 32) := by

  have admitted := ObservationShutter.new_success cells shutter shutterCall
  obtain ⟨_, fixedShutter, _, _, residualEq, kinematicEq, jumpEq, _, _⟩ := ObservationHistory.fresh_meaning
    producer shutter history final budget remaining packets receipts historyCall wrapper admitted.length_bound
  have numeric := numeric_state_radius_bound final radius premises.load_mismatch_q32 premises.residual_root_q32 jumps state core
  have firstJump := ObservationHistory.fresh_first_jump producer shutter history final budget remaining packets receipts
    historyCall wrapper admitted.length_bound nonempty
  have residualPrefix (i : Fin receipts.length) : residualSum receipts (i.val + 1) ≤ final.accumulation.residual_q80.val := by
    rw [residualEq]
    simpa only [residualSum, ObservationHistory.chargeSum] using
      charge_prefix_le receipts (i.val + 1) (fun c => c.residual_squared.val)
  have kinematicPrefix (i : Fin receipts.length) : kinematicSum receipts (i.val + 1) ≤ final.accumulation.kinematic_q64.val := by
    rw [kinematicEq]
    simpa only [kinematicSum, ObservationHistory.chargeSum] using
      charge_prefix_le receipts (i.val + 1) (fun c => c.kinematic.val)
  have allJumpPrefix (i : Fin receipts.length) : allJumpSum receipts (i.val + 1) ≤ final.accumulation.jump_q64.val := by
    rw [jumpEq]
    simpa only [allJumpSum, ObservationHistory.chargeSum] using
      charge_prefix_le receipts (i.val + 1) (fun c => c.jump.val)
  have internalJumpPrefix (i : Fin receipts.length) :
      internalJumpSum receipts i.val ≤ final.accumulation.jump_q64.val - final.accumulation.first_jump_q64.val := by
    have tailBound := charge_prefix_le (receipts.drop 1) i.val (fun c => c.jump.val)
    have tailTotal : ObservationHistory.chargeSum (receipts.drop 1) (fun c => c.jump.val) =
        final.accumulation.jump_q64.val - final.accumulation.first_jump_q64.val := by
      rw [jumpEq, firstJump]
      cases receipts with
      | nil => simp at nonempty
      | cons head tail => simp [ObservationHistory.chargeSum]
    rw [tailTotal] at tailBound
    exact tailBound
  obtain ⟨u, U, hu, weak, continuous, ae, atInitial, post, pre⟩ :=
    external_source_certificate_exists view nonempty start external hf initial
  refine ⟨u, U, hu, weak, continuous, ae, atInitial, ?_⟩
  intro i t inside
  have mismatchAt := state_mismatch_prefix_le view nonempty start external hf premises.load_mismatch_q32 loadBound
    t (cell_in_global start i t inside)
  rcases selected with before | after
  · obtain ⟨declared, jumpsEq⟩ := before
    rw [jumpsEq] at numeric
    have lifted := stateEnvelope_mono _ _ _ _ _ _ _ _ (norm_nonneg _)
      (by simpa only [StateInitialInterpretation, Option.some.inj declared] using initialBound) (residualPrefix i)
      (Nat.add_le_add (kinematicPrefix i) (by simpa only [jumpsEq] using allJumpPrefix i)) mismatchAt
    apply (pre i t inside).trans
    simpa only [stateEnvelope, Nat.cast_add] using lifted.trans numeric
  · obtain ⟨declared, _, jumpsEq⟩ := after
    rw [jumpsEq] at numeric
    have lifted := stateEnvelope_mono _ _ _ _ _ _ _ _ (norm_nonneg _)
      (by simpa only [StateInitialInterpretation, Option.some.inj declared] using initialBound) (residualPrefix i)
      (Nat.add_le_add (kinematicPrefix i) (by simpa only [jumpsEq] using internalJumpPrefix i)) mismatchAt
    apply (post i t inside).trans
    simpa only [stateEnvelope, Nat.cast_add] using lifted.trans numeric

theorem external_envelope_exists (producer : free_surface.Producer)
    (cells : Slice free_surface.observation.CellMass) (shutter : free_surface.observation.Shutter)
    (shutterCall : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    (historyCall : free_surface.observation.History.new producer shutter = ok history)
    (view : ExecutionView (Observation.executed_source wrapper)) (nonempty : 0 < receipts.length)
    (start : ℝ) (request : Observation.Request) (data : free_surface.observation.AccuracyData)
    (computed : free_surface.observation.History.accuracy_data final request = ok (.Ok data))
    (nonnull : ¬ObservationAccuracy.Null request)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
    (initial : X (view.point ⟨0, nonempty⟩))
    (initialBound : InitialInterpretation view nonempty start request initial)
    (loadBound : LoadInterpretation view nonempty start request external) :
    ∃ (u : ℝ → W (view.point ⟨0, nonempty⟩))
      (U : ℝ → X (view.point ⟨0, nonempty⟩)) (state : Std.U64),
      data.state_q32 = some state ∧
      MemLp u 2 (timeMeasure start (cellStart start receipts.length)) ∧
      HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start
        (cellStart start receipts.length) u (FreeSurfaceEvolutionWeakSolution.evolutionRhs _ external u) ∧
      ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
      (U =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (u t)) ∧
      U start = initial ∧
      (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
        ‖U t - prefixSource view nonempty start i t‖ ≤ (state.val : ℝ) / 2 ^ 32) := by
  have admitted := ObservationShutter.new_success cells shutter shutterCall
  obtain ⟨_, fixedShutter, _, _, _, _, _, _, _⟩ := ObservationHistory.fresh_meaning
    producer shutter history final budget remaining packets receipts historyCall wrapper admitted.length_bound
  have positive : 0 < final.shutter.original.val := by simpa only [fixedShutter] using admitted.positive_mass
  obtain ⟨_, radius, mismatch, physical, jumps, _, mismatchDeclared, selected, state, core⟩ :=
    ObservationAccuracy.nonnull_success final request data nonnull positive computed
  have choiceExists : ∃ choice, request.premises.initial = some choice := by
    cases h : request.premises.initial with
    | none => simp only [h, reduceCtorEq, false_and, or_self] at selected
    | some choice => exact ⟨choice, rfl⟩
  obtain ⟨choice, declared⟩ := choiceExists
  let premises : free_surface.observation.StatePremises := ⟨choice, mismatch, request.premises.residual_root_q32⟩
  have initialMeaning : StateInitialInterpretation view nonempty start premises initial := by
    cases choice with
    | BeforeFirstEvent r => exact initialBound.before r declared
    | AfterFirstEvent r => exact initialBound.after r declared
  have selectedMeaning : ObservationStateRadius.Selected final (some premises.initial) radius jumps := by
    change ObservationStateRadius.Selected final request.premises.initial radius jumps at selected
    simpa only [premises, declared] using selected
  have numeric : ObservationStateRadius.NumericState final radius mismatch request.premises.residual_root_q32
      jumps (Std.core.convert.num.FromU128U64.from state) :=
    ⟨core.root, by simpa only [ObservationArithmetic.cast64_128] using core.state_exact⟩
  obtain ⟨u, U, hu, weak, continuous, ae, atInitial, stateError⟩ :=
    external_state_envelope_exists (wrapper := wrapper) producer cells shutter shutterCall historyCall view nonempty
      start premises radius jumps (Std.core.convert.num.FromU128U64.from state) selectedMeaning numeric external hf initial
      initialMeaning (loadBound mismatch mismatchDeclared)
  refine ⟨u, U, state, core.state_present, hu, weak, continuous, ae, atInitial, ?_⟩
  simpa only [ObservationArithmetic.cast64_128] using stateError

theorem executed_accuracy (producer : free_surface.Producer)
    (cells : Slice free_surface.observation.CellMass) (shutter : free_surface.observation.Shutter)
    (shutterCall : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    (historyCall : free_surface.observation.History.new producer shutter = ok history)
    (view : ExecutionView (Observation.executed_source wrapper)) (nonempty : 0 < receipts.length)
    (length : receipts.length = shutter.length.val) (start : ℝ)
    (request : Observation.Request) (data : free_surface.observation.AccuracyData)
    (computed : free_surface.observation.History.accuracy_data final request = ok (.Ok data))
    (nonnull : ¬ObservationAccuracy.Null request) (r : Rectangle) (observable : Observable)
    (rowBound : ∀ a : PhaseVector, |observation r observable a| ≤ 2 * ‖a‖)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
    (initial : X (view.point ⟨0, nonempty⟩))
    (initialBound : InitialInterpretation view nonempty start request initial)
    (loadBound : LoadInterpretation view nonempty start request external) :
    ∃ (u : ℝ → W (view.point ⟨0, nonempty⟩)) (U : ℝ → X (view.point ⟨0, nonempty⟩)) (state : Std.U64),
      data.state_q32 = some state ∧
      MemLp u 2 (timeMeasure start (cellStart start receipts.length)) ∧
      HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start (cellStart start receipts.length)
        u (evolutionRhs _ external u) ∧
      ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
      (U =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (u t)) ∧
      U start = initial ∧
      (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
        ‖U t - prefixSource view nonempty start i t‖ ≤ (state.val : ℝ) / 2 ^ 32) ∧
      ∀ (physical : ℝ) (radius : Std.U32), request.premises.physical_discrepancy_q32 = some radius →
        |physical - referenceSpatialExposure view nonempty r observable
          (density start (weights receipts.length shutter ObservationShutter.originalWord))
          (density start (weights receipts.length shutter ObservationShutter.originalWord)) U| ≤
            (radius.val : ℝ) / 2 ^ 32 →
        |physical - observation r observable (phaseReadout final)| ≤ (data.total_q32.val : ℝ) / 2 ^ 32 := by
  have admitted := ObservationShutter.new_success cells shutter shutterCall
  have initialSame := Result.ok.inj ((Observation.new_exact producer shutter).symm.trans historyCall)
  have initialShutter : history.shutter = shutter := (congrArg free_surface.observation.History.shutter initialSame).symm
  have fold := ObservationHistory.executed_meaning wrapper (by simpa only [initialShutter] using admitted.length_bound)
  have fixedShutter : final.shutter = shutter := fold.shutter.trans initialShutter
  have positive : 0 < final.shutter.original.val := by simpa only [fixedShutter] using admitted.positive_mass
  obtain ⟨_, radius, mismatch, physicalRadius, jumps, physicalDeclared, _, _, computedState, core⟩ :=
    ObservationAccuracy.nonnull_success final request data nonnull positive computed
  obtain ⟨u, U, state, present, hu, weak, continuous, ae, atInitial, stateError⟩ :=
    external_envelope_exists (wrapper := wrapper) producer cells shutter shutterCall historyCall view nonempty start request data computed
      nonnull external hf initial initialBound loadBound
  have stateSame : state = computedState := Option.some.inj (present.symm.trans core.state_present)
  subst computedState
  have sourceHeight (i : Fin receipts.length) (t : ℝ)
      (inside : t ∈ Icc (cellStart start i.val) (cellStart start i.val + step)) :
      ‖height (view.receipt i).reconstruction (cellStart start i.val) t‖ ≤
        (final.accumulation.height_q32.val : ℝ) / 2 ^ 32 := by
    apply affine_bound
    · exact decoded_height_bound _ _ (fold.height_start _ (List.getElem_mem i.isLt))
    · exact decoded_height_bound _ _ (fold.height_end _ (List.getElem_mem i.isLt))
    · exact inside
  have envelope := finite_density_enclosure view nonempty cells shutter shutterCall length start r observable rowBound
    U continuous ((final.accumulation.height_q32.val : ℝ) / 2 ^ 32) ((state.val : ℝ) / 2 ^ 32) stateError sourceHeight
  have components := numeric_components_bound final request radius mismatch jumps _ state data positive core
  rw [fixedShutter] at components
  simp only [add_div] at components
  have sourceBound := envelope.trans (add_le_add components.1 components.2)
  rw [source_readout_denotes (wrapper := wrapper) producer cells shutter shutterCall historyCall view nonempty length start r observable] at sourceBound
  refine ⟨u, U, state, present, hu, weak, continuous, ae, atInitial, stateError, ?_⟩
  intro physical declaredRadius declared physicalBound
  have sameRadius := Option.some.inj (declared.symm.trans physicalDeclared)
  subst declaredRadius
  have total : (data.total_q32.val : ℝ) = data.covered_q32.val + data.missing_q32.val + physicalRadius.val := by
    have arithmetic := core.total
    rw [core.physical, Aeneas.Std.core.convert.num.FromU64U32.from_val_eq] at arithmetic
    exact_mod_cast arithmetic
  calc
    _ ≤ |physical - referenceSpatialExposure view nonempty r observable
        (density start (weights receipts.length shutter ObservationShutter.originalWord))
        (density start (weights receipts.length shutter ObservationShutter.originalWord)) U| +
      |referenceSpatialExposure view nonempty r observable
        (density start (weights receipts.length shutter ObservationShutter.originalWord))
        (density start (weights receipts.length shutter ObservationShutter.originalWord)) U -
          observation r observable (phaseReadout final)| := abs_sub_le _ _ _
    _ ≤ (physicalRadius.val : ℝ) / 2 ^ 32 +
      ((data.covered_q32.val : ℝ) / 2 ^ 32 + (data.missing_q32.val : ℝ) / 2 ^ 32) :=
        add_le_add physicalBound sourceBound
    _ = _ := by rw [total]; ring

end Wrapper

def semanticObservable : free_surface.observation.Observable → Observable
  | .Height => .height
  | .SlopeX => .slope ![1, 0]
  | .SlopeY => .slope ![0, 1]

theorem semantic_row_bound (r : Rectangle) (observable : free_surface.observation.Observable)
    (a : PhaseVector) : |observation r (semanticObservable observable) a| ≤ 2 * ‖a‖ := by
  cases observable with
  | Height => exact height_row_bound r a
  | SlopeX => exact slope_x_row_bound r a
  | SlopeY =>
    rw [semanticObservable, slope_y_null, abs_zero]
    exact mul_nonneg (by norm_num) (norm_nonneg _)

def admittedRectangle (lower upper : Array Std.I32 2#usize)
    (rectangle : free_surface.observation.Rectangle)
    (actual : free_surface.observation.Rectangle.new lower upper = ok (.Ok rectangle)) : Rectangle where
  lower := fun i => ((ObservationShutter.coordinate lower i).val : ℝ) / 2 ^ 16
  upper := fun i => ((ObservationShutter.coordinate upper i).val : ℝ) / 2 ^ 16
  positive := fun i => div_lt_div_of_pos_right
    (by exact_mod_cast (ObservationShutter.rectangle_success lower upper rectangle actual).2.2 i)
    (by positivity)

def AccuracyEnclosure {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (request : Observation.Request) (data : free_surface.observation.AccuracyData)
    (sourceHistory : Observation.History) (shutter : free_surface.observation.Shutter)
    (r : Rectangle) (observable : Observable)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (initial : X (view.point ⟨0, nonempty⟩)) : Prop :=
  ∃ (u : ℝ → W (view.point ⟨0, nonempty⟩)) (U : ℝ → X (view.point ⟨0, nonempty⟩)) (state : Std.U64),
    data.state_q32 = some state ∧
    MemLp u 2 (timeMeasure start (cellStart start receipts.length)) ∧
    HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start (cellStart start receipts.length) u (evolutionRhs _ external u) ∧
    ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
    (U =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (u t)) ∧
    U start = initial ∧
    (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
      ‖U t - prefixSource view nonempty start i t‖ ≤ (state.val : ℝ) / 2 ^ 32) ∧
    ∀ (physical : ℝ) (radius : Std.U32), request.premises.physical_discrepancy_q32 = some radius →
      |physical - referenceSpatialExposure view nonempty r observable
        (density start (weights receipts.length shutter ObservationShutter.originalWord))
        (density start (weights receipts.length shutter ObservationShutter.originalWord)) U| ≤
          (radius.val : ℝ) / 2 ^ 32 →
      |physical - observation r observable (phaseReadout sourceHistory)| ≤ (data.total_q32.val : ℝ) / 2 ^ 32

/-- Public source-to-physical enclosure for the admitted nonnull rectangular
profile. Actual typed attempts and actual constructors supply all representation
and execution facts. Physical initial/load/scalar bounds stay explicit and
are not authenticated by runtime admission. The readout is denoted exactly. -/
theorem transcript_reading_accuracy (producer : free_surface.Producer)
    (cells : Slice free_surface.observation.CellMass) (shutter : free_surface.observation.Shutter)
    (history final : Observation.History) (budget remaining : free_surface.UpdateBudget)
    (attempts packets : List (Slice Std.U8)) (receipts : List free_surface.CellReceipt)
    (request : Observation.Request) (reading : free_surface.observation.Reading)
    (lower upper : Array Std.I32 2#usize) (rectangle : free_surface.observation.Rectangle)
    (shutterCall : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    (historyCall : free_surface.observation.History.new producer shutter = ok history)
    (rectangleCall : free_surface.observation.Rectangle.new lower upper = ok (.Ok rectangle))
    (footprint : request.footprint = .Rectangle rectangle)
    (active : request.observable ≠ .SlopeY)
    (transcript : ObservationExecution.Transcript history budget attempts packets receipts final remaining)
    (actual : free_surface.observation.History.accuracy final request = ok (.Pass reading) ∨
      free_surface.observation.History.accuracy final request = ok (.Inconclusive reading))
    (invariant : Success.OwnerInvariant producer)
    (legal : Success.LegalPrefix producer.sequence producer.current.force (SuccessWindow.events producer.ledger) packets) :
    reading.history = final ∧ reading.request = request ∧
    ObservationAccuracy.ReadingProjections reading ∧
    ∃ debit, ∃ execution : Observation.Executed history ⟨513#u32⟩ packets receipts final debit,
      ∃ view : ExecutionView (Observation.executed_source execution), ∃ nonempty : 0 < receipts.length,
        final.start = producer.current ∧ final.shutter = shutter ∧ receipts.length = shutter.length.val ∧
        ∀ (start : ℝ) (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
          (_hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
          (initial : X (view.point ⟨0, nonempty⟩)),
          InitialInterpretation view nonempty start request initial →
          LoadInterpretation view nonempty start request external →
          AccuracyEnclosure view nonempty start request reading.data final shutter
            (admittedRectangle lower upper rectangle rectangleCall) (semanticObservable request.observable) external initial := by
  have readout : ∃ data, free_surface.observation.History.accuracy_data final request = ok (.Ok data) ∧
      reading = ⟨final, request, data⟩ := by
    rcases actual with passed | unresolved
    · obtain ⟨data, computed, same, _⟩ := ObservationAccuracy.pass_success final request reading passed
      exact ⟨data, computed, same⟩
    · obtain ⟨data, computed, same, _⟩ := ObservationAccuracy.inconclusive_success final request reading unresolved
      exact ⟨data, computed, same⟩
  obtain ⟨data, computed, readingEq⟩ := readout
  subst reading
  have nonnull : ¬ObservationAccuracy.Null request := by
    rintro (whole | transverse)
    · rw [footprint] at whole
      cases whole
    · exact active transverse
  have admitted := ObservationShutter.new_success cells shutter shutterCall
  have initialSame := Result.ok.inj ((Observation.new_exact producer shutter).symm.trans historyCall)
  have initialShutter : history.shutter = shutter := (congrArg free_surface.observation.History.shutter initialSame).symm
  have fixedShutter := (ObservationExecution.transcript_shape transcript).2.1.trans initialShutter
  have positive : 0 < final.shutter.original.val := by simpa only [fixedShutter] using admitted.positive_mass
  have complete := (ObservationAccuracy.nonnull_success final request data nonnull positive computed).1
  obtain ⟨debit, execution, ⟨view⟩, atStart, fixed, length, nonempty⟩ := ObservationExecution.transcript_view
    producer cells shutter history final budget remaining attempts packets receipts shutterCall historyCall transcript complete invariant legal
  refine ⟨rfl, rfl, ObservationAccuracy.reading_projections _, debit, execution, view, nonempty, atStart, fixed, length, ?_⟩
  intro start external hf initial initialBound loadBound
  exact executed_accuracy (wrapper := execution) producer cells shutter shutterCall historyCall view nonempty length start
    request data computed nonnull (admittedRectangle lower upper rectangle rectangleCall) (semanticObservable request.observable)
    (semantic_row_bound _ _) external hf initial initialBound loadBound

theorem pass_strict_accuracy (history : Observation.History) (request : Observation.Request)
    (reading : free_surface.observation.Reading)
    (actual : free_surface.observation.History.accuracy history request = ok (.Pass reading))
    (physical denoted : ℝ) (enclosed : |physical - denoted| ≤ (reading.data.total_q32.val : ℝ) / 2 ^ 32) :
    |physical - denoted| < (request.tolerance_q32.val : ℝ) / 2 ^ 32 := by
  obtain ⟨data, _, same, strict⟩ := ObservationAccuracy.pass_success history request reading actual
  subst reading
  exact enclosed.trans_lt (div_lt_div_of_pos_right (by exact_mod_cast strict) (by positivity))

def modelObservation (request : Observation.Request) (r : Rectangle) (a : PhaseVector) : ℝ :=
  match request.footprint with
  | .WholePeriod => observation wholePeriod (semanticObservable request.observable) a
  | .Rectangle _ => observation r (semanticObservable request.observable) a

theorem null_model_observation (request : Observation.Request) (null : ObservationAccuracy.Null request)
    (r : Rectangle) (a : PhaseVector) : modelObservation request r a = 0 := by
  rcases null with whole | transverse
  · rw [modelObservation, whole]
    exact wholePeriod_null _ _
  · rw [modelObservation, transverse]
    cases request.footprint <;> exact slope_y_null _ _

theorem null_density_exposure (request : Observation.Request) (null : ObservationAccuracy.Null request)
    (r : Rectangle) (shutter observed : ℝ → ℝ) (coefficients : ℝ → PhaseVector) :
    (originalMass shutter)⁻¹ * (∫ t, observed t * modelObservation request r (coefficients t)) = 0 := by
  simp only [null_model_observation request null, mul_zero, integral_zero]

/-- Exact primary-mode nulls establish no state bound. Independent physical
scalar discrepancy remains charged, including at zero coverage. -/
theorem transcript_null_accuracy (producer : free_surface.Producer)
    (cells : Slice free_surface.observation.CellMass) (shutter : free_surface.observation.Shutter)
    (history final : Observation.History) (budget remaining : free_surface.UpdateBudget)
    (attempts packets : List (Slice Std.U8)) (receipts : List free_surface.CellReceipt)
    (request : Observation.Request) (reading : free_surface.observation.Reading)
    (shutterCall : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    (historyCall : free_surface.observation.History.new producer shutter = ok history)
    (transcript : ObservationExecution.Transcript history budget attempts packets receipts final remaining)
    (actual : free_surface.observation.History.accuracy final request = ok (.Pass reading) ∨
      free_surface.observation.History.accuracy final request = ok (.Inconclusive reading))
    (null : ObservationAccuracy.Null request) :
    reading.history = final ∧ reading.request = request ∧ final.start = producer.current ∧
    final.shutter = shutter ∧ receipts.length = shutter.length.val ∧
    free_surface.observation.Reading.state_error_q32 reading = ok none ∧
    free_surface.observation.Reading.covered_error_q32 reading = ok 0#u64 ∧
    free_surface.observation.Reading.missing_error_q32 reading = ok 0#u64 ∧
    ∃ radius : Std.U32, request.premises.physical_discrepancy_q32 = some radius ∧
      reading.data.total_q32.val = radius.val ∧
      ∀ (physical : ℝ) (r : Rectangle), |physical| ≤ (radius.val : ℝ) / 2 ^ 32 →
        |physical - modelObservation request r (phaseReadout final)| ≤ (reading.data.total_q32.val : ℝ) / 2 ^ 32 := by
  have readout : ∃ data, free_surface.observation.History.accuracy_data final request = ok (.Ok data) ∧
      reading = ⟨final, request, data⟩ := by
    rcases actual with passed | unresolved
    · obtain ⟨data, computed, same, _⟩ := ObservationAccuracy.pass_success final request reading passed
      exact ⟨data, computed, same⟩
    · obtain ⟨data, computed, same, _⟩ := ObservationAccuracy.inconclusive_success final request reading unresolved
      exact ⟨data, computed, same⟩
  obtain ⟨data, computed, readingEq⟩ := readout
  subst reading
  obtain ⟨complete, radius, declared, noState, coveredZero, missingZero, physical, total⟩ :=
    ObservationAccuracy.null_success final request data null computed
  have initialSame := Result.ok.inj ((Observation.new_exact producer shutter).symm.trans historyCall)
  have start := (ObservationExecution.transcript_shape transcript).1
  have fixed := (ObservationExecution.transcript_shape transcript).2.1
  have count := (ObservationExecution.transcript_shape transcript).2.2.1
  have initialStart : history.start = producer.current := (congrArg free_surface.observation.History.start initialSame).symm
  have initialShutter : history.shutter = shutter := (congrArg free_surface.observation.History.shutter initialSame).symm
  have length : receipts.length = shutter.length.val := by
    have fresh : history.completed.val = 0 := by rw [← initialSame]; rfl
    have completeVal := congrArg UScalar.val complete
    rw [fixed, initialShutter] at completeVal
    omega
  have totalValue : data.total_q32.val = radius.val := by
    rw [total, physical, Aeneas.Std.core.convert.num.FromU64U32.from_val_eq]
  have _admitted := ObservationShutter.new_success cells shutter shutterCall
  refine ⟨rfl, rfl, start.trans initialStart, fixed.trans initialShutter, length, ?_, ?_, ?_, radius, declared, totalValue, ?_⟩
  · rw [ObservationAccuracy.state_projection, noState]
  · change ok data.covered_q32 = ok 0#u64
    rw [coveredZero]
  · change ok data.missing_q32 = ok 0#u64
    rw [missingZero]
  · intro physical r bounded
    simpa only [null_model_observation request null, sub_zero, totalValue] using bounded

end
end Navier.Semantics.FreeSurfaceObservationAccuracy
