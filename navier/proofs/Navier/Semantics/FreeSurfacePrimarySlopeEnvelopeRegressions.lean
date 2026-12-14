import Navier.Semantics.FreeSurfacePrimarySlopeEnvelope
import Navier.FreeSurface.ObservationRegressions

/-! Actual typed attempts, finite mass controls and signed-cancellation separation. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceObservationSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions

open Set MeasureTheory FreeSurfacePrimarySlopeEnvelope FreeSurfaceObservationAccuracy
  FreeSurfaceSourcePrefix FreeSurfaceSourceGlobalCertificate FreeSurfaceSourceSpatialObservation
  FreeSurfaceSourceHeightExposure FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
  FreeSurfacePhysicalFourier FreeSurfaceStateSpace ObservationRegressions
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

noncomputable section

def statePremises : PrimarySlopeEnvelope.StatePremises := ⟨.BeforeFirstEvent 1#u32, 2#u32, 65536#u32⟩

def envelope (history : Observation.History) : PrimarySlopeEnvelope.Envelope :=
  ⟨history, statePremises, ⟨131464#u64⟩, ⟨131464#u64⟩⟩

theorem envelope_actual (history : Observation.History)
    (accumulation : history.accumulation = zeroAccumulation)
    (shutter : history.shutter = singleShutter) (completed : history.completed = 1#usize) :
    free_surface.observation.History.slope_envelope history statePremises = ok (.Ok (envelope history)) := by
  unfold free_surface.observation.History.slope_envelope
    free_surface.observation.History.selected_initial free_surface.observation.History.state_radius
  rw [accumulation, shutter, completed]
  unfold free_surface.observation.Q32
  rfl

def oneSample (start : ℝ) : FiniteSamples 1 singleShutter start where
  nodes := fun _ => 1
  time := fun i _ => cellStart start i.val
  hit := fun _ _ => ![0, 0]
  original := fun _ _ => 7
  covered := fun _ _ => 3
  coverage := by intro i j; norm_num
  original_cell := by intro i; fin_cases i; norm_num [FreeSurfaceObservationShutter.weights,
    ObservationShutter.originalWord, ObservationHistory.cellAt, singleShutter, Array.set, Array.repeat]
  covered_cell := by intro i; fin_cases i; norm_num [FreeSurfaceObservationShutter.weights,
    ObservationShutter.coveredWord, ObservationHistory.cellAt, singleShutter, Array.set, Array.repeat]
  inside := by intro i j; exact ⟨le_rfl, le_add_of_nonneg_right (by norm_num [step])⟩

/-- The full finite consumer is inhabited by actual constructors and a mixed
refusal/success transcript. Its physical initial/load premises hold for matching data. -/
theorem actual_partial_strong_errors :
    ∃ receipt final,
      ObservationExecution.Transcript initialHistory ⟨2#u32⟩
        [BoundaryRegressions.emptyPacket, zeroPacket, BoundaryRegressions.emptyPacket]
        [zeroPacket] [receipt] final ⟨0#u32⟩ ∧
      free_surface.observation.History.slope_envelope final statePremises = ok (.Ok (envelope final)) ∧
      ∃ debit, ∃ execution : Observation.Executed initialHistory ⟨513#u32⟩ [zeroPacket] [receipt] final debit,
        ∃ view : ExecutionView (Observation.executed_source execution), ∃ nonempty : 0 < [receipt].length,
          FiniteEnclosure view nonempty 0 (oneSample 0) (envelope final)
            (announcedLoad view nonempty 0) (prefixOldBoundary view nonempty ⟨0, nonempty⟩) := by
  obtain ⟨receipt, final, transcript, _, accumulation, completed, _, shutter⟩ := mixed_attempts_pass
  have actual := envelope_actual final accumulation shutter completed
  obtain ⟨_, _, _, _, _, _, debit, execution, view, nonempty, _, _, _, certified⟩ :=
    transcript_primary_slope_errors zeroOwner singleMass singleShutter initialHistory final ⟨2#u32⟩ ⟨0#u32⟩
      [BoundaryRegressions.emptyPacket, zeroPacket, BoundaryRegressions.emptyPacket] [zeroPacket] [receipt]
      statePremises (envelope final) 0 (oneSample 0) single_shutter_actual initial_history_actual transcript actual
      zero_owner_invariant zero_packet_legal
  have initialMeaning : StateInitialInterpretation view nonempty 0 statePremises
      (prefixOldBoundary view nonempty ⟨0, nonempty⟩) := by
    simp only [StateInitialInterpretation, statePremises, sub_self, norm_zero]
    positivity
  have loadMeaning : StateLoadInterpretation view nonempty 0 statePremises (announcedLoad view nonempty 0) := by
    unfold StateLoadInterpretation
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), intervalIntegral.integral_zero, mul_zero, Real.sqrt_zero]
    positivity
  exact ⟨receipt, final, transcript, actual, debit, execution, view, nonempty,
    certified _ (announcedLoad_memLp view nonempty 0) _ initialMeaning loadMeaning⟩

theorem partial_mass_and_caps (history : Observation.History) :
    errorCap (envelope history) = (131464 : ℝ) / 2 ^ 32 ∧
    referenceCap (envelope history) = (131464 : ℝ) / 2 ^ 32 ∧
    (∑ i, ∑ j, (oneSample 0).covered i j) = 3 ∧
    (∑ i, ∑ j, ((oneSample 0).original i j - (oneSample 0).covered i j)) = 4 := by
  have mass := finite_samples_mass singleMass singleShutter single_shutter_actual (by rfl) (oneSample 0)
  refine ⟨by rfl, by rfl, ?_, ?_⟩
  · simpa only [singleShutter, show (3#u64).val = 3 from rfl, Nat.cast_ofNat] using mass.2.1
  · simpa only [singleShutter, show (7#u64).val - (3#u64).val = 4 from rfl, Nat.cast_ofNat] using mass.2.2

def zeroSample (start : ℝ) : FiniteSamples 1 zeroCoverageShutter start where
  nodes := fun _ => 1
  time := fun i _ => cellStart start i.val
  hit := fun _ _ => ![0, 0]
  original := fun _ _ => 7
  covered := fun _ _ => 0
  coverage := by intro i j; norm_num
  original_cell := by intro i; fin_cases i; norm_num [FreeSurfaceObservationShutter.weights,
    ObservationShutter.originalWord, ObservationHistory.cellAt, zeroCoverageShutter, Array.set, Array.repeat]
  covered_cell := by intro i; fin_cases i; norm_num [FreeSurfaceObservationShutter.weights,
    ObservationShutter.coveredWord, ObservationHistory.cellAt, zeroCoverageShutter, Array.set, Array.repeat]
  inside := by intro i j; exact ⟨le_rfl, le_add_of_nonneg_right (by norm_num [step])⟩

def unitVector : SlopeVector := WithLp.toLp 2 ![1, 0]

theorem unit_vector_norm : ‖unitVector‖ = 1 := by
  have square : ‖unitVector‖ ^ 2 = 1 := by
    rw [EvolutionBounds.norm_sq]
    norm_num [unitVector]
  nlinarith [norm_nonneg unitVector]

theorem zero_coverage_keeps_original_target :
    retainedE1 (zeroSample 0) (fun _ _ => unitVector) (fun _ _ => 0) = 0 ∧
    retainedE2 (zeroSample 0) (fun _ _ => unitVector) (fun _ _ => 0) = 0 ∧
    zeroFilledE1 (zeroSample 0) (fun _ _ => unitVector) (fun _ _ => 0) = 1 ∧
    zeroFilledE2 (zeroSample 0) (fun _ _ => unitVector) (fun _ _ => 0) = 1 := by
  have mass := finite_samples_mass zeroCoverageMass zeroCoverageShutter zero_coverage_shutter_actual (by rfl) (zeroSample 0)
  simp only [retainedE1, retainedE2, zeroFilledE1, zeroFilledE2, sub_zero, unit_vector_norm,
    one_pow, mul_one, Finset.sum_add_distrib, mass.2.1, mass.2.2]
  norm_num [zeroCoverageShutter]

theorem physical_vector_discrepancy_once :
    FiniteErrorBounds (oneSample 0) (fun _ _ => unitVector) (fun _ _ => 0) (0 + 1) (0 + 1) ∧
    retainedE2 (oneSample 0) (fun _ _ => unitVector) (fun _ _ => 0) = (3 : ℝ) / 7 ∧
    zeroFilledE2 (oneSample 0) (fun _ _ => unitVector) (fun _ _ => 0) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · apply physical_finite_errors singleMass singleShutter single_shutter_actual (by rfl) (oneSample 0)
      (fun _ _ => unitVector) (fun _ _ => 0) (fun _ _ => 0) 0 0 1
      (by norm_num) (by norm_num) (by norm_num)
    · intro i j; simp only [sub_self, norm_zero, le_refl]
    · intro i j; simp only [norm_zero, le_refl]
    · intro i j; simp only [sub_zero, unit_vector_norm, le_refl]
  · have mass := finite_samples_mass singleMass singleShutter single_shutter_actual (by rfl) (oneSample 0)
    simp only [retainedE2, sub_zero, unit_vector_norm, one_pow, mul_one, mass.2.1]
    rfl
  · have mass := finite_samples_mass singleMass singleShutter single_shutter_actual (by rfl) (oneSample 0)
    simp only [zeroFilledE2, sub_zero, unit_vector_norm, one_pow, mul_one, Finset.sum_add_distrib, mass.2.1, mass.2.2]
    norm_num [singleShutter]

def twoSamples : FiniteSamples 1 singleShutter 0 where
  nodes := fun _ => 2
  time := fun _ _ => 0
  hit := fun _ j => if j = 0 then ![0, 0] else ![Real.pi, 0]
  original := fun _ _ => 7 / 2
  covered := fun _ _ => 3 / 2
  coverage := by intro i j; norm_num
  original_cell := by intro i; fin_cases i; norm_num [FreeSurfaceObservationShutter.weights,
    ObservationShutter.originalWord, ObservationHistory.cellAt, singleShutter, Array.set, Array.repeat, Fin.sum_univ_two]
  covered_cell := by intro i; fin_cases i; norm_num [FreeSurfaceObservationShutter.weights,
    ObservationShutter.coveredWord, ObservationHistory.cellAt, singleShutter, Array.set, Array.repeat, Fin.sum_univ_two]
  inside := by intro i j; fin_cases i; constructor <;> norm_num [cellStart, step]

def sinePhase : PhaseVector := WithLp.toLp 2 ![0, 1]
def oppositeSlopes : SampleField twoSamples := fun i j => gradient primaryWavevector sinePhase (twoSamples.hit i j)

/-- Signed scalar cancellation leaves strictly positive common-hit strong error. -/
theorem signed_cancellation_is_not_strong_null :
    (∑ i, ∑ j, (twoSamples.covered i j) • oppositeSlopes i j) = 0 ∧
    retainedE2 twoSamples oppositeSlopes (fun _ _ => 0) = (6 : ℝ) / 7 := by
  constructor
  · change (∑ _i : Fin 1, ∑ j : Fin 2, ((3 : ℝ) / 2) •
      gradient primaryWavevector sinePhase (if j = 0 then ![0, 0] else ![Real.pi, 0])) = 0
    apply PiLp.ext
    intro j
    fin_cases j <;>
      simp [sinePhase, gradient, FreeSurfaceHorizontalRealization.slope,
        directionFactor, angle, primaryWavevector, Fin.sum_univ_two]
  · change (∑ _i : Fin 1, ∑ j : Fin 2, ((3 : ℝ) / 2) *
      ‖gradient primaryWavevector sinePhase (if j = 0 then ![0, 0] else ![Real.pi, 0]) - 0‖ ^ 2) / 7 = 6 / 7
    simp [sinePhase, gradient, FreeSurfaceHorizontalRealization.slope,
      directionFactor, angle, primaryWavevector, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end
end Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions
