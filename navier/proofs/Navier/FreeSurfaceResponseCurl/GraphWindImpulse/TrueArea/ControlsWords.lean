import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.ControlsStationary
import Navier.FreeSurfaceResponseCurl.Continuation.Source
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Trajectory

/-! An admitted receipt-form fixture for the stationary graph. The row proof
uses its physical fields and the original finite equations. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Controls

open NavierFreeSurfaceResponseSource free_surface.response
open Navier.FreeSurfaceResponse ResidualWords
open Navier.FreeSurfaceResponseSource
open Navier.FreeSurfaceResponseResidualSource
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry entry_repeat)
open Navier.Semantics
open GraphWindImpulse.Controls (flatCell unitParameters)
open Continuation

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

noncomputable section

private def zeroWord : F64 := ⟨0#u64⟩
private def oneWord : F64 := ⟨0x3ff0000000000000#u64⟩
private def eighthWord : F64 := ⟨0x3fc0000000000000#u64⟩
private def quarterWord : F64 := ⟨0x3fd0000000000000#u64⟩
private def sixteenthWord : F64 := ⟨0x3fb0000000000000#u64⟩
private def radauFirstWord : F64 := ⟨0x3f95555555555555#u64⟩

private theorem rational_zero : rationalWord zeroWord.bits.val = 0 := by decide +kernel
private theorem rational_one : rationalWord oneWord.bits.val = 1 := by decide +kernel
private theorem rational_eighth : rationalWord eighthWord.bits.val = 1 / 8 := by decide +kernel
private theorem rational_quarter : rationalWord quarterWord.bits.val = 1 / 4 := by decide +kernel
private theorem rational_sixteenth : rationalWord sixteenthWord.bits.val = 1 / 16 := by decide +kernel

private def zeroPhase : Array F64 2#usize := Array.repeat 2#usize zeroWord
private def zeroProfile : Array (Array F64 2#usize) 8#usize := Array.repeat 8#usize zeroPhase
private def modesAt (height : F64) : ModeCoefficients :=
  ⟨zeroProfile, zeroProfile, Array.make 2#usize [height, zeroWord]⟩
private def loadAt (normal : F64) : Traction :=
  ⟨Array.make 2#usize [normal, zeroWord], Array.repeat 2#usize zeroPhase⟩
private def modes : Array ModeCoefficients 3#usize :=
  Array.make 3#usize [modesAt eighthWord, modesAt zeroWord, modesAt zeroWord]
private def loads : Array Traction 3#usize :=
  Array.make 3#usize [loadAt quarterWord, loadAt zeroWord, loadAt zeroWord]

private def durationWord : Method → F64
  | .BackwardEuler => oneWord
  | .RadauIIA => sixteenthWord

private def stageClocks : Method → Array F64 2#usize
  | .BackwardEuler => Array.make 2#usize [oneWord, zeroWord]
  | .RadauIIA => Array.make 2#usize [radauFirstWord, sixteenthWord]

private def unusedMatrices : operator.ModeMatrices :=
  let zeroMatrix := Array.repeat 8#usize (Array.repeat 8#usize zeroWord)
  ⟨zeroMatrix, zeroMatrix, zeroMatrix, zeroMatrix, zeroPhase, zeroWord, zeroWord⟩

private def unusedDiagnostics : measure.Diagnostics :=
  let energy : measure.Energy := ⟨zeroWord, zeroWord⟩
  let work : measure.Work := ⟨zeroWord, zeroWord, zeroWord, zeroWord, zeroWord, zeroWord,
    zeroWord, zeroWord, zeroWord, zeroWord, zeroWord⟩
  let stage : measure.StageDiagnostics := ⟨Array.repeat 3#usize (modesAt zeroWord), zeroWord⟩
  ⟨energy, energy, Array.repeat 2#usize stage, zeroWord, work, work, Array.repeat 2#usize true⟩

/-- All inputs used by the physical row and trajectory proofs are dyadic.
Matrices and diagnostics are unused by these proofs. -/
def stationaryReceipt (method : Method) : Receipt where
  operator := ⟨⟨Array.repeat 6#usize oneWord.bits⟩, ⟨2#usize, 1#usize⟩, Array.repeat 3#usize unusedMatrices⟩
  source := modes
  stages := Array.repeat 2#usize modes
  start := zeroWord
  duration := durationWord method
  stage_times := stageClocks method
  method := method
  start_load := loads
  end_load := loads
  diagnostics := unusedDiagnostics

private theorem modeAt_eq (m : Fin 3) :
    entry modes m = modesAt (if m = 0 then eighthWord else zeroWord) := by fin_cases m <;> rfl

private theorem loadAt_eq (m : Fin 3) :
    entry loads m = loadAt (if m = 0 then quarterWord else zeroWord) := by fin_cases m <;> rfl

private theorem phaseAt_eq (v : F64) (ph : Fin 2) :
    entry (Array.make 2#usize [v, zeroWord]) ph = if ph = 0 then v else zeroWord := by fin_cases ph <;> rfl

private theorem admitted (method : Method) :
    Admission.AdmittedPrefix (stationaryReceipt method).operator.«parameters».bits 6 := by
  intro i _ h
  change PositiveWord (entry (Array.repeat 6#usize oneWord.bits) ⟨i, h⟩).val
  rw [entry_repeat]
  unfold PositiveWord
  decide +kernel

private theorem duration_positive (method : Method) : PositiveWord (stationaryReceipt method).duration.bits.val := by
  cases method <;> unfold PositiveWord <;> decide +kernel

private theorem finite_of_magnitude (w : F64)
    (h : w.bits.val % 2 ^ 63 < BinaryEncoding.Format.binary64.infinity) : Meaning.FiniteWord w := by
  unfold Meaning.FiniteWord
  rw [BinaryEncoding.decode, if_pos h]
  exact ⟨_, rfl⟩

private theorem finite_zero : Meaning.FiniteWord zeroWord := finite_of_magnitude _ (by decide +kernel)

private theorem modes_finite (m : Fin 3) : Meaning.FiniteMode (entry modes m) := by
  rw [modeAt_eq]
  constructor
  · intro i ph
    change Meaning.FiniteWord (entry (entry zeroProfile i) ph) ∧ Meaning.FiniteWord (entry (entry zeroProfile i) ph)
    simp [zeroProfile, zeroPhase, finite_zero]
  · intro ph
    change Meaning.FiniteWord (entry (Array.make 2#usize [_, zeroWord]) ph)
    rw [phaseAt_eq]
    split_ifs
    · exact finite_of_magnitude _ (by decide +kernel)
    all_goals exact finite_zero

private theorem loads_finite (m : Fin 3) : Meaning.FiniteLoad (entry loads m) := by
  rw [loadAt_eq]
  constructor
  · intro ph
    change Meaning.FiniteWord (entry (Array.make 2#usize [_, zeroWord]) ph)
    rw [phaseAt_eq]
    split_ifs
    · exact finite_of_magnitude _ (by decide +kernel)
    all_goals exact finite_zero
  · intro j ph
    change Meaning.FiniteWord (entry (entry (Array.repeat 2#usize zeroPhase) j) ph)
    simp [zeroPhase, finite_zero]

theorem stationaryReceipt_domain (method : Method) : Meaning.Domain (stationaryReceipt method) where
  parameters := admitted method
  poloidal_lower := by change 2 ≤ 2; decide
  poloidal_upper := by change 2 ≤ 8; decide
  transverse_lower := by change 1 ≤ 1; decide
  transverse_upper := by change 1 ≤ 8; decide
  duration := duration_positive method
  source := modes_finite
  stages := by
    intro j m
    change Meaning.FiniteMode (entry (entry (Array.repeat 2#usize modes) j) m)
    rw [entry_repeat]
    exact modes_finite _
  firstLoad := loads_finite
  lastLoad := loads_finite
  start := finite_zero
  stageClocks := by
    intro j
    cases method <;> fin_cases j <;> exact finite_of_magnitude _ (by decide +kernel)

def stationaryTrajectory (method : Method) : Trajectory :=
  ⟨stationaryReceipt method, admitted method, duration_positive method⟩

theorem stationary_parameters (method : Method) :
    (stationaryTrajectory method).parametersQ = unitParameters := by
  change rationalParameters (Admission.originalWords (Array.repeat 6#usize oneWord.bits) (admitted method)) = _
  unfold rationalParameters unitParameters
  simp only [Admission.originalWords]
  have entry_eq (i : Fin 6) : Capture.arrayAt (Array.repeat 6#usize oneWord.bits) i = oneWord.bits :=
    entry_repeat _ _ _
  simp only [entry_eq, rational_one]

theorem stationary_duration (method : Method) :
    (stationaryTrajectory method).duration = (stationaryCell method (1 / 8)).duration := by
  change rationalWord (durationWord method).bits.val = _
  cases method <;> simp [durationWord, rational_one, rational_sixteenth, stationaryCell, flatCell]

private theorem stored_state :
    wordState modes = stationaryState (1 / 8) := by
  apply StageState.ext
  · funext s m ph i
    cases s <;> simp [wordState, modeAt_eq, modesAt, zeroProfile, zeroPhase, rational_zero, stationaryState]
  · funext m ph
    by_cases hm : m = 0 <;> by_cases hp : ph = 0 <;>
      simp [wordState, modeAt_eq, modesAt, phaseAt_eq, stationaryState, hm, hp, rational_eighth, rational_zero]

private theorem stored_load (m : Fin 3) :
    sourceTraction (entry loads m) = stationaryTraction (1 / 8) m := by
  apply TractionQ.ext
  · funext ph
    fin_cases m <;> fin_cases ph <;>
      norm_num [sourceTraction, loadAt_eq, loadAt, phaseAt_eq, rational_zero, rational_quarter,
        stationaryTraction, stationaryState, unitParameters, ResidualPolynomial.RationalParameters.restoring,
        ResidualPolynomial.RationalParameters.lambda, catalogue_words]
  · funext ax ph
    simp [sourceTraction, loadAt_eq, loadAt, zeroPhase, rational_zero, stationaryTraction]

private theorem sourceWind_eq (method : Method) :
    sourceWindCell (stationaryReceipt method) (admitted method) = stationaryCell method (1 / 8) := by
  have load : (fun m => sourceTraction (entry loads m)) = stationaryTraction (1 / 8) := funext stored_load
  change WindCell.mk (stationaryTrajectory method).parametersQ _ responseBand.frequency
    (stationaryTrajectory method).duration _ _ _ = _
  rw [stationary_parameters, stationary_duration]
  calc
    _ = WindCell.mk unitParameters (receiptOrder (stationaryReceipt method)) responseBand.frequency
        (stationaryCell method (1 / 8)).duration method (stationaryTraction (1 / 8)) (stationaryTraction (1 / 8)) :=
      congrArg (fun f => WindCell.mk unitParameters (receiptOrder (stationaryReceipt method))
        responseBand.frequency (stationaryCell method (1 / 8)).duration method f f) load
    _ = _ := by cases method <;> rfl

theorem stationary_original_rows (method : Method) (m : Fin 3) (j : Fin 2) (r : Fin 17) (ph : Fin 2)
    (time : j.val < Capture.stageCount method) (row : (stationaryCell method (1 / 8)).ActiveRow r) :
    originalStageRow (stationaryReceipt method) (stationaryReceipt_domain method)
      (Meaning.old (stationaryReceipt method))
      (fun i mode => Meaning.stages (stationaryReceipt method) mode i) m j r ph = 0 := by
  have base : Meaning.old (stationaryReceipt method) = (stationaryState (1 / 8)).coefficients := by
    funext n
    rw [← stored_state]
    exact (wordState_denotes modes n).symm
  have stages : (fun i mode => Meaning.stages (stationaryReceipt method) mode i) =
      fun _ => (stationaryState (1 / 8)).coefficients := by
    funext i n
    change Data.originalCoefficients (entry (entry (Array.repeat 2#usize modes) i) n) = _
    rw [entry_repeat, ← stored_state]
    exact (wordState_denotes modes n).symm
  rw [← sourceStageRow_denotes, base, stages]
  change (sourceWindCell (stationaryReceipt method) (admitted method)).physicalStageRow _ _ m j r ph = 0
  rw [sourceWind_eq]
  exact (stationaryCell method (1 / 8)).fitted_physical_rows _ _ (stationary_fits method _) m j r ph time row

private theorem candidate_eq (method : Method) (m j : Fin 3) :
    ReconstructionSelections.candidate (stationaryReceipt method) m j = entry modes m := by
  unfold ReconstructionSelections.candidate
  split_ifs
  · rfl
  · change entry (entry (Array.repeat 2#usize modes) _) m = _
    rw [entry_repeat]

private theorem wordQ_eq (method : Method) (m : Fin 3) (ph : Fin 2) (b : Fin 3) (i : Fin 8)
    (j : Fin 3) :
    PhysicalCoefficients.wordQ (stationaryReceipt method) m ph b i j =
      if b = 2 then (stationaryState (1 / 8)).height m ph else 0 := by
  rw [PhysicalCoefficients.wordQ, ReconstructionAssembly.originalWord, candidate_eq, modeAt_eq]
  fin_cases b
  · change rationalWord (entry (entry zeroProfile i) ph).bits.val = 0
    simp [zeroProfile, zeroPhase, rational_zero]
  · change rationalWord (entry (entry zeroProfile i) ph).bits.val = 0
    simp [zeroProfile, zeroPhase, rational_zero]
  · change rationalWord (entry (Array.make 2#usize [_, zeroWord]) ph).bits.val =
      (stationaryState (1 / 8)).height m ph
    rw [phaseAt_eq]
    by_cases hm : m = 0 <;> by_cases hp : ph = 0 <;>
      simp [hm, hp, stationaryState, rational_eighth, rational_zero]

private theorem amplitude_eq (method : Method) (m : Fin 3) (ph : Fin 2) (b : Fin 3) (i : Fin 8)
    (j : Fin 3) :
    PhysicalCoefficients.amplitude (stationaryReceipt method) m ph b i j =
      if j = 0 then (if b = 2 then (stationaryState (1 / 8)).height m ph else 0) else 0 := by
  unfold PhysicalCoefficients.amplitude
  cases method
  · change (∑ k, ReconstructionSelections.weight .BackwardEuler j k *
        PhysicalCoefficients.wordQ (stationaryReceipt .BackwardEuler) m ph b i k) = _
    rw [ReconstructionSelectionsContact.euler_action, wordQ_eq, wordQ_eq]
    fin_cases j <;> simp [ResidualMoments.eulerCoefficients]
  · change (∑ k, ReconstructionSelections.weight .RadauIIA j k *
        PhysicalCoefficients.wordQ (stationaryReceipt .RadauIIA) m ph b i k) = _
    rw [ReconstructionSelectionsContact.radau_action, wordQ_eq, wordQ_eq, wordQ_eq]
    by_cases hb : b = 2 <;> fin_cases j <;>
      norm_num [TemporalTable.radauCoefficients, Matrix.cons_val_two, hb] <;> ring

theorem stationary_heightCoefficient (method : Method) (m : Fin 3) (ph : Fin 2) (j : Fin 3) :
    (stationaryTrajectory method).heightCoefficient m ph j =
      if j = 0 then (stationaryState (1 / 8)).height m ph else 0 := by
  unfold Trajectory.heightCoefficient stationaryTrajectory
  simp only [amplitude_eq, if_true]

theorem stationary_velocityCoefficient (method : Method) (s : Navier.FreeSurfaceResponseDetail.Sector)
    (m : Fin 3) (ph : Fin 2) (i : Fin 8) (j : Fin 3) :
    (stationaryTrajectory method).velocityCoefficient s m ph i j = 0 := by
  unfold Trajectory.velocityCoefficient stationaryTrajectory
  cases s <;> simp [amplitude_eq, Trajectory.component]

theorem stationary_loadCoefficient (method : Method) (m a : Fin 3) (ph : Fin 2) (j : Fin 2) :
    (stationaryTrajectory method).loadCoefficient m a ph j =
      if j = 0 then Trajectory.cartesianPhase (stationaryTraction (1 / 8) m) a ph else 0 := by
  unfold Trajectory.loadCoefficient
  change (if j = 0 then Trajectory.cartesianPhase (sourceTraction (entry loads m)) a ph
    else Trajectory.cartesianPhase (sourceTraction (entry loads m)) a ph -
      Trajectory.cartesianPhase (sourceTraction (entry loads m)) a ph) = _
  simp only [stored_load, sub_self]

@[simp] theorem stationary_startSeconds (method : Method) :
    wordValue (stationaryReceipt method).start.bits.val = 0 := by
  change wordValue zeroWord.bits.val = _
  rw [← rationalWord_cast, rational_zero, Rat.cast_zero]

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Controls
