import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.ControlsCell
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Path
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.ControlsWords

/-! The flat reference is an admitted Backward Euler receipt. The perturbed
solve uses its operator, clock and wind, with separate exact state coefficients. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Controls

open NavierFreeSurfaceResponseSource free_surface.response
open Navier.FreeSurfaceResponse ResidualWords
open Navier.FreeSurfaceResponseSource
open Navier.FreeSurfaceResponseDetail (Sector)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry entry_repeat)
open GraphWindImpulse.Controls (unitParameters)
open Navier.Semantics
open Continuation
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

noncomputable section

private def zeroWord : F64 := ⟨0#u64⟩
private def oneWord : F64 := ⟨0x3ff0000000000000#u64⟩
private def minusEight : F64 := ⟨0xc020000000000000#u64⟩
private def minusTwenty : F64 := ⟨0xc034000000000000#u64⟩

private theorem rational_zero : rationalWord zeroWord.bits.val = 0 := by decide +kernel
private theorem rational_one : rationalWord oneWord.bits.val = 1 := by decide +kernel
private theorem rational_eight : rationalWord minusEight.bits.val = -8 := by decide +kernel
private theorem rational_twenty : rationalWord minusTwenty.bits.val = -20 := by decide +kernel

private def zeroPhase : Array F64 2#usize := Array.repeat 2#usize zeroWord
private def cosinePhase (w : F64) : Array F64 2#usize := Array.make 2#usize [w, zeroWord]
private def zeroProfile : Array (Array F64 2#usize) 8#usize := Array.repeat 8#usize zeroPhase

private def transverseProfile : Array (Array F64 2#usize) 8#usize :=
  Array.make 8#usize [cosinePhase minusEight, cosinePhase minusTwenty, zeroPhase, zeroPhase,
    zeroPhase, zeroPhase, zeroPhase, zeroPhase]

private def zeroMode : ModeCoefficients := ⟨zeroProfile, zeroProfile, zeroPhase⟩
private def transverseMode : ModeCoefficients := ⟨zeroProfile, transverseProfile, zeroPhase⟩
private def initialModes : Array ModeCoefficients 3#usize :=
  Array.make 3#usize [transverseMode, zeroMode, zeroMode]
private def zeroModes : Array ModeCoefficients 3#usize := Array.repeat 3#usize zeroMode

private def noTraction : Traction := ⟨zeroPhase, Array.repeat 2#usize zeroPhase⟩
private def shearTraction : Traction := ⟨zeroPhase, Array.make 2#usize [zeroPhase, cosinePhase oneWord]⟩
private def loads : Array Traction 3#usize := Array.make 3#usize [shearTraction, noTraction, noTraction]

/-- Receipt-form input for the physical row proof. The inherited matrices and
diagnostics do not enter any row or load operand of the control. -/
def receipt : Receipt :=
  let base := TrueArea.Controls.stationaryReceipt .BackwardEuler
  { base with operator := { base.operator with order := ⟨2#usize, 2#usize⟩ }
              source := initialModes
              stages := Array.repeat 2#usize zeroModes
              start_load := loads
              end_load := loads }

private theorem initial_mode (m : Fin 3) :
    entry initialModes m = if m = 0 then transverseMode else zeroMode := by
  fin_cases m <;> rfl

private theorem traction_mode (m : Fin 3) :
    entry loads m = if m = 0 then shearTraction else noTraction := by fin_cases m <;> rfl

private theorem phase_word (w : F64) (ph : Fin 2) :
    entry (cosinePhase w) ph = if ph = 0 then w else zeroWord := by fin_cases ph <;> rfl

private theorem transverse_profile (i : Fin 8) :
    entry transverseProfile i = if i = 0 then cosinePhase minusEight
      else if i = 1 then cosinePhase minusTwenty else zeroPhase := by fin_cases i <;> rfl

private theorem shear_profile (i : Fin 2) :
    entry shearTraction.shear i = if i = 1 then cosinePhase oneWord else zeroPhase := by
  fin_cases i <;> rfl

private theorem finite_word (w : F64)
    (h : w.bits.val % 2 ^ 63 < BinaryEncoding.Format.binary64.infinity) : Meaning.FiniteWord w := by
  unfold Meaning.FiniteWord
  rw [BinaryEncoding.decode, if_pos h]
  exact ⟨_, rfl⟩

private theorem finite_zero : Meaning.FiniteWord zeroWord := finite_word _ (by decide +kernel)
private theorem finite_one : Meaning.FiniteWord oneWord := finite_word _ (by decide +kernel)
private theorem finite_eight : Meaning.FiniteWord minusEight := finite_word _ (by decide +kernel)
private theorem finite_twenty : Meaning.FiniteWord minusTwenty := finite_word _ (by decide +kernel)

private theorem finite_phase (w : F64) (hw : Meaning.FiniteWord w) (ph : Fin 2) :
    Meaning.FiniteWord (entry (cosinePhase w) ph) := by
  rw [phase_word]
  split_ifs
  · exact hw
  · exact finite_zero

private theorem zeroMode_finite : Meaning.FiniteMode zeroMode := by
  constructor
  · intro i ph
    change Meaning.FiniteWord (entry (entry zeroProfile i) ph) ∧
      Meaning.FiniteWord (entry (entry zeroProfile i) ph)
    simp [zeroProfile, zeroPhase, finite_zero]
  · intro ph
    change Meaning.FiniteWord (entry zeroPhase ph)
    simpa only [zeroPhase, entry_repeat] using finite_zero

private theorem transverseMode_finite : Meaning.FiniteMode transverseMode := by
  constructor
  · intro i ph
    change Meaning.FiniteWord (entry (entry zeroProfile i) ph) ∧
      Meaning.FiniteWord (entry (entry transverseProfile i) ph)
    refine ⟨by simpa only [zeroProfile, zeroPhase, entry_repeat] using finite_zero, ?_⟩
    rw [transverse_profile]
    split_ifs
    · exact finite_phase _ finite_eight _
    · exact finite_phase _ finite_twenty _
    · simpa only [zeroPhase, entry_repeat] using finite_zero
  · exact zeroMode_finite.2

private theorem loads_finite (m : Fin 3) : Meaning.FiniteLoad (entry loads m) := by
  rw [traction_mode]
  split_ifs
  · constructor
    · intro ph
      change Meaning.FiniteWord (entry zeroPhase ph)
      simpa only [zeroPhase, entry_repeat] using finite_zero
    · intro axis ph
      change Meaning.FiniteWord (entry (entry shearTraction.shear axis) ph)
      rw [shear_profile]
      split_ifs
      · exact finite_phase _ finite_one _
      · simpa only [zeroPhase, entry_repeat] using finite_zero
  · constructor
    · intro ph
      change Meaning.FiniteWord (entry zeroPhase ph)
      simpa only [zeroPhase, entry_repeat] using finite_zero
    · intro axis ph
      change Meaning.FiniteWord (entry (entry (Array.repeat 2#usize zeroPhase) axis) ph)
      simpa only [zeroPhase, entry_repeat] using finite_zero

theorem receipt_domain : Meaning.Domain receipt where
  parameters := Meaning.Domain.parameters (self := TrueArea.Controls.stationaryReceipt .BackwardEuler)
    (TrueArea.Controls.stationaryReceipt_domain .BackwardEuler)
  poloidal_lower := by decide
  poloidal_upper := by decide
  transverse_lower := by decide
  transverse_upper := by decide
  duration := Meaning.Domain.duration (self := TrueArea.Controls.stationaryReceipt .BackwardEuler)
    (TrueArea.Controls.stationaryReceipt_domain .BackwardEuler)
  source := by
    intro m
    change Meaning.FiniteMode (entry initialModes m)
    rw [initial_mode]
    split_ifs
    · exact transverseMode_finite
    · exact zeroMode_finite
  stages := by
    intro j m
    change Meaning.FiniteMode (entry (entry (Array.repeat 2#usize zeroModes) j) m)
    simpa only [zeroModes, entry_repeat] using zeroMode_finite
  firstLoad := loads_finite
  lastLoad := loads_finite
  start := Meaning.Domain.start (self := TrueArea.Controls.stationaryReceipt .BackwardEuler)
    (TrueArea.Controls.stationaryReceipt_domain .BackwardEuler)
  stageClocks := Meaning.Domain.stageClocks (self := TrueArea.Controls.stationaryReceipt .BackwardEuler)
    (TrueArea.Controls.stationaryReceipt_domain .BackwardEuler)

def trajectory : Trajectory :=
  ⟨receipt, Meaning.Domain.parameters (self := receipt) receipt_domain,
    Meaning.Domain.duration (self := receipt) receipt_domain⟩

theorem parameters_eq : trajectory.parametersQ = unitParameters :=
  TrueArea.Controls.stationary_parameters .BackwardEuler

theorem duration_eq : trajectory.duration = 1 :=
  TrueArea.Controls.stationary_duration .BackwardEuler

private theorem source_load (m : Fin 3) : sourceTraction (entry loads m) = wind m := by
  apply TractionQ.ext
  · funext ph
    rw [traction_mode]
    by_cases hm : m = 0 <;>
      simp [hm, sourceTraction, shearTraction, noTraction, zeroPhase, rational_zero, wind]
  · funext axis ph
    rw [traction_mode]
    by_cases hm : m = 0 <;> by_cases ha : axis = 1 <;> by_cases hp : ph = 0 <;>
      simp [hm, ha, hp, sourceTraction, noTraction, shear_profile, phase_word, zeroPhase, rational_zero,
        rational_one, wind]

theorem trajectory_load (m : Fin 3) :
    trajectory.startLoad m = wind m ∧ trajectory.endLoad m = wind m :=
  ⟨source_load m, source_load m⟩

theorem wind_eq : sourceWindCell receipt trajectory.admitted = crossedCell := by
  have windWord : (fun m => sourceTraction (entry loads m)) = wind := funext source_load
  have order : receiptOrder receipt = crossedCell.order := by
    funext s
    cases s <;> rfl
  change WindCell.mk trajectory.parametersQ (receiptOrder receipt) responseBand.frequency
    trajectory.duration .BackwardEuler
    (fun m => sourceTraction (entry loads m)) (fun m => sourceTraction (entry loads m)) = _
  rw [parameters_eq, duration_eq, order]
  exact congrArg (fun f => WindCell.mk unitParameters crossedCell.order responseBand.frequency
    1 .BackwardEuler f f) windWord

theorem source_state : wordState receipt.source = flatOld := by
  apply StageState.ext
  · funext s m ph i
    cases s
    · by_cases hm : m = 0 <;>
        simp [wordState, receipt, initial_mode, hm, flatOld, zeroMode, transverseMode,
          zeroProfile, zeroPhase, rational_zero]
    · by_cases hm : m = 0 <;> fin_cases i <;> fin_cases ph <;>
        simp [wordState, receipt, initial_mode, hm, flatOld, zeroMode, transverseMode,
          zeroProfile, zeroPhase, transverse_profile, phase_word, rational_zero, rational_eight, rational_twenty]
  · funext m ph
    by_cases hm : m = 0 <;>
      simp [wordState, receipt, initial_mode, hm, flatOld, zeroMode, transverseMode, zeroPhase, rational_zero]

theorem stored_stage (j : Fin 2) : wordState (entry receipt.stages j) = endState 0 := by
  change wordState (entry (Array.repeat 2#usize zeroModes) j) = endState 0
  rw [entry_repeat]
  apply StageState.ext
  · funext s m ph i
    cases s <;> simp [wordState, zeroModes, zeroMode, zeroProfile, zeroPhase, endState, rational_zero]
  · funext m ph
    simp [wordState, zeroModes, zeroMode, zeroPhase, endState, rational_zero]

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Controls
