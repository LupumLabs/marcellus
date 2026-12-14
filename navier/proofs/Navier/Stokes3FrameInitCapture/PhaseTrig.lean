import Navier.Stokes3FrameInitCapture.PhaseNormalization
import Navier.Stokes3FrameInitCapture.PhaseEvaluationContact
import Navier.Stokes3FrameInitCapture.PhaseGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Actual normalized phase rows at the physical angle, with the winding debt. -/

open Aeneas Aeneas.Std Result
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

namespace Navier.Stokes3FrameInitCapture.PhaseTrig

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Output := Array PhaseNormalization.Words 2#usize

def Bounds (out : Output) (theta : ℝ) : Prop :=
  PhaseNormalization.Contains (PhaseTurn.coordinateTwo out 0) (Real.cos theta) ∧
    PhaseNormalization.Contains (PhaseTurn.coordinateTwo out 1) (Real.sin theta) ∧
    ∀ i : Fin 2, PhaseNormalization.Bounded (PhaseTurn.coordinateTwo out i)

def WindingClose (word : U64) (theta : ℝ) : Prop :=
  ∃ winding : Int, 0 ≤ theta - 2 * Real.pi * winding - PhaseEvaluationContact.wordAngle word ∧
    theta - 2 * Real.pi * winding - PhaseEvaluationContact.wordAngle word < 16 * Real.pi / 2^64

theorem winding_trig_pad (word : U64) (theta : ℝ) (close : WindingClose word theta) :
    |Real.cos theta - Real.cos (PhaseEvaluationContact.wordAngle word)| ≤ 1 / (PhaseNormalization.scale : ℝ) ∧
      |Real.sin theta - Real.sin (PhaseEvaluationContact.wordAngle word)| ≤ 1 / (PhaseNormalization.scale : ℝ) := by
  obtain ⟨winding, nonnegative, upper⟩ := close
  let shifted := theta - 2 * Real.pi * winding
  have cosine : Real.cos shifted = Real.cos theta := by
    have periodic := Real.cos_add_int_mul_two_pi shifted winding
    have angle : shifted + winding * (2 * Real.pi) = theta := by dsimp [shifted]; ring
    rw [angle] at periodic
    exact periodic.symm
  have sine : Real.sin shifted = Real.sin theta := by
    have periodic := Real.sin_add_int_mul_two_pi shifted winding
    have angle : shifted + winding * (2 * Real.pi) = theta := by dsimp [shifted]; ring
    rw [angle] at periodic
    exact periodic.symm
  have angleError : |shifted - PhaseEvaluationContact.wordAngle word| < 16 * Real.pi / 2^64 := by
    rw [abs_of_nonneg nonnegative]
    exact upper
  have budget : 16 * Real.pi / 2^64 < 1 / (PhaseNormalization.scale : ℝ) := by
    norm_num [PhaseNormalization.scale]
    linarith [Real.pi_lt_four]
  constructor
  · rw [← cosine]
    exact ((Real.abs_cos_sub_cos_le _ _).trans_lt (angleError.trans budget)).le
  · rw [← sine]
    exact ((Real.abs_sin_sub_sin_le _ _).trans_lt (angleError.trans budget)).le

theorem phase_of_encloses (word : U64) (theta : ℝ) (close : WindingClose word theta) :
    ∃ out, row.phase_of word = ok out ∧ Bounds out theta := by
  obtain ⟨pair, evaluated, sequence, cosine, sine⟩ := PhaseEvaluationContact.phase_of_inputs word
  obtain ⟨cosinePad, sinePad⟩ := winding_trig_pad word theta close
  obtain ⟨c, cosineCall, cosineContains, cosineBounded⟩ := PhaseNormalization.normalized_encloses pair.cosine
    (Real.cos (PhaseEvaluationContact.wordAngle word)) (Real.cos theta)
    (by simpa only [PhaseNormalization.scale, Int.cast_pow, Int.cast_ofNat] using cosine.1)
    (by simpa only [PhaseNormalization.scale, Int.cast_pow, Int.cast_ofNat] using cosine.2)
    (Real.abs_cos_le_one _) cosinePad
  obtain ⟨s, sineCall, sineContains, sineBounded⟩ := PhaseNormalization.normalized_encloses pair.sine
    (Real.sin (PhaseEvaluationContact.wordAngle word)) (Real.sin theta)
    (by simpa only [PhaseNormalization.scale, Int.cast_pow, Int.cast_ofNat] using sine.1)
    (by simpa only [PhaseNormalization.scale, Int.cast_pow, Int.cast_ofNat] using sine.2)
    (Real.abs_sin_le_one _) sinePad
  refine ⟨Array.make 2#usize [c, s], ?_, cosineContains, sineContains, ?_⟩
  · rw [sequence, cosineCall, bind_tc_ok, sineCall, bind_tc_ok]
  · intro i
    fin_cases i
    · exact cosineBounded
    · exact sineBounded

theorem phase_of_successful (word : U64) (out : Output) (theta : ℝ)
    (close : WindingClose word theta) (called : row.phase_of word = ok out) : Bounds out theta := by
  obtain ⟨actual, actualCall, meaning⟩ := phase_of_encloses word theta close
  have same : actual = out := Result.ok.inj (actualCall.symm.trans called)
  simpa only [same] using meaning

theorem word_close (word : U64) : WindingClose word (PhaseEvaluationContact.wordAngle word) := by
  refine ⟨0, ?_, ?_⟩
  · simp only [Int.cast_zero, mul_zero, sub_zero, sub_self, le_refl]
  · simp only [Int.cast_zero, mul_zero, sub_zero, sub_self]
    positivity

theorem phase_of_word_encloses (word : U64) : ∃ out,
    row.phase_of word = ok out ∧ Bounds out (PhaseEvaluationContact.wordAngle word) :=
  phase_of_encloses word _ (word_close word)

theorem word_angle_eq (word : U64) :
    PhaseEvaluationContact.wordAngle word = 2 * Real.pi * (PhaseWord.represented word : ℝ) := by
  unfold PhaseEvaluationContact.wordAngle PhaseWord.represented
  push_cast
  rfl

theorem physical_close (lengths : Frequency.Lengths) (scales : PhaseFrequency.Frequencies) (period : I64)
    (m : PhaseFrequency.Modes) (l : PhaseFrequency.Frequencies) (phase : PhaseTurn.Phase) (word : U64)
    (positive : Frequency.PositiveStored lengths) (common : Frequency.CommonScale lengths scales period)
    (phasesPositive : PhaseTurn.PositivePhases phase.input_phases) (patchPositive : PhaseTurn.PositivePatch phase.patch)
    (called : row.frame_turn m l phase = ok word) :
    WindingClose word (PhaseGeometry.physicalAngle lengths scales period m l phase) := by
  simpa only [WindingClose, word_angle_eq] using
    PhaseGeometry.physical_angle_successful lengths scales period m l phase word positive common
      phasesPositive patchPositive called

theorem physical_mode_successful (lengths : Frequency.Lengths) (scales : PhaseFrequency.Frequencies)
    (period : I64) (m : PhaseFrequency.Modes) (b : PhaseGeometry.Amplitudes) (matrix : PhaseFrequency.Matrix)
    (phase : PhaseTurn.Phase) (l : PhaseFrequency.Frequencies) (values conjugate : PhaseGeometry.Values)
    (positive : Frequency.PositiveStored lengths) (common : Frequency.CommonScale lengths scales period)
    (phasesPositive : PhaseTurn.PositivePhases phase.input_phases) (patchPositive : PhaseTurn.PositivePatch phase.patch)
    (called : row.frame_mode m b matrix phase = ok (.Ok (l, values, conjugate))) :
    PhaseFrequency.Product matrix m l ∧ ∃ word out,
      row.frame_turn m l phase = ok word ∧ row.phase_of word = ok out ∧
      Bounds out (PhaseGeometry.physicalAngle lengths scales period m l phase) := by
  obtain ⟨frequencyCall, word, out, turnCall, phaseCall⟩ := PhaseGeometry.mode_calls m b matrix phase l values conjugate called
  exact ⟨PhaseFrequency.successful matrix m l frequencyCall, word, out, turnCall, phaseCall,
    phase_of_successful word out _
      (physical_close lengths scales period m l phase word positive common phasesPositive patchPositive turnCall) phaseCall⟩

end Navier.Stokes3FrameInitCapture.PhaseTrig

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTrig.winding_trig_pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTrig.winding_trig_pad

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTrig.phase_of_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTrig.phase_of_encloses

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTrig.phase_of_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTrig.phase_of_successful

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTrig.word_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTrig.word_close

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTrig.phase_of_word_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTrig.phase_of_word_encloses

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTrig.word_angle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTrig.word_angle_eq

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTrig.physical_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTrig.physical_close

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTrig.physical_mode_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTrig.physical_mode_successful
