import Navier.Stokes3FrameInitCapture.ModeTrace
import Navier.Stokes3ViscosityProducerCapture.TrySuccess
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Physical midpoint interpretation and the actual mode-to-phase call contact. -/

open Aeneas Aeneas.Std Result
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation
open Navier.Stokes3ViscosityProducerCapture (bind_successful try_successful)

namespace Navier.Stokes3FrameInitCapture.PhaseGeometry

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open Frequency (coordinate PositiveStored CommonScale)
open PhaseTurn (Patch Phase axisIndex tangent coordinateTwo turnValue halfSpan)

def midpointTurn (patch : Patch) (i : Fin 3) : ℚ :=
  if i = axisIndex patch.axis then turnValue patch.plane
  else if i = tangent patch.axis 0 then
    turnValue (coordinateTwo patch.starts 0) + halfSpan (coordinateTwo patch.spans 0)
  else turnValue (coordinateTwo patch.starts 1) + halfSpan (coordinateTwo patch.spans 1)

def physicalLength (lengths : Frequency.Lengths) (i : Fin 3) : ℝ :=
  (coordinate lengths i).n.val / (coordinate lengths i).d.val

def midpoint (lengths : Frequency.Lengths) (patch : Patch) (i : Fin 3) : ℝ :=
  physicalLength lengths i * (midpointTurn patch i : ℝ)

def wave (scales : PhaseFrequency.Frequencies) (period : I64)
    (l : PhaseFrequency.Frequencies) (i : Fin 3) : ℝ :=
  (2 * Real.pi / period.val) * (coordinate scales i).val * (coordinate l i).val

def physicalAngle (lengths : Frequency.Lengths) (scales : PhaseFrequency.Frequencies)
    (period : I64) (m : PhaseFrequency.Modes) (l : PhaseFrequency.Frequencies) (phase : Phase) : ℝ :=
  2 * Real.pi * (PhaseTurn.inputTurns m phase.input_phases : ℝ) +
    ∑ i : Fin 3, wave scales period l i * midpoint lengths phase.patch i

theorem midpoint_turn_sum (patch : Patch) (l : PhaseFrequency.Frequencies) :
    (∑ i : Fin 3, (coordinate l i).val * midpointTurn patch i) = PhaseTurn.midpointTurns patch l := by
  cases axis : patch.axis <;>
    simp [Fin.sum_univ_three, midpointTurn, axis, axisIndex, tangent, PhaseTurn.midpointTurns,
      add_comm, add_left_comm, add_assoc]

theorem length_positive (lengths : Frequency.Lengths) (positive : PositiveStored lengths) (i : Fin 3) :
    0 < physicalLength lengths i := by
  exact div_pos (by exact_mod_cast (positive i).1) (by exact_mod_cast (positive i).2)

theorem scale_length (lengths : Frequency.Lengths) (scales : PhaseFrequency.Frequencies) (period : I64)
    (positive : PositiveStored lengths) (common : CommonScale lengths scales period) (i : Fin 3) :
    (coordinate scales i).val / (period.val : ℝ) * physicalLength lengths i = 1 := by
  have periodNonzero : (period.val : ℝ) ≠ 0 := by exact_mod_cast common.1.ne'
  have denominatorNonzero : ((coordinate lengths i).d.val : ℝ) ≠ 0 := by
    exact_mod_cast (positive i).2.ne'
  have exactScale : ((coordinate scales i).val : ℝ) * (coordinate lengths i).n.val =
      (period.val : ℝ) * (coordinate lengths i).d.val := by exact_mod_cast (common.2 i).2
  unfold physicalLength
  field_simp [periodNonzero, denominatorNonzero]
  nlinarith

theorem physical_midpoint_phase (lengths : Frequency.Lengths) (scales : PhaseFrequency.Frequencies)
    (period : I64) (patch : Patch) (l : PhaseFrequency.Frequencies)
    (positive : PositiveStored lengths) (common : CommonScale lengths scales period) :
    (∑ i : Fin 3, wave scales period l i * midpoint lengths patch i) =
      2 * Real.pi * (PhaseTurn.midpointTurns patch l : ℝ) := by
  have each (i : Fin 3) : wave scales period l i * midpoint lengths patch i =
      2 * Real.pi * ((coordinate l i).val : ℝ) * (midpointTurn patch i : ℝ) := by
    unfold wave midpoint
    calc
      _ = 2 * Real.pi * (coordinate l i).val * (midpointTurn patch i : ℝ) *
          ((coordinate scales i).val / (period.val : ℝ) * physicalLength lengths i) := by ring
      _ = _ := by rw [scale_length lengths scales period positive common i]; ring
  simp_rw [each]
  have sum : (∑ i : Fin 3, ((coordinate l i).val : ℝ) * (midpointTurn patch i : ℝ)) =
      (PhaseTurn.midpointTurns patch l : ℝ) := by exact_mod_cast midpoint_turn_sum patch l
  calc
    _ = 2 * Real.pi * (∑ i : Fin 3, ((coordinate l i).val : ℝ) * (midpointTurn patch i : ℝ)) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = _ := congrArg (fun value : ℝ => 2 * Real.pi * value) sum

theorem physical_angle_eq (lengths : Frequency.Lengths) (scales : PhaseFrequency.Frequencies)
    (period : I64) (m : PhaseFrequency.Modes) (l : PhaseFrequency.Frequencies) (phase : Phase)
    (positive : PositiveStored lengths) (common : CommonScale lengths scales period) :
    physicalAngle lengths scales period m l phase = 2 * Real.pi * (PhaseTurn.originalTurns m l phase : ℝ) := by
  rw [physicalAngle, physical_midpoint_phase lengths scales period phase.patch l positive common]
  push_cast [PhaseTurn.originalTurns]
  ring

theorem physical_angle_successful (lengths : Frequency.Lengths) (scales : PhaseFrequency.Frequencies)
    (period : I64) (m : PhaseFrequency.Modes) (l : PhaseFrequency.Frequencies) (phase : Phase) (word : U64)
    (positive : PositiveStored lengths) (common : CommonScale lengths scales period)
    (phasesPositive : PhaseTurn.PositivePhases phase.input_phases)
    (patchPositive : PhaseTurn.PositivePatch phase.patch) (called : row.frame_turn m l phase = ok word) :
    ∃ winding : Int,
      0 ≤ physicalAngle lengths scales period m l phase - 2 * Real.pi * winding -
        2 * Real.pi * (PhaseWord.represented word : ℝ) ∧
      physicalAngle lengths scales period m l phase - 2 * Real.pi * winding -
        2 * Real.pi * (PhaseWord.represented word : ℝ) < 16 * Real.pi / 2^64 := by
  obtain ⟨winding, nonnegative, upper⟩ :=
    PhaseTurn.frame_turn_successful m l phase word phasesPositive patchPositive called
  have lowerReal : 0 ≤ (PhaseTurn.originalTurns m l phase : ℝ) - winding - (PhaseWord.represented word : ℝ) := by
    exact_mod_cast nonnegative
  have upperReal : (PhaseTurn.originalTurns m l phase : ℝ) - winding - (PhaseWord.represented word : ℝ) <
      ((8 / (2^64 : ℚ)) : ℝ) := by exact_mod_cast upper
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow] at upperReal
  have factorPositive : 0 < (2 : ℝ) * Real.pi := mul_pos (by norm_num) Real.pi_pos
  refine ⟨winding, ?_, ?_⟩
  · rw [physical_angle_eq lengths scales period m l phase positive common]
    simpa only [mul_sub, mul_zero] using mul_nonneg factorPositive.le lowerReal
  · rw [physical_angle_eq lengths scales period m l phase positive common]
    convert mul_lt_mul_of_pos_left upperReal factorPositive using 1 <;> first | rfl | ring

abbrev Amplitudes := Array cartesian.stokes3.certificate.dyadic.Enclosure 3#usize
abbrev Values := Array (Array I64 4#usize) 3#usize
abbrev PhaseOutput := Array (Array I128 2#usize) 2#usize

theorem mode_calls (m : PhaseFrequency.Modes) (b : Amplitudes) (matrix : PhaseFrequency.Matrix)
    (phase : Phase) (l : PhaseFrequency.Frequencies) (values conjugate : Values)
    (called : row.frame_mode m b matrix phase = ok (.Ok (l, values, conjugate))) :
    row.frame_frequency matrix m = ok (.Ok l) ∧
      ∃ word phaseOutput, row.frame_turn m l phase = ok word ∧ row.phase_of word = ok phaseOutput := by
  obtain ⟨frequencyCall, word, phaseOutput, turnCall, phaseCall, _⟩ :=
    ModeTrace.successful m b matrix phase l values conjugate called
  exact ⟨frequencyCall, word, phaseOutput, turnCall, phaseCall⟩

theorem physical_mode_successful (lengths : Frequency.Lengths) (scales : PhaseFrequency.Frequencies)
    (period : I64) (m : PhaseFrequency.Modes) (b : Amplitudes) (matrix : PhaseFrequency.Matrix)
    (phase : Phase) (l : PhaseFrequency.Frequencies) (values conjugate : Values)
    (positive : PositiveStored lengths) (common : CommonScale lengths scales period)
    (phasesPositive : PhaseTurn.PositivePhases phase.input_phases)
    (patchPositive : PhaseTurn.PositivePatch phase.patch)
    (called : row.frame_mode m b matrix phase = ok (.Ok (l, values, conjugate))) :
    PhaseFrequency.Product matrix m l ∧ ∃ word phaseOutput,
      row.frame_turn m l phase = ok word ∧ row.phase_of word = ok phaseOutput ∧
      ∃ winding : Int,
        0 ≤ physicalAngle lengths scales period m l phase - 2 * Real.pi * winding -
          2 * Real.pi * (PhaseWord.represented word : ℝ) ∧
        physicalAngle lengths scales period m l phase - 2 * Real.pi * winding -
          2 * Real.pi * (PhaseWord.represented word : ℝ) < 16 * Real.pi / 2^64 := by
  obtain ⟨frequencyCall, word, phaseOutput, turnCall, phaseCall⟩ := mode_calls m b matrix phase l values conjugate called
  exact ⟨PhaseFrequency.successful matrix m l frequencyCall, word, phaseOutput, turnCall, phaseCall,
    physical_angle_successful lengths scales period m l phase word positive common phasesPositive patchPositive turnCall⟩

end

end Navier.Stokes3FrameInitCapture.PhaseGeometry

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseGeometry.midpoint_turn_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseGeometry.midpoint_turn_sum

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseGeometry.length_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseGeometry.length_positive

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseGeometry.scale_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseGeometry.scale_length

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseGeometry.physical_midpoint_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseGeometry.physical_midpoint_phase

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseGeometry.physical_angle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseGeometry.physical_angle_eq

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseGeometry.physical_angle_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseGeometry.physical_angle_successful

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseGeometry.mode_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseGeometry.mode_calls

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseGeometry.physical_mode_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseGeometry.physical_mode_successful
