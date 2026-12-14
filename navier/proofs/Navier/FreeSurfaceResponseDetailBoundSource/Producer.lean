import Navier.FreeSurfaceResponseDetailBoundSource.Reconstruction
import Navier.FreeSurfaceResponseDetailBoundSource.PhysicalAssembly

/-! Actual emitted producer success supplies the three component radii in
the existing finite detail-switch observation. No output inequality is assumed.
Native exact quotients and physical finite-model adequacy remain distinct. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseDetailBoundSource

namespace Navier.FreeSurfaceResponseDetailBoundSource.Producer

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail
open Navier.Semantics.FreeSurfaceCellCertificate Navier.Semantics.FreeSurfaceModeFamily
open SharedArithmetic
open free_surface.response.observation_bound

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem components_successful (transfer : Transfer) (successor : Receipt)
    (mode : Fin 3) (phase : Fin 2) (depth : DetailDepth)
    (admitted : Navier.FreeSurfaceResponseSource.Admission.AdmittedPrefix
      transfer.previous.operator.«parameters».bits 6) (output : Components)
    (actual : kernel.evaluate (CapturedWords.packet transfer successor mode phase depth) = ok (.Ok output)) :
    Quotients.signed output.discarded_pressure output.denominator =
        discardedPressure transfer (parameters transfer admitted) mode (wordValue depth.bits.val) phase ∧
      Quotients.signed output.discarded_normal_stress output.denominator =
        discardedStress transfer (parameters transfer admitted) mode (wordValue depth.bits.val) phase ∧
      Quotients.signed output.signed_rate_jump output.denominator =
        signedRateJump transfer successor (parameters transfer admitted) mode (wordValue depth.bits.val) phase := by
  obtain ⟨inputs,jets,inputCall,reconstructCall,assemblyCall⟩ := Evaluation.successful _ output actual
  have chart := Admission.successful _ inputs inputCall
  have generated := Reconstruction.successful _ inputs chart.bound jets reconstructCall
  exact PhysicalAssembly.assembled_captured transfer successor mode phase depth admitted inputs jets output
    inputCall assemblyCall generated

theorem component_radii_successful (transfer : Transfer) (successor : Receipt)
    (mode : Fin 3) (phase : Fin 2) (depth : DetailDepth)
    (admitted : Navier.FreeSurfaceResponseSource.Admission.AdmittedPrefix
      transfer.previous.operator.«parameters».bits 6) (output : Components)
    (actual : kernel.evaluate (CapturedWords.packet transfer successor mode phase depth) = ok (.Ok output)) :
    |discardedPressure transfer (parameters transfer admitted) mode (wordValue depth.bits.val) phase| ≤
        Quotients.radius output.discarded_pressure output.denominator ∧
      |discardedStress transfer (parameters transfer admitted) mode (wordValue depth.bits.val) phase| ≤
        Quotients.radius output.discarded_normal_stress output.denominator ∧
      |signedRateJump transfer successor (parameters transfer admitted) mode (wordValue depth.bits.val) phase| ≤
        Quotients.radius output.signed_rate_jump output.denominator := by
  have components := components_successful transfer successor mode phase depth admitted output actual
  obtain ⟨inputs,jets,_,_,assemblyCall⟩ := Evaluation.successful _ output actual
  have positive := (Assembly.assemble_successful inputs _ jets output assemblyCall).positive
  refine ⟨?_,?_,?_⟩
  · rw [←components.1]
    exact le_of_eq (Quotients.exact_radius _ _ positive)
  · rw [←components.2.1]
    exact le_of_eq (Quotients.exact_radius _ _ positive)
  · rw [←components.2.2]
    exact le_of_eq (Quotients.exact_radius _ _ positive)

theorem signed_switch_successful (transfer : Transfer) (successor : Receipt)
    (handoff : SuccessorMatches transfer successor)
    (mode : Fin 3) (phase : Fin 2) (depth : DetailDepth)
    (admitted : Navier.FreeSurfaceResponseSource.Admission.AdmittedPrefix
      transfer.previous.operator.«parameters».bits 6) (output : Components)
    (actual : kernel.evaluate (CapturedWords.packet transfer successor mode phase depth) = ok (.Ok output)) :
    Quotients.signed output.pressure_jump output.denominator =
        pressureJump transfer successor (parameters transfer admitted) mode (wordValue depth.bits.val) phase ∧
      Quotients.signed output.normal_stress_jump output.denominator =
        stressJump transfer successor (parameters transfer admitted) mode (wordValue depth.bits.val) phase := by
  have components := components_successful transfer successor mode phase depth admitted output actual
  obtain ⟨inputs,jets,_,_,assemblyCall⟩ := Evaluation.successful _ output actual
  have jumps := Assembly.assemble_jumps inputs _ jets output assemblyCall
  have identities := switch_identity transfer successor handoff admitted mode (wordValue depth.bits.val)
  have pressure := congrArg (fun value : PhaseVector => value phase) identities.1
  have stress := congrArg (fun value : PhaseVector => value phase) identities.2
  simp only [PiLp.sub_apply,PiLp.neg_apply,PiLp.add_apply] at pressure stress
  constructor
  · rw [jumps.1,components.1,components.2.2]
    exact pressure.symm
  · rw [jumps.2,components.2.1,components.2.2]
    exact stress.symm

theorem switch_radius_successful (transfer : Transfer) (successor : Receipt)
    (handoff : SuccessorMatches transfer successor)
    (mode : Fin 3) (phase : Fin 2) (depth : DetailDepth)
    (admitted : Navier.FreeSurfaceResponseSource.Admission.AdmittedPrefix
      transfer.previous.operator.«parameters».bits 6) (output : Components)
    (actual : kernel.evaluate (CapturedWords.packet transfer successor mode phase depth) = ok (.Ok output)) :
    |pressureJump transfer successor (parameters transfer admitted) mode (wordValue depth.bits.val) phase| ≤
        (natDenote output.pressure_jump_radius : ℝ) / natDenote output.denominator ∧
      |stressJump transfer successor (parameters transfer admitted) mode (wordValue depth.bits.val) phase| ≤
        (natDenote output.normal_stress_jump_radius : ℝ) / natDenote output.denominator := by
  have components := component_radii_successful transfer successor mode phase depth admitted output actual
  have bounded := switch_radius transfer successor handoff admitted mode phase (wordValue depth.bits.val)
    (Quotients.radius output.discarded_pressure output.denominator)
    (Quotients.radius output.discarded_normal_stress output.denominator)
    (Quotients.radius output.signed_rate_jump output.denominator)
    components.1 components.2.1 components.2.2
  obtain ⟨inputs,jets,_,_,assemblyCall⟩ := Evaluation.successful _ output actual
  have radii := Assembly.assemble_radii inputs _ jets output assemblyCall
  exact ⟨bounded.1.trans_eq radii.1.symm,bounded.2.trans_eq radii.2.1.symm⟩

theorem depth_successful (transfer : Transfer) (successor : Receipt)
    (mode : Fin 3) (phase : Fin 2) (depth : DetailDepth) (output : Components)
    (actual : kernel.evaluate (CapturedWords.packet transfer successor mode phase depth) = ok (.Ok output)) :
    DetailDepth.from_bits depth.bits = ok (.Ok depth) ∧
      0 ≤ wordValue depth.bits.val ∧ wordValue depth.bits.val ≤ 1 := by
  obtain ⟨inputs,_,inputCall,_,_⟩ := Evaluation.successful _ output actual
  have chart := Admission.successful _ inputs inputCall
  exact ⟨chart.context.depth_call,chart.context.depth_nonnegative,chart.context.depth_le_one⟩

end
end Navier.FreeSurfaceResponseDetailBoundSource.Producer
