import Navier.Semantics.FreeSurfaceStateSpace
import Navier.Semantics.FreeSurfaceHilbertRegressions

/-! Weights, signs, initial energy data and the algebraic form boundary. -/

namespace Navier.Semantics.FreeSurfaceStateSpaceRegressions

open FreeSurfacePrimitive FreeSurfacePhysical FreeSurfaceCellCertificate
open FreeSurfaceHilbert FreeSurfaceHilbertRegressions FreeSurfaceStateSpace

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

theorem complete_weighted_carriers (p : Point) :
    CompleteSpace (X p) ∧ CompleteSpace (W p) := ⟨X_complete p, W_complete p⟩

theorem physical_energy_height_roundtrip (p : Point) (u : H p) (eta : PhaseVector) :
    physicalHeight p (encodeState p u eta) = eta ∧
      heightEnergy p (encodeState p u eta) = Real.sqrt (kappa p.1) • eta :=
  ⟨encodeState_physicalHeight p u eta, encodeState_heightEnergy p u eta⟩

theorem physical_mixed_weight (p : Point) (u v : H p) (eta xi : PhaseVector) :
    inner ℝ (encodeState p u eta) (encodeState p v xi) =
      inner ℝ u v + kappa p.1 * inner ℝ eta xi := encodeState_inner p u v eta xi

theorem nominal_signed_two_phase_height_weight :
    ‖encodeState nominalPoint 0 (WithLp.toLp 2 ![(1 : ℝ), -1])‖ ^ 2 = 4 := by
  rw [encodeState_norm_sq, norm_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  norm_num [nominalPoint, kappa]

theorem arbitrary_H_initialdata (p : Point) (u : H p) (eta : PhaseVector) :
    ∃ x : X p, velocity p x = u ∧ physicalHeight p x = eta ∧
      ‖x‖ ^ 2 = ‖u‖ ^ 2 + kappa p.1 * ‖eta‖ ^ 2 :=
  ⟨encodeState p u eta, encodeState_velocity p u eta,
    encodeState_physicalHeight p u eta, encodeState_norm_sq p u eta⟩

theorem initial_tangential_data_have_no_trace_premise (p : Point) (eta : PhaseVector) :
    ∃ x : X p, transverseValue p (velocity p x) 0 = one ∧
      verticalValue p (velocity p x) 0 0 = 0 ∧ physicalHeight p x = eta := by
  obtain ⟨u, transverse, _, normal⟩ := constant_tangential_energy_data_need_no_initial_trace p
  exact ⟨encodeState p u eta, transverse, normal, encodeState_physicalHeight p u eta⟩

theorem continuous_dense_injective_state_inclusion (p : Point) :
    Continuous (stateInclusion p) ∧ DenseRange (stateInclusion p) ∧
      Function.Injective (stateInclusion p) ∧ Function.Injective (pivot p) :=
  ⟨(stateInclusion p).continuous, stateInclusion_dense p,
    stateInclusion_injective p, pivot_injective p⟩

theorem initial_energy_space_exceeds_form_domain (p : Point) :
    ¬Function.Surjective (stateInclusion p) := stateInclusion_not_surjective p

theorem physical_coupling_signs (p : Point) (u test : H p) (eta : PhaseVector) :
    physicalHeight p (coupling p (encodeState p u eta)) = normalTrace p u ∧
      inner ℝ (velocity p (coupling p (encodeState p u eta))) test =
        -(kappa p.1 * inner ℝ eta (normalTrace p test)) :=
  ⟨coupling_physical_height p u eta, coupling_physical_restoring p u test eta⟩

theorem signed_two_phase_kinematic_channel (p : Point) (eta : PhaseVector) :
    physicalHeight p (coupling p
      (encodeState p (energyData p ![one, -one] (fun _ => 0)) eta)) =
        WithLp.toLp 2 ![(1 : ℝ), -1] := by
  rw [coupling_physical_height, signed_two_phase_normal_trace]

theorem coupling_energy_cancels (p : Point) (x : X p) :
    inner ℝ (coupling p x) x = 0 := coupling_inner_self p x

theorem momentum_input_uses_velocity_only (p : Point) (r : StrongDual ℝ (V p))
    (v : V p) (z : PhaseVector) :
    momentumInsert p r (energyForm p v z) = r v ∧
      momentumInsert p r (energyForm p 0 z) = 0 ∧ ‖momentumInsert p r‖ ≤ ‖r‖ := by
  exact ⟨rfl, map_zero r, momentumInsert_norm_le p r⟩

theorem energy_and_physical_height_input_weights (p : Point) (zeta : PhaseVector) :
    ‖energyHeightInsert p zeta‖ = ‖zeta‖ ∧
      ‖physicalKinematicInsert p zeta‖ = Real.sqrt (kappa p.1) * ‖zeta‖ :=
  ⟨energyHeightInsert_norm p zeta, physicalKinematicInsert_norm p zeta⟩

theorem surface_only_prevents_unshifted_coercivity (p : Point) (z : PhaseVector) :
    coupledForm p (energyForm p 0 z) (energyForm p 0 z) = 0 ∧
      ¬∃ alpha : ℝ, 0 < alpha ∧ ∀ w : W p, alpha * ‖w‖ ^ 2 ≤ coupledForm p w w :=
  ⟨surface_only_form_self p z, coupledForm_not_coercive p⟩

theorem shifted_coercivity_uses_actual_state_norm (p : Point) (w : W p) :
    coupledForm p w w = ‖formVelocity p w‖ ^ 2 ∧
      shiftedForm p w w = ‖formVelocity p w‖ ^ 2 + ‖stateInclusion p w‖ ^ 2 ∧
      ‖w‖ ^ 2 ≤ shiftedForm p w w :=
  ⟨coupledForm_self p w, shiftedForm_self p w, shiftedForm_coercive p w⟩

theorem explicit_equations_give_completed_square (p : Point) (v : V p) (z zd : PhaseVector)
    (g r : StrongDual ℝ (V p))
    (momentum : ∀ phi, g phi + inner ℝ v phi +
      inner ℝ z (energyNormalTrace p (inclusion p phi)) = r phi)
    (kinematic : zd = energyNormalTrace p (inclusion p v)) :
    g v + inner ℝ zd z = -‖v‖ ^ 2 + r v ∧
      g v + inner ℝ zd z ≤ ‖r‖ ^ 2 / 4 :=
  ⟨equation_pairing_identity p v z zd g r momentum kinematic,
    completed_square_pairing_bound p v z zd g r momentum kinematic⟩

theorem reconstruction_jump_has_opposite_error_sign (p : Point)
    (reference before after : X p) :
    (reference - after) - (reference - before) = -(after - before) :=
  same_reference_jump p reference before after

theorem same_reference_physical_reconstruction_jump (p : Point) (reference : X p)
    (before after : H p) (etaBefore etaAfter : PhaseVector) :
    (reference - encodeState p after etaAfter) -
      (reference - encodeState p before etaBefore) =
        -encodeState p (after - before) (etaAfter - etaBefore) :=
  same_reference_encoded_jump p reference before after etaBefore etaAfter

theorem same_reference_height_jump (p : Point) (reference : X p) (u : H p)
    (before after : PhaseVector) :
    physicalHeight p ((reference - encodeState p u after) -
      (reference - encodeState p u before)) = before - after := by
  rw [map_sub, map_sub, map_sub, encodeState_physicalHeight, encodeState_physicalHeight]
  abel

end
end Navier.Semantics.FreeSurfaceStateSpaceRegressions

-- Exact public declaration axiom guards.

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.StateComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.StateComponent

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.FormComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.FormComponent

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.stateComponentNormedAddCommGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.stateComponentNormedAddCommGroup

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.stateComponentInnerProductSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.stateComponentInnerProductSpace

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.stateComponentCompleteSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.stateComponentCompleteSpace

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.formComponentNormedAddCommGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.formComponentNormedAddCommGroup

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.formComponentInnerProductSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.formComponentInnerProductSpace

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.formComponentCompleteSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.formComponentCompleteSpace

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.X

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.W

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.X_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.X_complete

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.W_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.W_complete

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.velocity

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.heightEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.heightEnergy

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.formVelocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.formVelocity

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.formHeightEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.formHeightEnergy

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.heightScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.heightScale

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.kappa_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.kappa_pos

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.heightScale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.heightScale_pos

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.heightScale_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.heightScale_sq

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.physicalHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.energyState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.energyState

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.encodeState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.encodeState

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.energyForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.energyForm

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.encodeForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.encodeForm

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.state_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.state_ext

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.form_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.form_ext

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.velocity_energyState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.velocity_energyState

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.heightEnergy_energyState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.heightEnergy_energyState

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.formVelocity_energyForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.formVelocity_energyForm

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.formHeightEnergy_energyForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.formHeightEnergy_energyForm

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.encodeState_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.encodeState_velocity

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.encodeState_heightEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.encodeState_heightEnergy

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.encodeState_physicalHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.encodeState_physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.heightEnergy_physicalHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.heightEnergy_physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.encodeState_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.encodeState_decode

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.state_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.state_inner

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.state_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.state_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.form_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.form_inner

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.form_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.form_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.encodeState_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.encodeState_inner

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.encodeState_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.encodeState_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.physical_state_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.physical_state_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.stateInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.stateInclusion

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.stateInclusion_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.stateInclusion_velocity

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.stateInclusion_heightEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.stateInclusion_heightEnergy

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.stateInclusion_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.stateInclusion_injective

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.stateInclusion_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.stateInclusion_dense

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.stateInclusion_not_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.stateInclusion_not_surjective

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.stateInclusion_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.stateInclusion_norm

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.pivot

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.pivot_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.pivot_apply

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.pivot_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.pivot_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.pivot_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.pivot_injective

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.velocity_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.velocity_norm

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.heightEnergy_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.heightEnergy_norm

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.formVelocity_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.formVelocity_norm

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.formHeightEnergy_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.formHeightEnergy_norm

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.formPhysicalHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.formPhysicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.encodeForm_physicalHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.encodeForm_physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.encodeForm_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.encodeForm_velocity

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.encodeForm_heightEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.encodeForm_heightEnergy

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.encodeForm_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.encodeForm_decode

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.encodeForm_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.encodeForm_inner

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.encodeForm_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.encodeForm_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.stateInclusion_encodeForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.stateInclusion_encodeForm

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.energyHeightInsert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.energyHeightInsert

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.energyHeightInsert_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.energyHeightInsert_apply

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.energyHeightInsert_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.energyHeightInsert_norm

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.physicalKinematicInsert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.physicalKinematicInsert

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.physicalKinematicInsert_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.physicalKinematicInsert_apply

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.physicalKinematicInsert_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.physicalKinematicInsert_norm

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.energyNormalTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.energyNormalTrace

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.energyNormalTrace_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.energyNormalTrace_apply

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.energyNormalTrace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.energyNormalTrace_bound

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.coupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.coupling

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.coupling_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.coupling_velocity

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.coupling_heightEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.coupling_heightEnergy

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.coupling_physical_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.coupling_physical_height

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.coupling_physical_restoring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.coupling_physical_restoring

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.coupling_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.coupling_skew

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.coupling_inner_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.coupling_inner_self

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.coupledForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.coupledForm

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.coupledForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.coupledForm_apply

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.coupledForm_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.coupledForm_self

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.coupledForm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.coupledForm_bound

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.shiftedForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.shiftedForm

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.shiftedForm_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.shiftedForm_self

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.shiftedForm_coercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.shiftedForm_coercive

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.surface_only_form_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.surface_only_form_self

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.coupledForm_not_coercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.coupledForm_not_coercive

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.momentumInsert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.momentumInsert

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.momentumInsert_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.momentumInsert_apply

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.momentumInsert_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.momentumInsert_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.equation_pairing_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.equation_pairing_identity

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.completed_square_pairing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.completed_square_pairing_bound

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.same_reference_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.same_reference_jump

/-- info: 'Navier.Semantics.FreeSurfaceStateSpace.same_reference_encoded_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpace.same_reference_encoded_jump

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.complete_weighted_carriers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.complete_weighted_carriers

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.physical_energy_height_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.physical_energy_height_roundtrip

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.physical_mixed_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.physical_mixed_weight

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.nominal_signed_two_phase_height_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.nominal_signed_two_phase_height_weight

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.arbitrary_H_initialdata' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.arbitrary_H_initialdata

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.initial_tangential_data_have_no_trace_premise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.initial_tangential_data_have_no_trace_premise

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.continuous_dense_injective_state_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.continuous_dense_injective_state_inclusion

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.initial_energy_space_exceeds_form_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.initial_energy_space_exceeds_form_domain

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.physical_coupling_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.physical_coupling_signs

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.signed_two_phase_kinematic_channel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.signed_two_phase_kinematic_channel

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.coupling_energy_cancels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.coupling_energy_cancels

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.momentum_input_uses_velocity_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.momentum_input_uses_velocity_only

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.energy_and_physical_height_input_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.energy_and_physical_height_input_weights

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.surface_only_prevents_unshifted_coercivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.surface_only_prevents_unshifted_coercivity

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.shifted_coercivity_uses_actual_state_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.shifted_coercivity_uses_actual_state_norm

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.explicit_equations_give_completed_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.explicit_equations_give_completed_square

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.reconstruction_jump_has_opposite_error_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.reconstruction_jump_has_opposite_error_sign

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.same_reference_physical_reconstruction_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.same_reference_physical_reconstruction_jump

/-- info: 'Navier.Semantics.FreeSurfaceStateSpaceRegressions.same_reference_height_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceStateSpaceRegressions.same_reference_height_jump
