import Navier.Semantics.FreeSurfaceModeStateSpace
import Navier.Semantics.FreeSurfaceModeFamilyRegressions

/-! Modal physical weights, signs, proper energy data and exact primary-mode bridges. -/

namespace Navier.Semantics.FreeSurfaceModeStateSpaceRegressions

open MeasureTheory Set FreeSurfaceVertical FreeSurfacePrimitive FreeSurfacePhysical
open FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeFamilyRegressions
open FreeSurfaceModeStateSpace

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

def nominalPoint : Point := ⟨⟨1, 1, 1, 1, 1⟩, by
  constructor <;> norm_num⟩

theorem complete_modal_state_and_form (p : Point) (k : Frequency) :
    CompleteSpace (X p k) ∧ CompleteSpace (W p k) := ⟨X_complete p k, W_complete p k⟩

theorem modal_inclusion_is_dense_injective_and_proper (p : Point) (k : Frequency) :
    Continuous (stateInclusion p k) ∧ DenseRange (stateInclusion p k) ∧
      Function.Injective (stateInclusion p k) ∧ ¬Function.Surjective (stateInclusion p k) ∧
      Function.Injective (pivot p k) :=
  ⟨(stateInclusion p k).continuous, stateInclusion_dense p k, stateInclusion_injective p k,
    stateInclusion_not_surjective p k, pivot_injective p k⟩

theorem modal_bounds_use_actual_operator_norms (p : Point) (k : Frequency) (x : X p k) (u : H p k) :
    ‖stateInclusion p k‖ ≤ max ‖inclusion p k‖ 1 ∧
      ‖pivot p k‖ = ‖stateInclusion p k‖ ∧
      ‖pivot p k x‖ ≤ ‖stateInclusion p k‖ * ‖x‖ ∧
      ‖energyNormalTrace p k u‖ ≤ heightScale p k * ‖normalTrace p k‖ * ‖u‖ :=
  ⟨stateInclusion_opNorm p k, pivot_opNorm p k, pivot_norm_le p k x, energyNormalTrace_bound p k u⟩

theorem diagonal_restoring_is_density_gravity_plus_twice_tension (p : Point) :
    restoringWeight p diagonal = p.1.density * p.1.gravity + 2 * p.1.surfaceTension :=
  (higher_mode_restoring_weights_are_not_primary_kappa p).1

theorem diagonal_signed_joint_height_weight :
    ‖encodeState nominalPoint diagonal 0 (WithLp.toLp 2 ![(1 : ℝ), -1])‖ ^ 2 = 6 := by
  rw [encodeState_norm_sq, norm_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
    diagonal_restoring_is_density_gravity_plus_twice_tension]
  norm_num [nominalPoint]

theorem double_signed_joint_height_weight :
    ‖encodeState nominalPoint doubleX 0 (WithLp.toLp 2 ![(1 : ℝ), -1])‖ ^ 2 = 10 := by
  rw [encodeState_norm_sq, norm_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
    (higher_mode_restoring_weights_are_not_primary_kappa nominalPoint).2]
  norm_num [nominalPoint]

theorem signed_joint_kinematic_trace_ignores_transverse (p : Point) (b : Fin 2 → L2) (eta : PhaseVector) :
    physicalHeight p diagonal (coupling p diagonal
      (encodeState p diagonal (energyData p diagonal ![one, -one] b) eta)) =
        WithLp.toLp 2 ![(1 : ℝ), -1] := by
  rw [coupling_physical_height, signed_joint_normal_trace_ignores_transverse]

theorem signed_joint_restoring_has_negative_sign (p : Point) (u : H p diagonal) (b : Fin 2 → L2) :
    inner ℝ (velocity p diagonal (coupling p diagonal
      (encodeState p diagonal u (WithLp.toLp 2 ![(1 : ℝ), -1]))))
      (energyData p diagonal ![one, -one] b) = -(2 * restoringWeight p diagonal) := by
  rw [coupling_physical_restoring, signed_joint_normal_trace_ignores_transverse]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  norm_num
  ring

theorem skew_coupling_cancels_joint_energy (p : Point) (k : Frequency) (x y : X p k) :
    inner ℝ (coupling p k x) y = -inner ℝ x (coupling p k y) ∧
      inner ℝ (coupling p k x) x = 0 :=
  ⟨coupling_skew p k x y, coupling_inner_self p k x⟩

theorem form_self_and_shifted_bound_do_not_need_contractivity (p : Point) (k : Frequency) (w : W p k) :
    coupledForm p k w w = ‖formVelocity p k w‖ ^ 2 ∧
      ‖w‖ ^ 2 ≤ coupledForm p k w w + ‖stateInclusion p k w‖ ^ 2 := by
  refine ⟨coupledForm_self p k w, ?_⟩
  simpa only [shiftedForm_self, coupledForm_self] using shiftedForm_coercive p k w

theorem pure_height_prevents_unshifted_coercivity (p : Point) (k : Frequency) (z : PhaseVector) :
    coupledForm p k (energyForm p k 0 z) (energyForm p k 0 z) = 0 ∧
      ¬∃ alpha : ℝ, 0 < alpha ∧ ∀ w : W p k, alpha * ‖w‖ ^ 2 ≤ coupledForm p k w w :=
  ⟨surface_only_form_self p k z, coupledForm_not_coercive p k⟩

theorem momentum_insertion_uses_only_velocity_dual (p : Point) (k : Frequency)
    (r : StrongDual ℝ (V p k)) (v : V p k) (z : PhaseVector) :
    momentumInsert p k r (energyForm p k v z) = r v ∧
      momentumInsert p k r (energyForm p k 0 z) = 0 ∧ ‖momentumInsert p k r‖ ≤ ‖r‖ :=
  ⟨rfl, map_zero r, momentumInsert_norm_le p k r⟩

theorem physical_kinematic_insertion_preserves_signed_joint_height (p : Point) (k : Frequency)
    (zeta : PhaseVector) :
    physicalHeight p k (physicalKinematicInsert p k zeta) = zeta ∧
      ‖physicalKinematicInsert p k zeta‖ = Real.sqrt (restoringWeight p k) * ‖zeta‖ := by
  constructor
  · simpa only [physicalKinematicInsert_apply] using encodeState_physicalHeight p k 0 zeta
  · exact physicalKinematicInsert_norm p k zeta

theorem arbitrary_transverse_initial_state_is_not_a_form_lift (p : Point) (eta : PhaseVector) :
    ∃ x : X p doubleX, physicalHeight p doubleX x = eta ∧
      transverseValue p doubleX (velocity p doubleX x) 0 = one ∧
      normalTrace p doubleX (velocity p doubleX x) = 0 ∧
      x ∉ (stateInclusion p doubleX).range := by
  let u := energyData p doubleX (fun _ => 0) (fun _ => one)
  refine ⟨encodeState p doubleX u eta, encodeState_physicalHeight p doubleX u eta, ?_, ?_, ?_⟩
  · exact (arbitrary_transverse_tail_is_retained p doubleX (fun _ => 0) (fun _ => one) 0).1
  · exact pure_transverse_normal_trace_is_zero p doubleX (fun _ => one)
  · rintro ⟨w, same⟩
    apply constant_transverse_energy_data_are_outside_form_range p
    exact ⟨formVelocity p doubleX w, congrArg (velocity p doubleX) same⟩

theorem both_unit_directions_preserve_physical_height (p : FreeSurfaceHilbert.AdmittedPoint)
    (x : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX) (y : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY) :
    FreeSurfaceStateSpace.physicalHeight p (stateUnit p unitX unitX_waveNumber x) = physicalHeight (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX x ∧
      FreeSurfaceStateSpace.physicalHeight p (stateUnit p unitY unitY_waveNumber y) = physicalHeight (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY y :=
  ⟨physicalHeight_unit p unitX unitX_waveNumber x, physicalHeight_unit p unitY unitY_waveNumber y⟩

theorem both_unit_directions_preserve_signed_encoded_states (p : FreeSurfaceHilbert.AdmittedPoint)
    (u : H (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX) (v : H (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY) :
    stateUnit p unitX unitX_waveNumber (encodeState (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX u (WithLp.toLp 2 ![(1 : ℝ), -1])) =
      FreeSurfaceStateSpace.encodeState p (energyUnit p unitX unitX_waveNumber u) (WithLp.toLp 2 ![(1 : ℝ), -1]) ∧
    stateUnit p unitY unitY_waveNumber (encodeState (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY v (WithLp.toLp 2 ![(1 : ℝ), -1])) =
      FreeSurfaceStateSpace.encodeState p (energyUnit p unitY unitY_waveNumber v) (WithLp.toLp 2 ![(1 : ℝ), -1]) :=
  ⟨stateUnit_encodeState p unitX unitX_waveNumber u _, stateUnit_encodeState p unitY unitY_waveNumber v _⟩

theorem unit_velocity_and_form_bridge_preserves_full_transverse_data (p : FreeSurfaceHilbert.AdmittedPoint)
    (d b : Fin 2 → L2) (eta : PhaseVector) :
    stateUnit p unitY unitY_waveNumber (encodeState (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY (energyData (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY d b) eta) =
      FreeSurfaceStateSpace.encodeState p (FreeSurfaceHilbert.energyData p d b) eta := by
  rw [stateUnit_encodeState, (both_unit_directions_preserve_joint_energy_data p d b).2]

theorem unit_form_inclusion_pivot_and_bilinear_form_commute (p : FreeSurfaceHilbert.AdmittedPoint)
    (w v : W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY) (x : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY) :
    stateUnit p unitY unitY_waveNumber (stateInclusion (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY w) =
      FreeSurfaceStateSpace.stateInclusion p (formStateUnit p unitY unitY_waveNumber w) ∧
    FreeSurfaceStateSpace.pivot p (stateUnit p unitY unitY_waveNumber x)
      (formStateUnit p unitY unitY_waveNumber w) = pivot (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY x w ∧
    FreeSurfaceStateSpace.coupledForm p (formStateUnit p unitY unitY_waveNumber w)
      (formStateUnit p unitY unitY_waveNumber v) = coupledForm (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY w v :=
  ⟨stateInclusion_unit p unitY unitY_waveNumber w, pivot_unit_eval p unitY unitY_waveNumber x w,
    coupledForm_unit_eval p unitY unitY_waveNumber w v⟩

theorem unit_trace_and_skew_operator_commute (p : FreeSurfaceHilbert.AdmittedPoint) (x : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX) :
    FreeSurfaceStateSpace.energyNormalTrace p (energyUnit p unitX unitX_waveNumber (velocity (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX x)) =
      energyNormalTrace (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX (velocity (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX x) ∧
    stateUnit p unitX unitX_waveNumber (coupling (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX x) =
      FreeSurfaceStateSpace.coupling p (stateUnit p unitX unitX_waveNumber x) :=
  ⟨energyNormalTrace_unit p unitX unitX_waveNumber _, coupling_unit p unitX unitX_waveNumber x⟩

theorem actual_dual_load_pullback_commutes_without_identifying_duals (p : FreeSurfaceHilbert.AdmittedPoint)
    (r : StrongDual ℝ (FreeSurfaceHilbert.V p)) (w : W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY) :
    unitLoadPullback p unitY unitY_waveNumber r (formVelocity (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY w) =
      r (FreeSurfaceStateSpace.formVelocity p (formStateUnit p unitY unitY_waveNumber w)) ∧
    ‖unitLoadPullback p unitY unitY_waveNumber r‖ = ‖r‖ ∧
    unitFormDualPullback p unitY unitY_waveNumber (FreeSurfaceStateSpace.momentumInsert p r) =
      momentumInsert (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY (unitLoadPullback p unitY unitY_waveNumber r) :=
  ⟨rfl, unitLoadPullback_norm p unitY unitY_waveNumber r, momentumInsert_unit p unitY unitY_waveNumber r⟩

theorem unit_physical_kinematic_insertion_commutes (p : FreeSurfaceHilbert.AdmittedPoint) (zeta : PhaseVector) :
    stateUnit p unitY unitY_waveNumber (physicalKinematicInsert (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY zeta) =
      FreeSurfaceStateSpace.physicalKinematicInsert p zeta :=
  physicalKinematicInsert_unit p unitY unitY_waveNumber zeta

theorem no_zero_frequency_reaches_reciprocals (p : Point) (k : Frequency) :
    k.wavevector ≠ 0 ∧ waveNumber k ≠ 0 ∧ heightScale p k ≠ 0 :=
  ⟨k.nonzero, waveNumber_ne_zero k, (heightScale_pos p k).ne'⟩

section PublicValueGuards

example (p : Point) (k : Frequency) :
    StateComponent p k = (fun | false => H p k | true => PhaseVector) := rfl

example (p : Point) (k : Frequency) :
    FormComponent p k = (fun | false => V p k | true => PhaseVector) := rfl

example (p : Point) (k : Frequency) (b : Bool) :
    stateComponentNormedAddCommGroup p k b =
      (Bool.rec (motive := fun c => NormedAddCommGroup (StateComponent p k c))
        (inferInstanceAs (NormedAddCommGroup (H p k)))
        (inferInstanceAs (NormedAddCommGroup PhaseVector)) b) := by
  cases b <;> rfl

example (p : Point) (k : Frequency) (b : Bool) :
    stateComponentInnerProductSpace p k b =
      (Bool.rec (motive := fun c => InnerProductSpace ℝ (StateComponent p k c))
        (inferInstanceAs (InnerProductSpace ℝ (H p k)))
        (inferInstanceAs (InnerProductSpace ℝ PhaseVector)) b) := by
  cases b <;> rfl

example (p : Point) (k : Frequency) (b : Bool) :
    formComponentNormedAddCommGroup p k b =
      (Bool.rec (motive := fun c => NormedAddCommGroup (FormComponent p k c))
        (inferInstanceAs (NormedAddCommGroup (V p k)))
        (inferInstanceAs (NormedAddCommGroup PhaseVector)) b) := by
  cases b <;> rfl

example (p : Point) (k : Frequency) (b : Bool) :
    formComponentInnerProductSpace p k b =
      (Bool.rec (motive := fun c => InnerProductSpace ℝ (FormComponent p k c))
        (inferInstanceAs (InnerProductSpace ℝ (V p k)))
        (inferInstanceAs (InnerProductSpace ℝ PhaseVector)) b) := by
  cases b <;> rfl

example (p : Point) (k : Frequency) : X p k = PiLp 2 (StateComponent p k) := rfl

example (p : Point) (k : Frequency) : W p k = PiLp 2 (FormComponent p k) := rfl

example (p : Point) (k : Frequency) (x : X p k) : velocity p k x = x false := rfl

example (p : Point) (k : Frequency) (x : X p k) : heightEnergy p k x = x true := rfl

example (p : Point) (k : Frequency) (w : W p k) : formVelocity p k w = w false := rfl

example (p : Point) (k : Frequency) (w : W p k) : formHeightEnergy p k w = w true := rfl

example (p : Point) (k : Frequency) : heightScale p k = Real.sqrt (restoringWeight p k) := rfl

example (p : Point) (k : Frequency) (x : X p k) :
    physicalHeight p k x = (heightScale p k)⁻¹ • heightEnergy p k x := rfl

example (p : Point) (k : Frequency) (u : H p k) (z : PhaseVector) :
    energyState p k u z = WithLp.toLp 2 (fun | false => u | true => z) := rfl

example (p : Point) (k : Frequency) (u : H p k) (eta : PhaseVector) :
    encodeState p k u eta = energyState p k u (heightScale p k • eta) := rfl

example (p : Point) (k : Frequency) (v : V p k) (z : PhaseVector) :
    energyForm p k v z = WithLp.toLp 2 (fun | false => v | true => z) := rfl

example (p : Point) (k : Frequency) (v : V p k) (eta : PhaseVector) :
    encodeForm p k v eta = energyForm p k v (heightScale p k • eta) := rfl

example (p : Point) (k : Frequency) (w : W p k) :
    stateInclusion p k w = energyState p k (inclusion p k (formVelocity p k w)) (formHeightEnergy p k w) := by
  apply state_ext p k <;> rfl

example (p : Point) (k : Frequency) (x : X p k) (w : W p k) :
    pivot p k x w = inner ℝ x (stateInclusion p k w) := pivot_apply p k x w

example (p : Point) (k : Frequency) (w : W p k) :
    formPhysicalHeight p k w = (heightScale p k)⁻¹ • formHeightEnergy p k w := rfl

example (p : Point) (k : Frequency) (z : PhaseVector) :
    energyHeightInsert p k z = energyState p k 0 z := energyHeightInsert_apply p k z

example (p : Point) (k : Frequency) (z : PhaseVector) :
    physicalKinematicInsert p k z = heightScale p k • energyHeightInsert p k z := rfl

example (p : Point) (k : Frequency) (u : H p k) :
    energyNormalTrace p k u = heightScale p k • normalTrace p k u := rfl

example (p : Point) (k : Frequency) (x : X p k) :
    coupling p k x = energyState p k (-((energyNormalTrace p k).adjoint (heightEnergy p k x)))
      (energyNormalTrace p k (velocity p k x)) := by
  apply state_ext p k <;> rfl

example (p : Point) (k : Frequency) (v w : W p k) :
    coupledForm p k v w = inner ℝ (formVelocity p k v) (formVelocity p k w) +
      inner ℝ (formHeightEnergy p k v) (energyNormalTrace p k (inclusion p k (formVelocity p k w))) -
      inner ℝ (energyNormalTrace p k (inclusion p k (formVelocity p k v))) (formHeightEnergy p k w) :=
  coupledForm_apply p k v w

example (p : Point) (k : Frequency) (v w : W p k) :
    shiftedForm p k v w = coupledForm p k v w + inner ℝ (stateInclusion p k v) (stateInclusion p k w) := by
  change coupledForm p k v w + pivot p k (stateInclusion p k v) w = _
  rw [pivot_apply]

example (p : Point) (k : Frequency) (r : StrongDual ℝ (V p k)) (w : W p k) :
    momentumInsert p k r w = r (formVelocity p k w) := rfl

example (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (x : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) :
    stateUnit p k unit x = FreeSurfaceStateSpace.energyState p
      (energyUnit p k unit (velocity (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k x)) (heightEnergy (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k x) := by
  apply FreeSurfaceStateSpace.state_ext p
  · rw [stateUnit_velocity, FreeSurfaceStateSpace.velocity_energyState]
  · rw [stateUnit_heightEnergy, FreeSurfaceStateSpace.heightEnergy_energyState]

example (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (w : W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) :
    formStateUnit p k unit w = FreeSurfaceStateSpace.energyForm p
      (formUnit p k unit (formVelocity (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k w)) (formHeightEnergy (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k w) := by
  apply FreeSurfaceStateSpace.form_ext p
  · rw [formStateUnit_velocity, FreeSurfaceStateSpace.formVelocity_energyForm]
  · rw [formStateUnit_heightEnergy, FreeSurfaceStateSpace.formHeightEnergy_energyForm]

example (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (r : StrongDual ℝ (FreeSurfaceHilbert.V p)) (v : V (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) :
    unitLoadPullback p k unit r v = r (formUnit p k unit v) := rfl

example (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (r : StrongDual ℝ (FreeSurfaceStateSpace.W p)) (w : W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) :
    unitFormDualPullback p k unit r w = r (formStateUnit p k unit w) := rfl

example : nominalPoint.1 = FreeSurfacePhysical.Parameters.mk 1 1 1 1 1 := rfl

end PublicValueGuards

section PublicStatementGuards

example : ∀ (_ : Point) (_ : Frequency), Bool → Type :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.StateComponent

example : ∀ (_ : Point) (_ : Frequency), Bool → Type :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.FormComponent

example : ∀ (p : Point) (k : Frequency) (b : Bool),
    NormedAddCommGroup (StateComponent p k b) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.stateComponentNormedAddCommGroup

example : ∀ (p : Point) (k : Frequency) (b : Bool),
    InnerProductSpace ℝ (StateComponent p k b) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.stateComponentInnerProductSpace

example : ∀ (p : Point) (k : Frequency) (b : Bool),
    CompleteSpace (StateComponent p k b) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.stateComponentCompleteSpace

example : ∀ (p : Point) (k : Frequency) (b : Bool),
    NormedAddCommGroup (FormComponent p k b) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.formComponentNormedAddCommGroup

example : ∀ (p : Point) (k : Frequency) (b : Bool),
    InnerProductSpace ℝ (FormComponent p k b) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.formComponentInnerProductSpace

example : ∀ (p : Point) (k : Frequency) (b : Bool),
    CompleteSpace (FormComponent p k b) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.formComponentCompleteSpace

example : ∀ (_ : Point) (_ : Frequency), Type :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.X

example : ∀ (_ : Point) (_ : Frequency), Type :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.W

example : ∀ (p : Point) (k : Frequency),
    CompleteSpace (X p k) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.X_complete

example : ∀ (p : Point) (k : Frequency),
    CompleteSpace (W p k) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.W_complete

example : ∀ (p : Point) (k : Frequency),
    X p k →L[ℝ] H p k :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.velocity

example : ∀ (p : Point) (k : Frequency),
    X p k →L[ℝ] PhaseVector :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.heightEnergy

example : ∀ (p : Point) (k : Frequency),
    W p k →L[ℝ] V p k :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity

example : ∀ (p : Point) (k : Frequency),
    W p k →L[ℝ] PhaseVector :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.formHeightEnergy

example : ∀ (_ : Point) (_ : Frequency),
    ℝ :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.heightScale

example : ∀ (p : Point) (k : Frequency),
    0 < heightScale p k :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.heightScale_pos

example : ∀ (p : Point) (k : Frequency),
    heightScale p k ^ 2 = restoringWeight p k :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.heightScale_sq

example : ∀ (p : Point) (k : Frequency),
    X p k →L[ℝ] PhaseVector :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight

example : ∀ (p : Point) (k : Frequency) (_ : H p k) (_ : PhaseVector),
    X p k :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.energyState

example : ∀ (p : Point) (k : Frequency) (_ : H p k) (_ : PhaseVector),
    X p k :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.encodeState

example : ∀ (p : Point) (k : Frequency) (_ : V p k) (_ : PhaseVector),
    W p k :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.energyForm

example : ∀ (p : Point) (k : Frequency) (_ : V p k) (_ : PhaseVector),
    W p k :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm

example : ∀ (p : Point) (k : Frequency) {x y : X p k}
    (_ : velocity p k x = velocity p k y) (_ : heightEnergy p k x = heightEnergy p k y),
    x = y :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.state_ext

example : ∀ (p : Point) (k : Frequency) {x y : W p k}
    (_ : formVelocity p k x = formVelocity p k y)
    (_ : formHeightEnergy p k x = formHeightEnergy p k y),
    x = y :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.form_ext

example : ∀ (p : Point) (k : Frequency) (u : H p k) (z : PhaseVector),
    velocity p k (energyState p k u z) = u :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.velocity_energyState

example : ∀ (p : Point) (k : Frequency) (u : H p k) (z : PhaseVector),
    heightEnergy p k (energyState p k u z) = z :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.heightEnergy_energyState

example : ∀ (p : Point) (k : Frequency) (v : V p k) (z : PhaseVector),
    formVelocity p k (energyForm p k v z) = v :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity_energyForm

example : ∀ (p : Point) (k : Frequency) (v : V p k) (z : PhaseVector),
    formHeightEnergy p k (energyForm p k v z) = z :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.formHeightEnergy_energyForm

example : ∀ (p : Point) (k : Frequency) (u : H p k) (eta : PhaseVector),
    velocity p k (encodeState p k u eta) = u :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.encodeState_velocity

example : ∀ (p : Point) (k : Frequency) (u : H p k) (eta : PhaseVector),
    heightEnergy p k (encodeState p k u eta) = heightScale p k • eta :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.encodeState_heightEnergy

example : ∀ (p : Point) (k : Frequency) (u : H p k) (eta : PhaseVector),
    physicalHeight p k (encodeState p k u eta) = eta :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.encodeState_physicalHeight

example : ∀ (p : Point) (k : Frequency) (x : X p k),
    heightScale p k • physicalHeight p k x = heightEnergy p k x :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.heightEnergy_physicalHeight

example : ∀ (p : Point) (k : Frequency) (x : X p k),
    encodeState p k (velocity p k x) (physicalHeight p k x) = x :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.encodeState_decode

example : ∀ (p : Point) (k : Frequency) (x y : X p k),
    inner ℝ x y = inner ℝ (velocity p k x) (velocity p k y) +
      inner ℝ (heightEnergy p k x) (heightEnergy p k y) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.state_inner

example : ∀ (p : Point) (k : Frequency) (x : X p k),
    ‖x‖ ^ 2 = ‖velocity p k x‖ ^ 2 + ‖heightEnergy p k x‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.state_norm_sq

example : ∀ (p : Point) (k : Frequency) (x y : W p k),
    inner ℝ x y = inner ℝ (formVelocity p k x) (formVelocity p k y) +
      inner ℝ (formHeightEnergy p k x) (formHeightEnergy p k y) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.form_inner

example : ∀ (p : Point) (k : Frequency) (x : W p k),
    ‖x‖ ^ 2 = ‖formVelocity p k x‖ ^ 2 + ‖formHeightEnergy p k x‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.form_norm_sq

example : ∀ (p : Point) (k : Frequency) (u v : H p k) (eta xi : PhaseVector),
    inner ℝ (encodeState p k u eta) (encodeState p k v xi) =
      inner ℝ u v + restoringWeight p k * inner ℝ eta xi :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.encodeState_inner

example : ∀ (p : Point) (k : Frequency) (u : H p k) (eta : PhaseVector),
    ‖encodeState p k u eta‖ ^ 2 = ‖u‖ ^ 2 + restoringWeight p k * ‖eta‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.encodeState_norm_sq

example : ∀ (p : Point) (k : Frequency) (x : X p k),
    ‖x‖ ^ 2 = ‖velocity p k x‖ ^ 2 + restoringWeight p k * ‖physicalHeight p k x‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.physical_state_norm_sq

example : ∀ (p : Point) (k : Frequency),
    W p k →L[ℝ] X p k :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion

example : ∀ (p : Point) (k : Frequency) (w : W p k),
    velocity p k (stateInclusion p k w) = inclusion p k (formVelocity p k w) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_velocity

example : ∀ (p : Point) (k : Frequency) (w : W p k),
    heightEnergy p k (stateInclusion p k w) = formHeightEnergy p k w :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_heightEnergy

example : ∀ (p : Point) (k : Frequency),
    Function.Injective (stateInclusion p k) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_injective

example : ∀ (p : Point) (k : Frequency),
    DenseRange (stateInclusion p k) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_dense

example : ∀ (p : Point) (k : Frequency),
    ¬Function.Surjective (stateInclusion p k) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_not_surjective

example : ∀ (p : Point) (k : Frequency) (w : W p k),
    ‖stateInclusion p k w‖ ≤ max ‖inclusion p k‖ 1 * ‖w‖ :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_norm

example : ∀ (p : Point) (k : Frequency),
    ‖stateInclusion p k‖ ≤ max ‖inclusion p k‖ 1 :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_opNorm

example : ∀ (p : Point) (k : Frequency),
    X p k →L[ℝ] StrongDual ℝ (W p k) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.pivot

example : ∀ (p : Point) (k : Frequency) (x : X p k) (w : W p k),
    pivot p k x w = inner ℝ x (stateInclusion p k w) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.pivot_apply

example : ∀ (p : Point) (k : Frequency) (x : X p k),
    ‖pivot p k x‖ ≤ ‖stateInclusion p k‖ * ‖x‖ :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.pivot_norm_le

example : ∀ (p : Point) (k : Frequency),
    ‖pivot p k‖ = ‖stateInclusion p k‖ :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.pivot_opNorm

example : ∀ (p : Point) (k : Frequency),
    Function.Injective (pivot p k) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.pivot_injective

example : ∀ (p : Point) (k : Frequency) (x : X p k),
    ‖velocity p k x‖ ≤ ‖x‖ :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.velocity_norm

example : ∀ (p : Point) (k : Frequency) (x : X p k),
    ‖heightEnergy p k x‖ ≤ ‖x‖ :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.heightEnergy_norm

example : ∀ (p : Point) (k : Frequency) (w : W p k),
    ‖formVelocity p k w‖ ≤ ‖w‖ :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity_norm

example : ∀ (p : Point) (k : Frequency) (w : W p k),
    ‖formHeightEnergy p k w‖ ≤ ‖w‖ :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.formHeightEnergy_norm

example : ∀ (p : Point) (k : Frequency),
    W p k →L[ℝ] PhaseVector :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.formPhysicalHeight

example : ∀ (p : Point) (k : Frequency) (v : V p k) (eta : PhaseVector),
    formPhysicalHeight p k (encodeForm p k v eta) = eta :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm_physicalHeight

example : ∀ (p : Point) (k : Frequency) (v : V p k) (eta : PhaseVector),
    formVelocity p k (encodeForm p k v eta) = v :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm_velocity

example : ∀ (p : Point) (k : Frequency) (v : V p k) (eta : PhaseVector),
    formHeightEnergy p k (encodeForm p k v eta) = heightScale p k • eta :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm_heightEnergy

example : ∀ (p : Point) (k : Frequency) (w : W p k),
    encodeForm p k (formVelocity p k w) (formPhysicalHeight p k w) = w :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm_decode

example : ∀ (p : Point) (k : Frequency) (v w : V p k) (eta xi : PhaseVector),
    inner ℝ (encodeForm p k v eta) (encodeForm p k w xi) =
      inner ℝ v w + restoringWeight p k * inner ℝ eta xi :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm_inner

example : ∀ (p : Point) (k : Frequency) (v : V p k) (eta : PhaseVector),
    ‖encodeForm p k v eta‖ ^ 2 = ‖v‖ ^ 2 + restoringWeight p k * ‖eta‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm_norm_sq

example : ∀ (p : Point) (k : Frequency) (v : V p k) (eta : PhaseVector),
    stateInclusion p k (encodeForm p k v eta) = encodeState p k (inclusion p k v) eta :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_encodeForm

example : ∀ (p : Point) (k : Frequency),
    PhaseVector →L[ℝ] X p k :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.energyHeightInsert

example : ∀ (p : Point) (k : Frequency) (z : PhaseVector),
    energyHeightInsert p k z = energyState p k 0 z :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.energyHeightInsert_apply

example : ∀ (p : Point) (k : Frequency) (z : PhaseVector),
    ‖energyHeightInsert p k z‖ = ‖z‖ :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.energyHeightInsert_norm

example : ∀ (p : Point) (k : Frequency),
    PhaseVector →L[ℝ] X p k :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.physicalKinematicInsert

example : ∀ (p : Point) (k : Frequency) (zeta : PhaseVector),
    physicalKinematicInsert p k zeta = encodeState p k 0 zeta :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.physicalKinematicInsert_apply

example : ∀ (p : Point) (k : Frequency) (zeta : PhaseVector),
    ‖physicalKinematicInsert p k zeta‖ = Real.sqrt (restoringWeight p k) * ‖zeta‖ :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.physicalKinematicInsert_norm

example : ∀ (p : Point) (k : Frequency),
    H p k →L[ℝ] PhaseVector :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace

example : ∀ (p : Point) (k : Frequency) (u : H p k),
    energyNormalTrace p k u = heightScale p k • normalTrace p k u :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace_apply

example : ∀ (p : Point) (k : Frequency),
    ‖energyNormalTrace p k‖ = heightScale p k * ‖normalTrace p k‖ :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace_opNorm

example : ∀ (p : Point) (k : Frequency) (u : H p k),
    ‖energyNormalTrace p k u‖ ≤ heightScale p k * ‖normalTrace p k‖ * ‖u‖ :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace_bound

example : ∀ (p : Point) (k : Frequency),
    X p k →L[ℝ] X p k :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.coupling

example : ∀ (p : Point) (k : Frequency) (x : X p k),
    velocity p k (coupling p k x) = -(energyNormalTrace p k).adjoint (heightEnergy p k x) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.coupling_velocity

example : ∀ (p : Point) (k : Frequency) (x : X p k),
    heightEnergy p k (coupling p k x) = energyNormalTrace p k (velocity p k x) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.coupling_heightEnergy

example : ∀ (p : Point) (k : Frequency) (u : H p k) (eta : PhaseVector),
    physicalHeight p k (coupling p k (encodeState p k u eta)) = normalTrace p k u :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.coupling_physical_height

example : ∀ (p : Point) (k : Frequency) (u test : H p k) (eta : PhaseVector),
    inner ℝ (velocity p k (coupling p k (encodeState p k u eta))) test =
      -(restoringWeight p k * inner ℝ eta (normalTrace p k test)) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.coupling_physical_restoring

example : ∀ (p : Point) (k : Frequency) (x y : X p k),
    inner ℝ (coupling p k x) y = -inner ℝ x (coupling p k y) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.coupling_skew

example : ∀ (p : Point) (k : Frequency) (x : X p k),
    inner ℝ (coupling p k x) x = 0 :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.coupling_inner_self

example : ∀ (p : Point) (k : Frequency),
    W p k →L[ℝ] StrongDual ℝ (W p k) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm

example : ∀ (p : Point) (k : Frequency) (z q : W p k),
    coupledForm p k z q = inner ℝ (formVelocity p k z) (formVelocity p k q) +
      inner ℝ (formHeightEnergy p k z) (energyNormalTrace p k (inclusion p k (formVelocity p k q))) -
      inner ℝ (energyNormalTrace p k (inclusion p k (formVelocity p k z))) (formHeightEnergy p k q) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm_apply

example : ∀ (p : Point) (k : Frequency) (z : W p k),
    coupledForm p k z z = ‖formVelocity p k z‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm_self

example : ∀ (p : Point) (k : Frequency) (z q : W p k),
    |coupledForm p k z q| ≤ ‖coupledForm p k‖ * ‖z‖ * ‖q‖ :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm_bound

example : ∀ (p : Point) (k : Frequency),
    W p k →L[ℝ] StrongDual ℝ (W p k) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.shiftedForm

example : ∀ (p : Point) (k : Frequency) (z : W p k),
    shiftedForm p k z z = ‖formVelocity p k z‖ ^ 2 + ‖stateInclusion p k z‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.shiftedForm_self

example : ∀ (p : Point) (k : Frequency) (z : W p k),
    ‖z‖ ^ 2 ≤ shiftedForm p k z z :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.shiftedForm_coercive

example : ∀ (p : Point) (k : Frequency) (z : PhaseVector),
    coupledForm p k (energyForm p k 0 z) (energyForm p k 0 z) = 0 :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.surface_only_form_self

example : ∀ (p : Point) (k : Frequency),
    ¬∃ alpha : ℝ, 0 < alpha ∧ ∀ w : W p k, alpha * ‖w‖ ^ 2 ≤ coupledForm p k w w :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm_not_coercive

example : ∀ (p : Point) (k : Frequency),
    StrongDual ℝ (V p k) →L[ℝ] StrongDual ℝ (W p k) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert

example : ∀ (p : Point) (k : Frequency) (r : StrongDual ℝ (V p k)) (w : W p k),
    momentumInsert p k r w = r (formVelocity p k w) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert_apply

example : ∀ (p : Point) (k : Frequency) (r : StrongDual ℝ (V p k)),
    ‖momentumInsert p k r‖ ≤ ‖r‖ :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert_norm_le

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (_ : waveNumber k = 1),
    X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k ≃ₗᵢ[ℝ] FreeSurfaceStateSpace.X p :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (_ : waveNumber k = 1),
    W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k ≃ₗᵢ[ℝ] FreeSurfaceStateSpace.W p :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (x : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    FreeSurfaceStateSpace.velocity p (stateUnit p k unit x) = energyUnit p k unit (velocity (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k x) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit_velocity

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (x : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    FreeSurfaceStateSpace.heightEnergy p (stateUnit p k unit x) = heightEnergy (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k x :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit_heightEnergy

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (w : W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    FreeSurfaceStateSpace.formVelocity p (formStateUnit p k unit w) = formUnit p k unit (formVelocity (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k w) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit_velocity

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (w : W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    FreeSurfaceStateSpace.formHeightEnergy p (formStateUnit p k unit w) = formHeightEnergy (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k w :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit_heightEnergy

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (_ : waveNumber k = 1),
    heightScale (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k = FreeSurfaceStateSpace.heightScale p :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.heightScale_unit

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (x : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    FreeSurfaceStateSpace.physicalHeight p (stateUnit p k unit x) = physicalHeight (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k x :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight_unit

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (w : W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    FreeSurfaceStateSpace.formPhysicalHeight p (formStateUnit p k unit w) = formPhysicalHeight (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k w :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.formPhysicalHeight_unit

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (u : H (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) (z : PhaseVector),
    stateUnit p k unit (energyState (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k u z) = FreeSurfaceStateSpace.energyState p (energyUnit p k unit u) z :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit_energyState

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (v : V (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) (z : PhaseVector),
    formStateUnit p k unit (energyForm (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k v z) = FreeSurfaceStateSpace.energyForm p (formUnit p k unit v) z :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit_energyForm

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (u : H (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) (eta : PhaseVector),
    stateUnit p k unit (encodeState (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k u eta) = FreeSurfaceStateSpace.encodeState p (energyUnit p k unit u) eta :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit_encodeState

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (v : V (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) (eta : PhaseVector),
    formStateUnit p k unit (encodeForm (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k v eta) = FreeSurfaceStateSpace.encodeForm p (formUnit p k unit v) eta :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit_encodeForm

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (w : W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    stateUnit p k unit (stateInclusion (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k w) = FreeSurfaceStateSpace.stateInclusion p (formStateUnit p k unit w) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_unit

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (u : H (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    FreeSurfaceStateSpace.energyNormalTrace p (energyUnit p k unit u) = energyNormalTrace (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k u :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace_unit

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (z : PhaseVector),
    energyUnit p k unit ((energyNormalTrace (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k).adjoint z) =
      (FreeSurfaceStateSpace.energyNormalTrace p).adjoint z :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace_adjoint_unit

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (x : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    stateUnit p k unit (coupling (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k x) = FreeSurfaceStateSpace.coupling p (stateUnit p k unit x) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.coupling_unit

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (x : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) (w : W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    FreeSurfaceStateSpace.pivot p (stateUnit p k unit x) (formStateUnit p k unit w) = pivot (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k x w :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.pivot_unit_eval

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (v w : W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    FreeSurfaceStateSpace.coupledForm p (formStateUnit p k unit v) (formStateUnit p k unit w) =
      coupledForm (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k v w :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm_unit_eval

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (_ : waveNumber k = 1),
    StrongDual ℝ (FreeSurfaceHilbert.V p) →L[ℝ] StrongDual ℝ (V (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.unitLoadPullback

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (r : StrongDual ℝ (FreeSurfaceHilbert.V p)) (v : V (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    unitLoadPullback p k unit r v = r (formUnit p k unit v) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.unitLoadPullback_apply

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (r : StrongDual ℝ (FreeSurfaceHilbert.V p)),
    ‖unitLoadPullback p k unit r‖ = ‖r‖ :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.unitLoadPullback_norm

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (_ : waveNumber k = 1),
    StrongDual ℝ (FreeSurfaceStateSpace.W p) →L[ℝ] StrongDual ℝ (W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.unitFormDualPullback

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (r : StrongDual ℝ (FreeSurfaceStateSpace.W p)) (w : W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    unitFormDualPullback p k unit r w = r (formStateUnit p k unit w) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.unitFormDualPullback_apply

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (x : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    unitFormDualPullback p k unit (FreeSurfaceStateSpace.pivot p (stateUnit p k unit x)) = pivot (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k x :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.pivot_unit

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (w : W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    unitFormDualPullback p k unit (FreeSurfaceStateSpace.coupledForm p (formStateUnit p k unit w)) =
      coupledForm (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k w :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm_unit

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (r : StrongDual ℝ (FreeSurfaceHilbert.V p)),
    unitFormDualPullback p k unit (FreeSurfaceStateSpace.momentumInsert p r) =
      momentumInsert (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k (unitLoadPullback p k unit r) :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert_unit

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (zeta : PhaseVector),
    stateUnit p k unit (physicalKinematicInsert (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k zeta) = FreeSurfaceStateSpace.physicalKinematicInsert p zeta :=
  @Navier.Semantics.FreeSurfaceModeStateSpace.physicalKinematicInsert_unit

example : Point :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint

example : ∀ (p : Point) (k : Frequency),
    CompleteSpace (X p k) ∧ CompleteSpace (W p k) :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.complete_modal_state_and_form

example : ∀ (p : Point) (k : Frequency),
    Continuous (stateInclusion p k) ∧ DenseRange (stateInclusion p k) ∧
      Function.Injective (stateInclusion p k) ∧ ¬Function.Surjective (stateInclusion p k) ∧
      Function.Injective (pivot p k) :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.modal_inclusion_is_dense_injective_and_proper

example : ∀ (p : Point) (k : Frequency) (x : X p k) (u : H p k),
    ‖stateInclusion p k‖ ≤ max ‖inclusion p k‖ 1 ∧
      ‖pivot p k‖ = ‖stateInclusion p k‖ ∧
      ‖pivot p k x‖ ≤ ‖stateInclusion p k‖ * ‖x‖ ∧
      ‖energyNormalTrace p k u‖ ≤ heightScale p k * ‖normalTrace p k‖ * ‖u‖ :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.modal_bounds_use_actual_operator_norms

example : ∀ (p : Point),
    restoringWeight p diagonal = p.1.density * p.1.gravity + 2 * p.1.surfaceTension :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.diagonal_restoring_is_density_gravity_plus_twice_tension

example : ‖encodeState nominalPoint diagonal 0 (WithLp.toLp 2 ![(1 : ℝ), -1])‖ ^ 2 = 6 :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.diagonal_signed_joint_height_weight

example : ‖encodeState nominalPoint doubleX 0 (WithLp.toLp 2 ![(1 : ℝ), -1])‖ ^ 2 = 10 :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.double_signed_joint_height_weight

example : ∀ (p : Point) (b : Fin 2 → L2) (eta : PhaseVector),
    physicalHeight p diagonal (coupling p diagonal
      (encodeState p diagonal (energyData p diagonal ![one, -one] b) eta)) =
        WithLp.toLp 2 ![(1 : ℝ), -1] :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.signed_joint_kinematic_trace_ignores_transverse

example : ∀ (p : Point) (u : H p diagonal) (b : Fin 2 → L2),
    inner ℝ (velocity p diagonal (coupling p diagonal
      (encodeState p diagonal u (WithLp.toLp 2 ![(1 : ℝ), -1]))))
      (energyData p diagonal ![one, -one] b) = -(2 * restoringWeight p diagonal) :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.signed_joint_restoring_has_negative_sign

example : ∀ (p : Point) (k : Frequency) (x y : X p k),
    inner ℝ (coupling p k x) y = -inner ℝ x (coupling p k y) ∧
      inner ℝ (coupling p k x) x = 0 :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.skew_coupling_cancels_joint_energy

example : ∀ (p : Point) (k : Frequency) (w : W p k),
    coupledForm p k w w = ‖formVelocity p k w‖ ^ 2 ∧
      ‖w‖ ^ 2 ≤ coupledForm p k w w + ‖stateInclusion p k w‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.form_self_and_shifted_bound_do_not_need_contractivity

example : ∀ (p : Point) (k : Frequency) (z : PhaseVector),
    coupledForm p k (energyForm p k 0 z) (energyForm p k 0 z) = 0 ∧
      ¬∃ alpha : ℝ, 0 < alpha ∧ ∀ w : W p k, alpha * ‖w‖ ^ 2 ≤ coupledForm p k w w :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.pure_height_prevents_unshifted_coercivity

example : ∀ (p : Point) (k : Frequency)
    (r : StrongDual ℝ (V p k)) (v : V p k) (z : PhaseVector),
    momentumInsert p k r (energyForm p k v z) = r v ∧
      momentumInsert p k r (energyForm p k 0 z) = 0 ∧ ‖momentumInsert p k r‖ ≤ ‖r‖ :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.momentum_insertion_uses_only_velocity_dual

example : ∀ (p : Point) (k : Frequency)
    (zeta : PhaseVector),
    physicalHeight p k (physicalKinematicInsert p k zeta) = zeta ∧
      ‖physicalKinematicInsert p k zeta‖ = Real.sqrt (restoringWeight p k) * ‖zeta‖ :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.physical_kinematic_insertion_preserves_signed_joint_height

example : ∀ (p : Point) (eta : PhaseVector),
    ∃ x : X p doubleX, physicalHeight p doubleX x = eta ∧
      transverseValue p doubleX (velocity p doubleX x) 0 = one ∧
      normalTrace p doubleX (velocity p doubleX x) = 0 ∧
      x ∉ (stateInclusion p doubleX).range :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.arbitrary_transverse_initial_state_is_not_a_form_lift

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint)
    (x : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX) (y : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY),
    FreeSurfaceStateSpace.physicalHeight p (stateUnit p unitX unitX_waveNumber x) = physicalHeight (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX x ∧
      FreeSurfaceStateSpace.physicalHeight p (stateUnit p unitY unitY_waveNumber y) = physicalHeight (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY y :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.both_unit_directions_preserve_physical_height

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint)
    (u : H (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX) (v : H (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY),
    stateUnit p unitX unitX_waveNumber (encodeState (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX u (WithLp.toLp 2 ![(1 : ℝ), -1])) =
      FreeSurfaceStateSpace.encodeState p (energyUnit p unitX unitX_waveNumber u) (WithLp.toLp 2 ![(1 : ℝ), -1]) ∧
    stateUnit p unitY unitY_waveNumber (encodeState (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY v (WithLp.toLp 2 ![(1 : ℝ), -1])) =
      FreeSurfaceStateSpace.encodeState p (energyUnit p unitY unitY_waveNumber v) (WithLp.toLp 2 ![(1 : ℝ), -1]) :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.both_unit_directions_preserve_signed_encoded_states

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint)
    (d b : Fin 2 → L2) (eta : PhaseVector),
    stateUnit p unitY unitY_waveNumber (encodeState (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY (energyData (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY d b) eta) =
      FreeSurfaceStateSpace.encodeState p (FreeSurfaceHilbert.energyData p d b) eta :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.unit_velocity_and_form_bridge_preserves_full_transverse_data

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint)
    (w v : W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY) (x : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY),
    stateUnit p unitY unitY_waveNumber (stateInclusion (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY w) =
      FreeSurfaceStateSpace.stateInclusion p (formStateUnit p unitY unitY_waveNumber w) ∧
    FreeSurfaceStateSpace.pivot p (stateUnit p unitY unitY_waveNumber x)
      (formStateUnit p unitY unitY_waveNumber w) = pivot (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY x w ∧
    FreeSurfaceStateSpace.coupledForm p (formStateUnit p unitY unitY_waveNumber w)
      (formStateUnit p unitY unitY_waveNumber v) = coupledForm (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY w v :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.unit_form_inclusion_pivot_and_bilinear_form_commute

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (x : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX),
    FreeSurfaceStateSpace.energyNormalTrace p (energyUnit p unitX unitX_waveNumber (velocity (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX x)) =
      energyNormalTrace (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX (velocity (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX x) ∧
    stateUnit p unitX unitX_waveNumber (coupling (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX x) =
      FreeSurfaceStateSpace.coupling p (stateUnit p unitX unitX_waveNumber x) :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.unit_trace_and_skew_operator_commute

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint)
    (r : StrongDual ℝ (FreeSurfaceHilbert.V p)) (w : W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY),
    unitLoadPullback p unitY unitY_waveNumber r (formVelocity (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY w) =
      r (FreeSurfaceStateSpace.formVelocity p (formStateUnit p unitY unitY_waveNumber w)) ∧
    ‖unitLoadPullback p unitY unitY_waveNumber r‖ = ‖r‖ ∧
    unitFormDualPullback p unitY unitY_waveNumber (FreeSurfaceStateSpace.momentumInsert p r) =
      momentumInsert (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY (unitLoadPullback p unitY unitY_waveNumber r) :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.actual_dual_load_pullback_commutes_without_identifying_duals

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (zeta : PhaseVector),
    stateUnit p unitY unitY_waveNumber (physicalKinematicInsert (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY zeta) =
      FreeSurfaceStateSpace.physicalKinematicInsert p zeta :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.unit_physical_kinematic_insertion_commutes

example : ∀ (p : Point) (k : Frequency),
    k.wavevector ≠ 0 ∧ waveNumber k ≠ 0 ∧ heightScale p k ≠ 0 :=
  @Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.no_zero_frequency_reaches_reciprocals

end PublicStatementGuards

end
end Navier.Semantics.FreeSurfaceModeStateSpaceRegressions

-- Exact public declaration axiom guards.

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.StateComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.StateComponent

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.FormComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.FormComponent

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.stateComponentNormedAddCommGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.stateComponentNormedAddCommGroup

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.stateComponentInnerProductSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.stateComponentInnerProductSpace

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.stateComponentCompleteSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.stateComponentCompleteSpace

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.formComponentNormedAddCommGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.formComponentNormedAddCommGroup

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.formComponentInnerProductSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.formComponentInnerProductSpace

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.formComponentCompleteSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.formComponentCompleteSpace

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.X

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.W

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.X_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.X_complete

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.W_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.W_complete

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.velocity

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.heightEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.heightEnergy

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.formHeightEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.formHeightEnergy

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.heightScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.heightScale

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.heightScale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.heightScale_pos

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.heightScale_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.heightScale_sq

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.energyState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.energyState

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.encodeState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.encodeState

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.energyForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.energyForm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.state_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.state_ext

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.form_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.form_ext

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.velocity_energyState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.velocity_energyState

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.heightEnergy_energyState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.heightEnergy_energyState

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity_energyForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity_energyForm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.formHeightEnergy_energyForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.formHeightEnergy_energyForm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.encodeState_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.encodeState_velocity

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.encodeState_heightEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.encodeState_heightEnergy

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.encodeState_physicalHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.encodeState_physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.heightEnergy_physicalHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.heightEnergy_physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.encodeState_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.encodeState_decode

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.state_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.state_inner

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.state_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.state_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.form_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.form_inner

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.form_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.form_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.encodeState_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.encodeState_inner

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.encodeState_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.encodeState_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.physical_state_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.physical_state_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_velocity

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_heightEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_heightEnergy

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_injective

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_dense

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_not_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_not_surjective

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_norm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_opNorm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.pivot

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.pivot_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.pivot_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.pivot_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.pivot_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.pivot_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.pivot_opNorm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.pivot_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.pivot_injective

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.velocity_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.velocity_norm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.heightEnergy_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.heightEnergy_norm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity_norm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.formHeightEnergy_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.formHeightEnergy_norm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.formPhysicalHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.formPhysicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm_physicalHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm_physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm_velocity

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm_heightEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm_heightEnergy

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm_decode

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm_inner

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_encodeForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_encodeForm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.energyHeightInsert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.energyHeightInsert

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.energyHeightInsert_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.energyHeightInsert_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.energyHeightInsert_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.energyHeightInsert_norm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.physicalKinematicInsert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.physicalKinematicInsert

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.physicalKinematicInsert_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.physicalKinematicInsert_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.physicalKinematicInsert_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.physicalKinematicInsert_norm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace_opNorm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.coupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.coupling

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.coupling_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.coupling_velocity

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.coupling_heightEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.coupling_heightEnergy

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.coupling_physical_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.coupling_physical_height

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.coupling_physical_restoring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.coupling_physical_restoring

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.coupling_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.coupling_skew

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.coupling_inner_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.coupling_inner_self

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm_self

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.shiftedForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.shiftedForm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.shiftedForm_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.shiftedForm_self

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.shiftedForm_coercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.shiftedForm_coercive

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.surface_only_form_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.surface_only_form_self

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm_not_coercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm_not_coercive

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit_velocity

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit_heightEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit_heightEnergy

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit_velocity

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit_heightEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit_heightEnergy

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.heightScale_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.heightScale_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.formPhysicalHeight_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.formPhysicalHeight_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit_energyState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit_energyState

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit_energyForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit_energyForm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit_encodeState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit_encodeState

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit_encodeForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit_encodeForm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace_adjoint_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace_adjoint_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.coupling_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.coupling_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.pivot_unit_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.pivot_unit_eval

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm_unit_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm_unit_eval

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.unitLoadPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.unitLoadPullback

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.unitLoadPullback_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.unitLoadPullback_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.unitLoadPullback_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.unitLoadPullback_norm

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.unitFormDualPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.unitFormDualPullback

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.unitFormDualPullback_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.unitFormDualPullback_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.pivot_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.pivot_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.physicalKinematicInsert_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.physicalKinematicInsert_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.complete_modal_state_and_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.complete_modal_state_and_form

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.modal_inclusion_is_dense_injective_and_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.modal_inclusion_is_dense_injective_and_proper

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.modal_bounds_use_actual_operator_norms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.modal_bounds_use_actual_operator_norms

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.diagonal_restoring_is_density_gravity_plus_twice_tension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.diagonal_restoring_is_density_gravity_plus_twice_tension

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.diagonal_signed_joint_height_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.diagonal_signed_joint_height_weight

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.double_signed_joint_height_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.double_signed_joint_height_weight

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.signed_joint_kinematic_trace_ignores_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.signed_joint_kinematic_trace_ignores_transverse

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.signed_joint_restoring_has_negative_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.signed_joint_restoring_has_negative_sign

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.skew_coupling_cancels_joint_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.skew_coupling_cancels_joint_energy

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.form_self_and_shifted_bound_do_not_need_contractivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.form_self_and_shifted_bound_do_not_need_contractivity

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.pure_height_prevents_unshifted_coercivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.pure_height_prevents_unshifted_coercivity

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.momentum_insertion_uses_only_velocity_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.momentum_insertion_uses_only_velocity_dual

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.physical_kinematic_insertion_preserves_signed_joint_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.physical_kinematic_insertion_preserves_signed_joint_height

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.arbitrary_transverse_initial_state_is_not_a_form_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.arbitrary_transverse_initial_state_is_not_a_form_lift

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.both_unit_directions_preserve_physical_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.both_unit_directions_preserve_physical_height

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.both_unit_directions_preserve_signed_encoded_states' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.both_unit_directions_preserve_signed_encoded_states

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.unit_velocity_and_form_bridge_preserves_full_transverse_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.unit_velocity_and_form_bridge_preserves_full_transverse_data

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.unit_form_inclusion_pivot_and_bilinear_form_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.unit_form_inclusion_pivot_and_bilinear_form_commute

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.unit_trace_and_skew_operator_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.unit_trace_and_skew_operator_commute

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.actual_dual_load_pullback_commutes_without_identifying_duals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.actual_dual_load_pullback_commutes_without_identifying_duals

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.unit_physical_kinematic_insertion_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.unit_physical_kinematic_insertion_commutes

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.no_zero_frequency_reaches_reciprocals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.no_zero_frequency_reaches_reciprocals
