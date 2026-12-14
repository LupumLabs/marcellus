import Navier.Semantics.FreeSurfaceWeakStability
import Navier.Semantics.FreeSurfaceTimeRegularizationRegressions

/-! Signed channels, actual weak histories and ordered stability bounds. -/

namespace Navier.Semantics.FreeSurfaceWeakStabilityRegressions

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace
open FreeSurfaceCellCertificate FreeSurfacePhysical FreeSurfaceWeakEnergy
open FreeSurfaceTimeRegularization FreeSurfaceTimeRegularizationRegressions FreeSurfaceWeakStability
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private theorem continuous_memL2 {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (hf : Continuous f) : MemLp f 2 (timeMeasure a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound (hf.continuousOn.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bound t ht

theorem signed_physical_pairing (p : Point) (v : V p) (eta zeta : PhaseVector)
    (r : StrongDual ℝ (V p)) (t : ℝ) :
    coupledDerivative p (fun _ => encodeForm p v eta) (fun _ => r) (fun _ => zeta) t
        (encodeForm p v eta) = -‖v‖ ^ 2 + r v - kappa p.1 * inner ℝ zeta eta := by
  rw [coupledDerivative_pairing, encodeForm_velocity, stateInclusion_encodeForm,
    physicalKinematicInsert_apply, encodeState_inner, inner_zero_left, zero_add]

theorem signed_two_phase_kinematic_work (p : Point) :
    coupledDerivative p (fun _ => encodeForm p 0 (WithLp.toLp 2 ![3, 4]))
      (fun _ => 0) (fun _ => WithLp.toLp 2 ![5, -2]) 0
      (encodeForm p 0 (WithLp.toLp 2 ![3, 4])) = -7 * kappa p.1 := by
  rw [signed_physical_pairing]
  norm_num [PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem joint_phase_kinematic_norm (p : Point) :
    ‖physicalKinematicInsert p (WithLp.toLp 2 ![3, 4])‖ = 5 * Real.sqrt (kappa p.1) := by
  have size : ‖(WithLp.toLp 2 ![3, 4] : PhaseVector)‖ = 5 := by
    have square : ‖(WithLp.toLp 2 ![3, 4] : PhaseVector)‖ ^ 2 = 25 := by
      norm_num [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![3, 4] : PhaseVector)]
  rw [physicalKinematicInsert_norm, size, mul_comm]

theorem quarter_square_doubles_to_half (y : ℝ) :
    2 * (-(y / 2) ^ 2 + y * (y / 2)) = y ^ 2 / 2 := by ring

theorem scalar_zero_initial_kinematic_gain_is_exact :
    |(1 : ℝ)| ≤ Real.sqrt 0 + (∫ _x in (0 : ℝ)..1, (1 : ℝ)) ∧
      |(1 : ℝ)| = (∫ _x in (0 : ℝ)..1, (1 : ℝ)) := by
  have energy : ∀ t ∈ Icc (0 : ℝ) 1, |t| ^ 2 ≤ 0 + 2 * ∫ x in (0 : ℝ)..t, 1 * |x| := by
    intro t ht
    have integral : (∫ x in (0 : ℝ)..t, 1 * |x|) = ∫ x in (0 : ℝ)..t, x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le ht.1] at hx
      change 1 * |x| = x
      rw [one_mul, abs_of_nonneg hx.1]
    rw [integral, integral_id, abs_of_nonneg ht.1]
    nlinarith
  have bound := scalar_mixed_comparison (a := 0) (b := 1) (A := 0) (by norm_num)
    (fun t => |t|) (fun _ => 1) continuous_abs.continuousOn abs_nonneg (fun _ => by norm_num)
    intervalIntegrable_const le_rfl energy
  exact ⟨bound, by norm_num⟩

theorem reversed_kinematic_integral_is_negative (p : Point) (zeta : PhaseVector)
    (nonzero : zeta ≠ 0) :
    (∫ _x in (1 : ℝ)..0, ‖physicalKinematicInsert p zeta‖) = -‖physicalKinematicInsert p zeta‖ ∧
      (∫ _x in (1 : ℝ)..0, ‖physicalKinematicInsert p zeta‖) < 0 := by
  have positive : 0 < ‖physicalKinematicInsert p zeta‖ := by
    rw [physicalKinematicInsert_norm]
    exact mul_pos (heightScale_pos p) (norm_pos_iff.mpr nonzero)
  have value : (∫ _x in (1 : ℝ)..0, ‖physicalKinematicInsert p zeta‖) =
      -‖physicalKinematicInsert p zeta‖ := by
    rw [intervalIntegral.integral_const]
    norm_num
  exact ⟨value, value.trans_lt (neg_neg_of_pos positive)⟩

def affineMomentum (p : Point) (v : V p) (z : PhaseVector) (t : ℝ) : StrongDual ℝ (V p) :=
  (innerSL ℝ (inclusion p v)).comp (inclusion p) +
    t • (innerSL ℝ v + (innerSL ℝ z).comp ((energyNormalTrace p).comp (inclusion p)))

def affineKinematic (p : Point) (v : V p) (z : PhaseVector) (t : ℝ) : PhaseVector :=
  t • normalTrace p (inclusion p v) - (heightScale p)⁻¹ • z

theorem affine_coupledDerivative_is_actual_mass_derivative (p : Point) (v : V p)
    (z : PhaseVector) (t : ℝ) :
    coupledDerivative p (fun s => s • energyForm p v z) (affineMomentum p v z)
      (affineKinematic p v z) t = formPivot p (energyForm p v z) := by
  apply ContinuousLinearMap.ext
  intro q
  simp only [coupledDerivative, sub_apply, add_apply, neg_apply, coupledForm_apply,
    map_smul, formVelocity_energyForm, formHeightEnergy_energyForm, momentumInsert_apply,
    affineMomentum, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, pivot_apply,
    physicalKinematicInsert_apply, encodeState_velocity, encodeState_heightEnergy,
    state_inner, stateInclusion_velocity, stateInclusion_heightEnergy,
    inner_zero_left, zero_add, formPivot_apply,
    real_inner_smul_left, affineKinematic, smul_sub, smul_smul,
    mul_inv_cancel₀ (heightScale_pos p).ne', one_smul, inner_sub_left]
  simp only [energyNormalTrace_apply, real_inner_smul_left, inner_smul_right]
  ring

theorem affine_history_has_original_coupled_weak_identity (p : Point) {a b : ℝ}
    (hab : a < b) (v : V p) (z : PhaseVector) :
    HasWeakTimeDerivative p a b (fun t => t • energyForm p v z)
      (coupledDerivative p (fun t => t • energyForm p v z) (affineMomentum p v z)
        (affineKinematic p v z)) := by
  have same : coupledDerivative p (fun t => t • energyForm p v z) (affineMomentum p v z)
      (affineKinematic p v z) = (fun _ => formPivot p (energyForm p v z)) := by
    funext t
    exact affine_coupledDerivative_is_actual_mass_derivative p v z t
  rw [same]
  exact affine_form_history_has_actual_weak_derivative p hab _

theorem affine_history_calls_actual_mixed_stability (p : Point) {a b : ℝ}
    (hab : a < b) (v : V p) (z : PhaseVector) :
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (t • energyForm p v z)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        ‖U t‖ ≤ Real.sqrt (‖U s‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖affineMomentum p v z x‖ ^ 2) +
          ∫ x in s..t, ‖physicalKinematicInsert p (affineKinematic p v z x)‖) ∧
      (∀ Q : ℝ → X p, ContinuousOn Q (Icc a b) →
        (Q =ᵐ[timeMeasure a b] fun t => stateInclusion p (t • energyForm p v z)) → EqOn Q U (Icc a b)) := by
  apply weak_stability p hab
  · exact continuous_memL2 (continuous_id.smul continuous_const)
  · exact continuous_memL2 (by unfold affineMomentum; fun_prop)
  · exact continuous_memL2 (by unfold affineKinematic; fun_prop)
  · exact affine_history_has_original_coupled_weak_identity p hab v z

theorem zero_history_calls_actual_stability (p : Point) {a b : ℝ} (hab : a < b) :
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧ EqOn U 0 (Icc a b) := by
  have weak : HasWeakTimeDerivative p a b (fun _ => (0 : W p))
      (coupledDerivative p (fun _ => 0) (fun _ => 0) (fun _ => 0)) := by
    intro theta _ _ _
    simp [coupledDerivative]
  obtain ⟨U, continuousU, aeU, _, unique⟩ := weak_stability p hab (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (memLp_const _) (memLp_const _) (memLp_const _) weak
  have zeroEq : EqOn (fun _ => (0 : X p)) U (Icc a b) :=
    unique _ continuousOn_const (by simp only [map_zero]; exact Filter.EventuallyEq.rfl)
  exact ⟨U, continuousU, zeroEq.symm⟩

theorem initial_endpoint_is_arbitrary_X (p : Point) {a b : ℝ} (hab : a < b)
    (u : ℝ → W p) (r : ℝ → StrongDual ℝ (V p)) (zeta : ℝ → PhaseVector)
    (hu : MemLp u 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (hzeta : MemLp zeta 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u (coupledDerivative p u r zeta)) :
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      ∀ initial : X p, U a = initial → ∀ t ∈ Icc a b,
        ‖U t‖ ≤ Real.sqrt (‖initial‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in a..t, ‖r x‖ ^ 2) +
          ∫ x in a..t, ‖physicalKinematicInsert p (zeta x)‖ := by
  obtain ⟨U, continuousU, _, bound, _⟩ := weak_stability p hab u r zeta hu hr hzeta weak
  refine ⟨U, continuousU, ?_⟩
  intro initial same t ht
  simpa only [same] using bound a ⟨le_rfl, hab.le⟩ t ht ht.1

theorem same_reference_jump_has_negative_sign_and_unit_bound (p : Point)
    (reference before after : X p) :
    (reference - after) - (reference - before) = -(after - before) ∧
      ‖reference - after‖ ≤ ‖reference - before‖ + ‖after - before‖ :=
  ⟨same_reference_jump p reference before after, same_reference_jump_bound p reference before after⟩

theorem zero_age_jump_cannot_have_smaller_coefficient (p : Point) (jump : X p)
    (nonzero : jump ≠ 0) (coefficient : ℝ) (smaller : coefficient < 1) :
    ¬‖(0 : X p) - jump‖ ≤ coefficient * ‖jump‖ := by
  simp only [zero_sub, norm_neg]
  have positive := norm_pos_iff.mpr nonzero
  nlinarith

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ (p : Point) (u : ℝ → W p) (r : ℝ → StrongDual ℝ (V p))
    (zeta : ℝ → PhaseVector) (t : ℝ),
    StrongDual ℝ (W p) :=
  @Navier.Semantics.FreeSurfaceWeakStability.coupledDerivative

example : ∀ (p : Point) (a b : ℝ)
    (u : ℝ → W p) (r : ℝ → StrongDual ℝ (V p)) (zeta : ℝ → PhaseVector)
    (hu : MemLp u 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (hzeta : MemLp zeta 2 (timeMeasure a b)),
    MemLp (coupledDerivative p u r zeta) 2 (timeMeasure a b) :=
  @Navier.Semantics.FreeSurfaceWeakStability.coupledDerivative_memL2

example : ∀ (p : Point) (u : ℝ → W p)
    (r : ℝ → StrongDual ℝ (V p)) (zeta : ℝ → PhaseVector) (t : ℝ),
    coupledDerivative p u r zeta t (u t) = -‖formVelocity p (u t)‖ ^ 2 +
      r t (formVelocity p (u t)) -
        inner ℝ (physicalKinematicInsert p (zeta t)) (stateInclusion p (u t)) :=
  @Navier.Semantics.FreeSurfaceWeakStability.coupledDerivative_pairing

example : ∀ (p : Point) (u : ℝ → W p)
    (r : ℝ → StrongDual ℝ (V p)) (zeta : ℝ → PhaseVector) (t : ℝ),
    coupledDerivative p u r zeta t (u t) ≤ ‖r t‖ ^ 2 / 4 +
      ‖physicalKinematicInsert p (zeta t)‖ * ‖stateInclusion p (u t)‖ :=
  @Navier.Semantics.FreeSurfaceWeakStability.coupledDerivative_pairing_bound

example : ∀ {a b A : ℝ} (hab : a ≤ b)
    (N h : ℝ → ℝ) (continuousN : ContinuousOn N (Icc a b))
    (nonnegativeN : ∀ t, 0 ≤ N t) (nonnegativeH : ∀ t, 0 ≤ h t)
    (integrableH : IntervalIntegrable h volume a b) (nonnegativeA : 0 ≤ A)
    (energy : ∀ t ∈ Icc a b, (N t) ^ 2 ≤ A + 2 * ∫ x in a..t, h x * N x),
    N b ≤ Real.sqrt A + ∫ x in a..b, h x :=
  @Navier.Semantics.FreeSurfaceWeakStability.scalar_mixed_comparison

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    (u : ℝ → W p) (r : ℝ → StrongDual ℝ (V p)) (zeta : ℝ → PhaseVector)
    (hu : MemLp u 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (hzeta : MemLp zeta 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u (coupledDerivative p u r zeta)),
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        ‖U t‖ ≤ Real.sqrt (‖U s‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
          ∫ x in s..t, ‖physicalKinematicInsert p (zeta x)‖) ∧
      (∀ Q : ℝ → X p, ContinuousOn Q (Icc a b) →
        (Q =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) → EqOn Q U (Icc a b)) :=
  @Navier.Semantics.FreeSurfaceWeakStability.weak_stability

example : ∀ (p : Point) (zeta : ℝ → PhaseVector) (s t : ℝ),
    (∫ x in s..t, ‖physicalKinematicInsert p (zeta x)‖) =
      Real.sqrt (FreeSurfacePhysical.kappa p.1) * ∫ x in s..t, ‖zeta x‖ :=
  @Navier.Semantics.FreeSurfaceWeakStability.kinematic_integral_physical

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    (u : ℝ → W p) (r : ℝ → StrongDual ℝ (V p))
    (hu : MemLp u 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u (coupledDerivative p u r (fun _ => 0))),
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        ‖U t‖ ^ 2 ≤ ‖U s‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) ∧
      (∀ Q : ℝ → X p, ContinuousOn Q (Icc a b) →
        (Q =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) → EqOn Q U (Icc a b)) :=
  @Navier.Semantics.FreeSurfaceWeakStability.pure_momentum_stability

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    (u : ℝ → W p) (r : ℝ → StrongDual ℝ (V p))
    (hu : MemLp u 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u (coupledDerivative p u r (fun _ => 0))),
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → U s = 0 →
        ‖U t‖ ≤ (1 / Real.sqrt 2) * Real.sqrt (∫ x in s..t, ‖r x‖ ^ 2)) ∧
      (∀ Q : ℝ → X p, ContinuousOn Q (Icc a b) →
        (Q =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) → EqOn Q U (Icc a b)) :=
  @Navier.Semantics.FreeSurfaceWeakStability.zero_start_momentum_gain

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    (u : ℝ → W p) (zeta : ℝ → PhaseVector)
    (hu : MemLp u 2 (timeMeasure a b)) (hzeta : MemLp zeta 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u (coupledDerivative p u (fun _ => 0) zeta)),
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        ‖U t‖ ≤ ‖U s‖ + ∫ x in s..t, ‖physicalKinematicInsert p (zeta x)‖) ∧
      (∀ Q : ℝ → X p, ContinuousOn Q (Icc a b) →
        (Q =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) → EqOn Q U (Icc a b)) :=
  @Navier.Semantics.FreeSurfaceWeakStability.kinematic_only_stability

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    (u : ℝ → W p) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u (fun t => -coupledForm p (u t))),
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖U t‖ ≤ ‖U s‖) ∧
      (∀ Q : ℝ → X p, ContinuousOn Q (Icc a b) →
        (Q =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) → EqOn Q U (Icc a b)) :=
  @Navier.Semantics.FreeSurfaceWeakStability.homogeneous_contraction

example : ∀ (p : Point) (reference before after : X p),
    ‖reference - after‖ ≤ ‖reference - before‖ + ‖after - before‖ :=
  @Navier.Semantics.FreeSurfaceWeakStability.same_reference_jump_bound

example : ∀ (p : Point) (v : V p) (eta zeta : PhaseVector)
    (r : StrongDual ℝ (V p)) (t : ℝ),
    coupledDerivative p (fun _ => encodeForm p v eta) (fun _ => r) (fun _ => zeta) t
        (encodeForm p v eta) = -‖v‖ ^ 2 + r v - kappa p.1 * inner ℝ zeta eta :=
  @Navier.Semantics.FreeSurfaceWeakStabilityRegressions.signed_physical_pairing

example : ∀ (p : Point),
    coupledDerivative p (fun _ => encodeForm p 0 (WithLp.toLp 2 ![3, 4]))
      (fun _ => 0) (fun _ => WithLp.toLp 2 ![5, -2]) 0
      (encodeForm p 0 (WithLp.toLp 2 ![3, 4])) = -7 * kappa p.1 :=
  @Navier.Semantics.FreeSurfaceWeakStabilityRegressions.signed_two_phase_kinematic_work

example : ∀ (p : Point),
    ‖physicalKinematicInsert p (WithLp.toLp 2 ![3, 4])‖ = 5 * Real.sqrt (kappa p.1) :=
  @Navier.Semantics.FreeSurfaceWeakStabilityRegressions.joint_phase_kinematic_norm

example : ∀ (y : ℝ),
    2 * (-(y / 2) ^ 2 + y * (y / 2)) = y ^ 2 / 2 :=
  @Navier.Semantics.FreeSurfaceWeakStabilityRegressions.quarter_square_doubles_to_half

example : |(1 : ℝ)| ≤ Real.sqrt 0 + (∫ _x in (0 : ℝ)..1, (1 : ℝ)) ∧
      |(1 : ℝ)| = (∫ _x in (0 : ℝ)..1, (1 : ℝ)) :=
  @Navier.Semantics.FreeSurfaceWeakStabilityRegressions.scalar_zero_initial_kinematic_gain_is_exact

example : ∀ (p : Point) (zeta : PhaseVector)
    (nonzero : zeta ≠ 0),
    (∫ _x in (1 : ℝ)..0, ‖physicalKinematicInsert p zeta‖) = -‖physicalKinematicInsert p zeta‖ ∧
      (∫ _x in (1 : ℝ)..0, ‖physicalKinematicInsert p zeta‖) < 0 :=
  @Navier.Semantics.FreeSurfaceWeakStabilityRegressions.reversed_kinematic_integral_is_negative

example : ∀ (p : Point) (v : V p) (z : PhaseVector) (t : ℝ),
    StrongDual ℝ (V p) :=
  @Navier.Semantics.FreeSurfaceWeakStabilityRegressions.affineMomentum

example : ∀ (p : Point) (v : V p) (z : PhaseVector) (t : ℝ),
    PhaseVector :=
  @Navier.Semantics.FreeSurfaceWeakStabilityRegressions.affineKinematic

example : ∀ (p : Point) (v : V p)
    (z : PhaseVector) (t : ℝ),
    coupledDerivative p (fun s => s • energyForm p v z) (affineMomentum p v z)
      (affineKinematic p v z) t = formPivot p (energyForm p v z) :=
  @Navier.Semantics.FreeSurfaceWeakStabilityRegressions.affine_coupledDerivative_is_actual_mass_derivative

example : ∀ (p : Point) {a b : ℝ}
    (hab : a < b) (v : V p) (z : PhaseVector),
    HasWeakTimeDerivative p a b (fun t => t • energyForm p v z)
      (coupledDerivative p (fun t => t • energyForm p v z) (affineMomentum p v z)
        (affineKinematic p v z)) :=
  @Navier.Semantics.FreeSurfaceWeakStabilityRegressions.affine_history_has_original_coupled_weak_identity

example : ∀ (p : Point) {a b : ℝ}
    (hab : a < b) (v : V p) (z : PhaseVector),
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (t • energyForm p v z)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        ‖U t‖ ≤ Real.sqrt (‖U s‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖affineMomentum p v z x‖ ^ 2) +
          ∫ x in s..t, ‖physicalKinematicInsert p (affineKinematic p v z x)‖) ∧
      (∀ Q : ℝ → X p, ContinuousOn Q (Icc a b) →
        (Q =ᵐ[timeMeasure a b] fun t => stateInclusion p (t • energyForm p v z)) → EqOn Q U (Icc a b)) :=
  @Navier.Semantics.FreeSurfaceWeakStabilityRegressions.affine_history_calls_actual_mixed_stability

example : ∀ (p : Point) {a b : ℝ} (hab : a < b),
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧ EqOn U 0 (Icc a b) :=
  @Navier.Semantics.FreeSurfaceWeakStabilityRegressions.zero_history_calls_actual_stability

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    (u : ℝ → W p) (r : ℝ → StrongDual ℝ (V p)) (zeta : ℝ → PhaseVector)
    (hu : MemLp u 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (hzeta : MemLp zeta 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u (coupledDerivative p u r zeta)),
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      ∀ initial : X p, U a = initial → ∀ t ∈ Icc a b,
        ‖U t‖ ≤ Real.sqrt (‖initial‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in a..t, ‖r x‖ ^ 2) +
          ∫ x in a..t, ‖physicalKinematicInsert p (zeta x)‖ :=
  @Navier.Semantics.FreeSurfaceWeakStabilityRegressions.initial_endpoint_is_arbitrary_X

example : ∀ (p : Point)
    (reference before after : X p),
    (reference - after) - (reference - before) = -(after - before) ∧
      ‖reference - after‖ ≤ ‖reference - before‖ + ‖after - before‖ :=
  @Navier.Semantics.FreeSurfaceWeakStabilityRegressions.same_reference_jump_has_negative_sign_and_unit_bound

example : ∀ (p : Point) (jump : X p)
    (nonzero : jump ≠ 0) (coefficient : ℝ) (smaller : coefficient < 1),
    ¬‖(0 : X p) - jump‖ ≤ coefficient * ‖jump‖ :=
  @Navier.Semantics.FreeSurfaceWeakStabilityRegressions.zero_age_jump_cannot_have_smaller_coefficient

end PublicStatementGuards

end
end Navier.Semantics.FreeSurfaceWeakStabilityRegressions

/-- info: 'Navier.Semantics.FreeSurfaceWeakStability.coupledDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStability.coupledDerivative

/-- info: 'Navier.Semantics.FreeSurfaceWeakStability.coupledDerivative_memL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStability.coupledDerivative_memL2

/-- info: 'Navier.Semantics.FreeSurfaceWeakStability.coupledDerivative_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStability.coupledDerivative_pairing

/-- info: 'Navier.Semantics.FreeSurfaceWeakStability.coupledDerivative_pairing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStability.coupledDerivative_pairing_bound

/-- info: 'Navier.Semantics.FreeSurfaceWeakStability.scalar_mixed_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStability.scalar_mixed_comparison

/-- info: 'Navier.Semantics.FreeSurfaceWeakStability.weak_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStability.weak_stability

/-- info: 'Navier.Semantics.FreeSurfaceWeakStability.kinematic_integral_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStability.kinematic_integral_physical

/-- info: 'Navier.Semantics.FreeSurfaceWeakStability.pure_momentum_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStability.pure_momentum_stability

/-- info: 'Navier.Semantics.FreeSurfaceWeakStability.zero_start_momentum_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStability.zero_start_momentum_gain

/-- info: 'Navier.Semantics.FreeSurfaceWeakStability.kinematic_only_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStability.kinematic_only_stability

/-- info: 'Navier.Semantics.FreeSurfaceWeakStability.homogeneous_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStability.homogeneous_contraction

/-- info: 'Navier.Semantics.FreeSurfaceWeakStability.same_reference_jump_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStability.same_reference_jump_bound

/-- info: 'Navier.Semantics.FreeSurfaceWeakStabilityRegressions.signed_physical_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStabilityRegressions.signed_physical_pairing

/-- info: 'Navier.Semantics.FreeSurfaceWeakStabilityRegressions.signed_two_phase_kinematic_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStabilityRegressions.signed_two_phase_kinematic_work

/-- info: 'Navier.Semantics.FreeSurfaceWeakStabilityRegressions.joint_phase_kinematic_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStabilityRegressions.joint_phase_kinematic_norm

/-- info: 'Navier.Semantics.FreeSurfaceWeakStabilityRegressions.quarter_square_doubles_to_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStabilityRegressions.quarter_square_doubles_to_half

/-- info: 'Navier.Semantics.FreeSurfaceWeakStabilityRegressions.scalar_zero_initial_kinematic_gain_is_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStabilityRegressions.scalar_zero_initial_kinematic_gain_is_exact

/-- info: 'Navier.Semantics.FreeSurfaceWeakStabilityRegressions.reversed_kinematic_integral_is_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStabilityRegressions.reversed_kinematic_integral_is_negative

/-- info: 'Navier.Semantics.FreeSurfaceWeakStabilityRegressions.affineMomentum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStabilityRegressions.affineMomentum

/-- info: 'Navier.Semantics.FreeSurfaceWeakStabilityRegressions.affineKinematic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStabilityRegressions.affineKinematic

/-- info: 'Navier.Semantics.FreeSurfaceWeakStabilityRegressions.affine_coupledDerivative_is_actual_mass_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStabilityRegressions.affine_coupledDerivative_is_actual_mass_derivative

/-- info: 'Navier.Semantics.FreeSurfaceWeakStabilityRegressions.affine_history_has_original_coupled_weak_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStabilityRegressions.affine_history_has_original_coupled_weak_identity

/-- info: 'Navier.Semantics.FreeSurfaceWeakStabilityRegressions.affine_history_calls_actual_mixed_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStabilityRegressions.affine_history_calls_actual_mixed_stability

/-- info: 'Navier.Semantics.FreeSurfaceWeakStabilityRegressions.zero_history_calls_actual_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStabilityRegressions.zero_history_calls_actual_stability

/-- info: 'Navier.Semantics.FreeSurfaceWeakStabilityRegressions.initial_endpoint_is_arbitrary_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStabilityRegressions.initial_endpoint_is_arbitrary_X

/-- info: 'Navier.Semantics.FreeSurfaceWeakStabilityRegressions.same_reference_jump_has_negative_sign_and_unit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStabilityRegressions.same_reference_jump_has_negative_sign_and_unit_bound

/-- info: 'Navier.Semantics.FreeSurfaceWeakStabilityRegressions.zero_age_jump_cannot_have_smaller_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakStabilityRegressions.zero_age_jump_cannot_have_smaller_coefficient
