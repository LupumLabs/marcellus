import Navier.Semantics.FreeSurfaceModeTractionObservation

/-! Inhabited response detectors and exact cancellation/coverage controls.
The rotating coefficients are a kinematic cancellation example, not a claim
that the admitted normal-pulse solution rotates or cancels during the pulse. -/

namespace Navier.Semantics.FreeSurfaceModeTractionObservationRegressions

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open FreeSurfaceModeTraction FreeSurfaceModeTractionEvolution FreeSurfaceModeTractionContinuous
open FreeSurfaceModeTractionContinuousProjection FreeSurfaceModeContinuousKinematicsRegressions
open FreeSurfaceModeTractionContinuousProjectionRegressions
open FreeSurfaceModeTractionResponseRegressions FreeSurfaceModeTractionObservation
open FreeSurfaceHorizontalRealization FreeSurfaceHorizontalRealizationRegressions
open FreeSurfaceFiniteFootprint FreeSurfaceFiniteFootprintRegressions
open FreeSurfaceSourceHeightExposure (originalMass)
open FreeSurfaceSourceSpatialObservation
open scoped Topology ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem normal_from_rest_observation (p : FreeSurfaceModeFamily.Point) :
    ∃ (u : ℝ → W p primaryFrequency) (U : ℝ → X p primaryFrequency),
      MemLp u 2 (timeMeasure 0 2) ∧
      HasWeakTimeDerivative p primaryFrequency 0 2 u
        (evolutionRhs p primaryFrequency
          (physicalLoad p primaryFrequency normalPulse (fun _ => 0) (fun _ => 0)) u) ∧
      ContinuousOn U (Icc 0 2) ∧
      (U =ᵐ[timeMeasure 0 2] fun t => stateInclusion p primaryFrequency (u t)) ∧ U 0 = 0 ∧
      (∀ t ∈ Ioc (0 : ℝ) 1,
        heightMean (physicalHeight p primaryFrequency (U t)) =
          quarterGain * normalAccumulatedWork p primaryFrequency u t ∧
        0 < heightMean (physicalHeight p primaryFrequency (U t))) ∧
      ∀ (s T : ℝ), 0 ≤ s → s < T → T ≤ 1 →
        boxExposure quarterPatch s T (fun t => physicalHeight p primaryFrequency (U t)) =
          quarterGain / (T - s) * ∫ t in s..T, normalAccumulatedWork p primaryFrequency u t ∧
        0 < boxExposure quarterPatch s T (fun t => physicalHeight p primaryFrequency (U t)) := by
  obtain ⟨u, U, hu, weak, continuousU, aeU, initial, _⟩ := normal_pulse_from_rest p primaryFrequency
  exact ⟨u, U, hu, weak, continuousU, aeU, initial,
    normal_mean_response p U hu weak continuousU aeU initial,
    fun _ _ start duration upper => normal_box_response p U hu weak continuousU aeU initial start duration upper⟩

theorem transverse_from_rest_observation (p : FreeSurfaceModeFamily.Point) :
    ∃ (u : ℝ → W p primaryFrequency) (U : ℝ → X p primaryFrequency),
      MemLp u 2 (timeMeasure 0 2) ∧
      HasWeakTimeDerivative p primaryFrequency 0 2 u
        (evolutionRhs p primaryFrequency
          (physicalLoad p primaryFrequency (fun _ => 0) (fun _ => 0) transversePulse) u) ∧
      ContinuousOn U (Icc 0 2) ∧
      (U =ᵐ[timeMeasure 0 2] fun t => stateInclusion p primaryFrequency (u t)) ∧ U 0 = 0 ∧
      (∀ T ∈ Ioc (0 : ℝ) 1, 0 < transverseAccumulatedWork p primaryFrequency u T) ∧
      ∀ (r : Rectangle) (s T : ℝ), 0 ≤ s → s ≤ T → T ≤ 2 →
        boxExposure r s T (fun t => physicalHeight p primaryFrequency (U t)) = 0 := by
  obtain ⟨u, U, hu, weak, continuousU, aeU, initial, response⟩ := transverse_pulse_from_rest p primaryFrequency
  exact ⟨u, U, hu, weak, continuousU, aeU, initial, response.1,
    fun r _ _ start ordered upper => transverse_box_exposure_zero p U hu weak continuousU aeU initial r start ordered upper⟩

theorem phase_cancellation : signedPhases ≠ 0 ∧ heightMean signedPhases = 0 := by
  constructor
  · intro zeroPhase
    have norm := signed_phases_have_joint_norm_two
    rw [zeroPhase] at norm
    norm_num at norm
  · simpa only [heightMean, realization, primaryWavevector, FreeSurfaceModeFamilyRegressions.unitX] using
      rectangle_attenuation_uses_both_signed_phases.1

theorem whole_period_exposure_zero (s T : ℝ) (ordered : s ≤ T)
    (coefficients : ℝ → PhaseVector) : boxExposure wholePatch s T coefficients = 0 := by
  rw [box_exposure_eq wholePatch ordered]
  have same : (fun t => wholePatch.mean (realization .height (coefficients t))) = fun _ => (0 : ℝ) := by
    funext t
    simpa only [realization, FreeSurfaceSourceSpatialObservation.primaryFrequency, primaryWavevector] using
      (whole_period_cancels_actual_height_and_slope primaryFrequency (coefficients t) ![1, 0]).1
  rw [same]
  simp

def rotatingPhases (t : ℝ) : PhaseVector :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]

theorem rotatingPhases_continuous : Continuous rotatingPhases := by
  unfold rotatingPhases
  fun_prop

theorem rotatingPhases_nonzero (t : ℝ) : rotatingPhases t ≠ 0 := by
  intro zeroPhase
  have cosine := congrArg (fun a : PhaseVector => a 0) zeroPhase
  have sine := congrArg (fun a : PhaseVector => a 1) zeroPhase
  simp [rotatingPhases] at cosine sine
  have unit := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  rw [cosine, sine] at unit
  norm_num at unit

theorem temporal_cancellation : boxExposure quarterPatch 0 1 rotatingPhases = 0 := by
  rw [box_exposure_eq quarterPatch (by norm_num : (0 : ℝ) ≤ 1)]
  change (1 - (0 : ℝ))⁻¹ * (∫ t in (0 : ℝ)..1, heightMean (rotatingPhases t)) = 0
  simp only [sub_zero, inv_one, one_mul]
  have same : (fun t => heightMean (rotatingPhases t)) =
      (fun t => quarterGain * (Real.cos (2 * Real.pi * t) + Real.sin (2 * Real.pi * t))) := by
    funext t
    rw [heightMean_eq]
    simp only [bothMovingPhases, rotatingPhases, PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.inner_apply, one_mul]
  have cosine : (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left _ (mul_ne_zero (by norm_num) Real.pi_ne_zero), integral_cos]
    norm_num
  have sine : (∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * t)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left _ (mul_ne_zero (by norm_num) Real.pi_ne_zero), integral_sin]
    norm_num
  rw [same, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun t : ℝ => Real.cos (2 * Real.pi * t))).intervalIntegrable 0 1)
      ((by fun_prop : Continuous (fun t : ℝ => Real.sin (2 * Real.pi * t))).intervalIntegrable 0 1),
    cosine, sine]
  ring

theorem zero_retained_exposure (r : Rectangle) (s T : ℝ) (coefficients : ℝ → PhaseVector) :
    spatialExposure r .height (boxDensity s T) (fun _ => 0) coefficients = 0 := by
  simp [spatialExposure]

theorem nonunit_partial_coverage (r : Rectangle) {s T : ℝ} (duration : s < T)
    (coefficients : ℝ → PhaseVector) :
    originalMass (fun t => 7 * boxDensity s T t) = 7 * (T - s) ∧
    originalMass (fun t => 2 * boxDensity s T t) = 2 * (T - s) ∧
    (∀ t, 0 ≤ 2 * boxDensity s T t ∧ 2 * boxDensity s T t ≤ 7 * boxDensity s T t) ∧
    spatialExposure r .height (fun t => 7 * boxDensity s T t)
      (fun t => 2 * boxDensity s T t) coefficients =
        (2 / 7 : ℝ) * boxExposure r s T coefficients := by
  have mass (w : ℝ) : originalMass (fun t => w * boxDensity s T t) = w * (T - s) := by
    rw [originalMass, MeasureTheory.integral_const_mul]
    exact congrArg (fun value => w * value) (box_mass duration.le)
  refine ⟨mass 7, mass 2, ?_, ?_⟩
  · intro t
    by_cases inside : t ∈ Ioc s T <;> norm_num [boxDensity, inside]
  · rw [scaled_box_exposure_eq r 7 2 duration.le, box_exposure_eq r duration.le]
    field_simp [(sub_pos.mpr duration).ne']

theorem constant_coefficients_exposure (r : Rectangle) {s T : ℝ} (duration : s < T)
    (a : PhaseVector) : boxExposure r s T (fun _ => a) = r.mean (realization .height a) := by
  rw [box_exposure_eq r duration.le, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  field_simp [(sub_pos.mpr duration).ne']

theorem null_time_spike_observation (p : FreeSurfaceModeFamily.Point) :
    ∃ (u : ℝ → W p primaryFrequency) (U : ℝ → X p primaryFrequency),
      MemLp u 2 (timeMeasure 0 2) ∧
      HasWeakTimeDerivative p primaryFrequency 0 2 u
        (evolutionRhs p primaryFrequency
          (physicalLoad p primaryFrequency normalSpike (fun _ => 0) (fun _ => 0)) u) ∧
      ContinuousOn U (Icc 0 2) ∧
      (U =ᵐ[timeMeasure 0 2] fun t => stateInclusion p primaryFrequency (u t)) ∧ U 0 = 0 ∧
      ∀ (r : Rectangle) (s T : ℝ), 0 ≤ s → s ≤ T → T ≤ 2 →
        boxExposure r s T (fun t => physicalHeight p primaryFrequency (U t)) = 0 := by
  obtain ⟨_, _, u, U, hu, weak, continuousU, aeU, initial, zeroState, _, _⟩ :=
    null_time_spike_from_rest p primaryFrequency
  refine ⟨u, U, hu, weak, continuousU, aeU, initial, ?_⟩
  intro r s T start ordered upper
  rw [box_exposure_eq r ordered]
  have same : (∫ t in s..T, r.mean (realization .height
      (physicalHeight p primaryFrequency (U t)))) = ∫ _t in s..T, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le ordered
    intro t ht
    change r.mean (realization .height (physicalHeight p primaryFrequency (U t))) = 0
    rw [zeroState ⟨start.trans ht.1.le, ht.2.le.trans upper⟩, map_zero]
    rw [observation_denotes]
    exact map_zero (observation r .height)
  rw [same]
  simp

theorem equilibrium_observation_not_motion (p : FreeSurfaceModeFamily.Point) {s T : ℝ}
    (duration : s < T) :
    pressureState p primaryFrequency bothMovingPhases ≠ 0 ∧
    0 < boxExposure quarterPatch s T
      (fun _ => physicalHeight p primaryFrequency (pressureState p primaryFrequency bothMovingPhases)) ∧
    ∀ t ∈ Icc (0 : ℝ) 2,
      (∫ r in 0..t, physicalWork p primaryFrequency (fun _ => bothMovingPhases) (fun _ => 0) (fun _ => 0)
        (fun _ => pressureForm p primaryFrequency bothMovingPhases) r) = 0 := by
  have control := nonzero_normal_equilibrium_zero_work p primaryFrequency
  refine ⟨control.1, ?_, control.2.2.2.2.2.2.2⟩
  rw [constant_coefficients_exposure quarterPatch duration]
  change 0 < heightMean (physicalHeight p primaryFrequency (pressureState p primaryFrequency bothMovingPhases))
  rw [pressureState_physicalHeight, heightMean_eq]
  have phaseInner : inner ℝ bothMovingPhases bothMovingPhases = (2 : ℝ) := by
    norm_num [bothMovingPhases, PiLp.inner_apply, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_two, Real.inner_apply]
  rw [pressureHeight, inner_smul_right, phaseInner]
  exact mul_pos quarterGain_pos
    (mul_pos (inv_pos.mpr (restoringWeight_pos p primaryFrequency)) (by norm_num))

end
end Navier.Semantics.FreeSurfaceModeTractionObservationRegressions
