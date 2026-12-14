import Navier.Semantics.FreeSurfaceModeTractionResponse
import Navier.Semantics.FreeSurfaceModeTractionContinuousProjectionRegressions

/-! Normal and transverse pulses from zero joint state, on actual admitted histories. -/

namespace Navier.Semantics.FreeSurfaceModeTractionResponseRegressions

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open FreeSurfaceModeTraction FreeSurfaceModeTractionEvolution FreeSurfaceModeTractionContinuous
open FreeSurfaceModeContinuousKinematics FreeSurfaceModeContinuousKinematicsRegressions
open FreeSurfaceModeTractionContinuousProjection FreeSurfaceModeTractionContinuousProjectionRegressions
open FreeSurfaceModeTractionRegressions FreeSurfaceModeTractionResponse FreeSurfaceModeFamilyRegressions
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def normalPulse (r : ℝ) : PhaseVector :=
  (Ioc (0 : ℝ) 1).indicator (fun _ => bothMovingPhases) r

theorem normalPulse_memL2 : MemLp normalPulse 2 (timeMeasure 0 2) :=
  (memLp_const bothMovingPhases).indicator measurableSet_Ioc

private theorem pulse_ae_constant (q : PhaseVector) {T : ℝ} (upper : T ≤ 1) :
    (fun r => (Ioc (0 : ℝ) 1).indicator (fun _ => q) r) =ᵐ[timeMeasure 0 T] fun _ => q := by
  have sameSet : Ioc (0 : ℝ) T =ᵐ[volume] Icc 0 T := Ioc_ae_eq_Icc
  change _ =ᵐ[volume.restrict (Icc 0 T)] _
  rw [← Measure.restrict_congr_set sameSet]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact Set.indicator_of_mem (show r ∈ Ioc (0 : ℝ) 1 from ⟨hr.1, hr.2.trans upper⟩) (fun _ => q)

theorem normalPulse_integrated_test_load (p : Point) (k : Frequency) {T : ℝ}
    (positive : 0 < T) (upper : T ≤ 1) :
    (∫ r in 0..T, physicalLoad p k normalPulse (fun _ => 0) (fun _ => 0) r
      (primitiveVelocity p k bothMovingPhases 0)) = T := by
  have same : (fun r => physicalLoad p k normalPulse (fun _ => 0) (fun _ => 0) r
      (primitiveVelocity p k bothMovingPhases 0)) =ᵐ[timeMeasure 0 T] fun _ => (1 : ℝ) := by
    filter_upwards [pulse_ae_constant bothMovingPhases upper] with r hr
    change normalPulse r = bothMovingPhases at hr
    simp only [physicalLoad, tractionLoad, hr, map_zero, add_zero, normalLoad_apply,
      primitiveVelocity_normal_trace, inner_smul_right]
    norm_num [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, bothMovingPhases, Real.inner_apply]
  rw [intervalIntegral_congr_time same ⟨le_rfl, positive.le⟩ ⟨positive.le, le_rfl⟩]
  simp

theorem transversePulse_integrated_test_load (p : Point) (k : Frequency) {T : ℝ}
    (positive : 0 < T) (upper : T ≤ 1) :
    (∫ r in 0..T, physicalLoad p k (fun _ => 0) (fun _ => 0) transversePulse r
      (primitiveVelocity p k 0 transversePhases)) = T * 34 := by
  have same : (fun r => physicalLoad p k (fun _ => 0) (fun _ => 0) transversePulse r
      (primitiveVelocity p k 0 transversePhases)) =ᵐ[timeMeasure 0 T] fun _ => (34 : ℝ) := by
    filter_upwards [pulse_ae_constant transversePhases upper] with r hr
    change transversePulse r = transversePhases at hr
    simp only [physicalLoad, tractionLoad, hr, map_zero, zero_add, transverseLoad_apply,
      primitiveVelocity_transverse_trace]
    norm_num [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, transversePhases, Real.inner_apply]
  rw [intervalIntegral_congr_time same ⟨le_rfl, positive.le⟩ ⟨positive.le, le_rfl⟩]
  simp

def normalAccumulatedWork (p : Point) (k : Frequency) (u : ℝ → W p k) (T : ℝ) : ℝ :=
  ∫ r in 0..T, physicalWork p k normalPulse (fun _ => 0) (fun _ => 0) u r

def transverseAccumulatedWork (p : Point) (k : Frequency) (u : ℝ → W p k) (T : ℝ) : ℝ :=
  ∫ r in 0..T, physicalWork p k (fun _ => 0) (fun _ => 0) transversePulse u r

private theorem work_pos_at (p : Point) (k : Frequency)
    {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k} (U : ℝ → X p k)
    (hf : MemLp f 2 (timeMeasure 0 2)) (hu : MemLp u 2 (timeMeasure 0 2))
    (weak : HasWeakTimeDerivative p k 0 2 u (evolutionRhs p k f u))
    (continuousU : ContinuousOn U (Icc 0 2))
    (aeU : U =ᵐ[timeMeasure 0 2] fun r => stateInclusion p k (u r))
    (initial : U 0 = 0) {T : ℝ} (positive : 0 < T) (upper : T ≤ 1)
    (detect : ∃ v : V p k, (∫ r in 0..T, f r v) ≠ 0) :
    0 < ∫ r in 0..T, f r (formVelocity p k (u r)) := by
  have right : T ≤ 2 := upper.trans (by norm_num)
  exact work_pos_of_integrated_load_ne_zero p k positive U
    (memL2_localize le_rfl right hf) (memL2_localize le_rfl right hu)
    (weak_derivative_localize p k le_rfl right weak)
    (continuousU.mono (Icc_subset_Icc le_rfl right)) (ae_localize le_rfl right aeU) initial detect

/-- Every admitted response to the normal pulse from rest has positive accumulated
actual work and nonzero physical height at every endpoint during the pulse. -/
theorem normal_pulse_response (p : Point) (k : Frequency) {u : ℝ → W p k} (U : ℝ → X p k)
    (hu : MemLp u 2 (timeMeasure 0 2))
    (weak : HasWeakTimeDerivative p k 0 2 u
      (evolutionRhs p k (physicalLoad p k normalPulse (fun _ => 0) (fun _ => 0)) u))
    (continuousU : ContinuousOn U (Icc 0 2))
    (aeU : U =ᵐ[timeMeasure 0 2] fun r => stateInclusion p k (u r)) (initial : U 0 = 0) :
    ∀ T ∈ Ioc (0 : ℝ) 1,
      0 < normalAccumulatedWork p k u T ∧
      normalAccumulatedWork p k u T = inner ℝ bothMovingPhases (physicalHeight p k (U T)) ∧
      physicalHeight p k (U T) ≠ 0 := by
  intro T hT
  have hf := physicalLoad_memL2 p k normalPulse_memL2
    (memLp_const (0 : PhaseVector)) (memLp_const (0 : PhaseVector))
  have positiveWork := work_pos_at p k U hf hu weak continuousU aeU initial hT.1 hT.2
    ⟨primitiveVelocity p k bothMovingPhases 0, by
      rw [normalPulse_integrated_test_load p k hT.1 hT.2]
      exact hT.1.ne'⟩
  change 0 < normalAccumulatedWork p k u T at positiveWork
  have right : T ≤ 2 := hT.2.trans (by norm_num)
  have height := constant_normal_work_eq_height p k U bothMovingPhases
    (memL2_localize le_rfl right normalPulse_memL2) (memL2_localize le_rfl right hu)
    (weak_derivative_localize p k le_rfl right weak)
    (continuousU.mono (Icc_subset_Icc le_rfl right)) (ae_localize le_rfl right aeU)
    (pulse_ae_constant bothMovingPhases hT.2) 0 ⟨le_rfl, hT.1.le⟩ T ⟨hT.1.le, le_rfl⟩
  rw [initial, map_zero, sub_zero] at height
  refine ⟨positiveWork, height, ?_⟩
  intro zeroHeight
  rw [zeroHeight, inner_zero_right] at height
  exact (ne_of_gt positiveWork) height

/-- A pure transverse pulse also does positive accumulated actual work from rest,
while the original longitudinal state and physical height vanish identically. -/
theorem transverse_pulse_response (p : Point) (k : Frequency) {u : ℝ → W p k} (U : ℝ → X p k)
    (hu : MemLp u 2 (timeMeasure 0 2))
    (weak : HasWeakTimeDerivative p k 0 2 u
      (evolutionRhs p k (physicalLoad p k (fun _ => 0) (fun _ => 0) transversePulse) u))
    (continuousU : ContinuousOn U (Icc 0 2))
    (aeU : U =ᵐ[timeMeasure 0 2] fun r => stateInclusion p k (u r)) (initial : U 0 = 0) :
    (∀ T ∈ Ioc (0 : ℝ) 1, 0 < transverseAccumulatedWork p k u T) ∧
      (∀ r ∈ Icc (0 : ℝ) 2, stateLongitudinal p k (U r) = 0) ∧
      (∀ r ∈ Icc (0 : ℝ) 2, physicalHeight p k (U r) = 0) ∧
      ((fun r => stateFormLongitudinal p k (u r)) =ᵐ[timeMeasure 0 2] fun _ => 0) := by
  obtain ⟨longitudinal, height, raw⟩ := pure_transverse_zero_surface p k (by norm_num : (0 : ℝ) < 2)
    U transversePulse_memL2 hu weak continuousU aeU (by rw [initial, map_zero])
  refine ⟨?_, longitudinal, height, raw⟩
  intro T hT
  have hf := physicalLoad_memL2 p k
    (memLp_const (0 : PhaseVector)) (memLp_const (0 : PhaseVector)) transversePulse_memL2
  have positiveWork := work_pos_at p k U hf hu weak continuousU aeU initial hT.1 hT.2
    ⟨primitiveVelocity p k 0 transversePhases, by
      rw [transversePulse_integrated_test_load p k hT.1 hT.2]
      exact (mul_pos hT.1 (by norm_num : (0 : ℝ) < 34)).ne'⟩
  exact positiveWork

theorem normal_pulse_from_rest (p : Point) (k : Frequency) :
    ∃ (u : ℝ → W p k) (U : ℝ → X p k), MemLp u 2 (timeMeasure 0 2) ∧
      HasWeakTimeDerivative p k 0 2 u
        (evolutionRhs p k (physicalLoad p k normalPulse (fun _ => 0) (fun _ => 0)) u) ∧
      ContinuousOn U (Icc 0 2) ∧
      (U =ᵐ[timeMeasure 0 2] fun r => stateInclusion p k (u r)) ∧ U 0 = 0 ∧
      ∀ T ∈ Ioc (0 : ℝ) 1,
        0 < normalAccumulatedWork p k u T ∧
        normalAccumulatedWork p k u T = inner ℝ bothMovingPhases (physicalHeight p k (U T)) ∧
        physicalHeight p k (U T) ≠ 0 := by
  obtain ⟨u, U, hu, weak, continuousU, aeU, initial, _⟩ :=
    physical_traction_solution_exists_unique p k 0 2 (by norm_num) normalPulse (fun _ => 0) (fun _ => 0)
      normalPulse_memL2 (memLp_const _) (memLp_const _) 0
  exact ⟨u, U, hu, weak, continuousU, aeU, initial,
    normal_pulse_response p k U hu weak continuousU aeU initial⟩

theorem transverse_pulse_from_rest (p : Point) (k : Frequency) :
    ∃ (u : ℝ → W p k) (U : ℝ → X p k), MemLp u 2 (timeMeasure 0 2) ∧
      HasWeakTimeDerivative p k 0 2 u
        (evolutionRhs p k (physicalLoad p k (fun _ => 0) (fun _ => 0) transversePulse) u) ∧
      ContinuousOn U (Icc 0 2) ∧
      (U =ᵐ[timeMeasure 0 2] fun r => stateInclusion p k (u r)) ∧ U 0 = 0 ∧
      (∀ T ∈ Ioc (0 : ℝ) 1, 0 < transverseAccumulatedWork p k u T) ∧
      (∀ r ∈ Icc (0 : ℝ) 2, stateLongitudinal p k (U r) = 0) ∧
      (∀ r ∈ Icc (0 : ℝ) 2, physicalHeight p k (U r) = 0) ∧
      ((fun r => stateFormLongitudinal p k (u r)) =ᵐ[timeMeasure 0 2] fun _ => 0) := by
  obtain ⟨u, U, hu, weak, continuousU, aeU, initial, _⟩ :=
    physical_traction_solution_exists_unique p k 0 2 (by norm_num) (fun _ => 0) (fun _ => 0) transversePulse
      (memLp_const _) (memLp_const _) transversePulse_memL2 0
  exact ⟨u, U, hu, weak, continuousU, aeU, initial,
    transverse_pulse_response p k U hu weak continuousU aeU initial⟩

/-- The two fixtures apply at the existing nonunit depth and frequency. -/
theorem nonunit_from_rest_discrimination :
    let p := nonunitDepthPoint
    let k := doubleX
    p.1.depth = 201 / 200 ∧ waveNumber k ^ 2 = 4 ∧
      (∃ (u : ℝ → W p k) (U : ℝ → X p k), MemLp u 2 (timeMeasure 0 2) ∧
        HasWeakTimeDerivative p k 0 2 u
          (evolutionRhs p k (physicalLoad p k normalPulse (fun _ => 0) (fun _ => 0)) u) ∧
        ContinuousOn U (Icc 0 2) ∧
        (U =ᵐ[timeMeasure 0 2] fun r => stateInclusion p k (u r)) ∧ U 0 = 0 ∧
        ∀ T ∈ Ioc (0 : ℝ) 1, 0 < normalAccumulatedWork p k u T ∧
          normalAccumulatedWork p k u T = inner ℝ bothMovingPhases (physicalHeight p k (U T)) ∧
          physicalHeight p k (U T) ≠ 0) ∧
      (∃ (u : ℝ → W p k) (U : ℝ → X p k), MemLp u 2 (timeMeasure 0 2) ∧
        HasWeakTimeDerivative p k 0 2 u
          (evolutionRhs p k (physicalLoad p k (fun _ => 0) (fun _ => 0) transversePulse) u) ∧
        ContinuousOn U (Icc 0 2) ∧
        (U =ᵐ[timeMeasure 0 2] fun r => stateInclusion p k (u r)) ∧ U 0 = 0 ∧
        (∀ T ∈ Ioc (0 : ℝ) 1, 0 < transverseAccumulatedWork p k u T) ∧
        (∀ r ∈ Icc (0 : ℝ) 2, stateLongitudinal p k (U r) = 0) ∧
        (∀ r ∈ Icc (0 : ℝ) 2, physicalHeight p k (U r) = 0) ∧
        ((fun r => stateFormLongitudinal p k (u r)) =ᵐ[timeMeasure 0 2] fun _ => 0)) := by
  exact ⟨rfl, doubleX_waveSquare, normal_pulse_from_rest _ _, transverse_pulse_from_rest _ _⟩

def normalSpike (r : ℝ) : PhaseVector :=
  ({(1 : ℝ)} : Set ℝ).indicator (fun _ => bothMovingPhases) r

theorem normalSpike_ae_zero : normalSpike =ᵐ[timeMeasure 0 2] fun _ => 0 := by
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with r hr
  exact Set.indicator_of_notMem (show r ∉ ({(1 : ℝ)} : Set ℝ) by simpa only [mem_singleton_iff] using hr) _

/-- A pointwise nonzero normal load supported at a null time produces no response
from rest. This rules out replacing integrated detection by one point evaluation. -/
theorem null_time_spike_from_rest (p : Point) (k : Frequency) :
    normalSpike 1 = bothMovingPhases ∧
      physicalLoad p k normalSpike (fun _ => 0) (fun _ => 0) 1
        (primitiveVelocity p k bothMovingPhases 0) = 1 ∧
      ∃ (u : ℝ → W p k) (U : ℝ → X p k), MemLp u 2 (timeMeasure 0 2) ∧
        HasWeakTimeDerivative p k 0 2 u
          (evolutionRhs p k (physicalLoad p k normalSpike (fun _ => 0) (fun _ => 0)) u) ∧
        ContinuousOn U (Icc 0 2) ∧
        (U =ᵐ[timeMeasure 0 2] fun r => stateInclusion p k (u r)) ∧ U 0 = 0 ∧
        EqOn U (fun _ => 0) (Icc 0 2) ∧ (u =ᵐ[timeMeasure 0 2] fun _ => 0) ∧
        ∀ T ∈ Icc (0 : ℝ) 2,
          (∫ r in 0..T, physicalWork p k normalSpike (fun _ => 0) (fun _ => 0) u r) = 0 := by
  have atOne : normalSpike 1 = bothMovingPhases := by simp [normalSpike]
  refine ⟨atOne, ?_, ?_⟩
  · simp only [physicalLoad, tractionLoad, atOne, map_zero, add_zero, normalLoad_apply,
      primitiveVelocity_normal_trace, inner_smul_right]
    norm_num [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, bothMovingPhases, Real.inner_apply]
  · have hn : MemLp normalSpike 2 (timeMeasure 0 2) :=
      (memLp_const bothMovingPhases).indicator (measurableSet_singleton 1)
    have hf := physicalLoad_memL2 p k hn (memLp_const (0 : PhaseVector)) (memLp_const (0 : PhaseVector))
    have zeroLoad : physicalLoad p k normalSpike (fun _ => 0) (fun _ => 0) =ᵐ[timeMeasure 0 2]
        fun _ => 0 := by
      filter_upwards [normalSpike_ae_zero] with r hr
      simp only [physicalLoad, tractionLoad, hr, map_zero, add_zero]
    obtain ⟨u, U, hu, weak, continuousU, aeU, initial, _⟩ :=
      physical_traction_solution_exists_unique p k 0 2 (by norm_num) normalSpike (fun _ => 0) (fun _ => 0)
        hn (memLp_const _) (memLp_const _) 0
    obtain ⟨zeroState, zeroRaw⟩ := ae_zero_load_from_rest p k (by norm_num : (0 : ℝ) < 2)
      U hf hu weak continuousU aeU initial zeroLoad
    refine ⟨u, U, hu, weak, continuousU, aeU, initial, zeroState, zeroRaw, ?_⟩
    intro T hT
    have zeroWork : (fun r => physicalWork p k normalSpike (fun _ => 0) (fun _ => 0) u r)
        =ᵐ[timeMeasure 0 2] fun _ => 0 := by
      filter_upwards [zeroRaw] with r hr
      simp only [physicalWork, hr, map_zero, inner_zero_right, add_zero]
    have same := intervalIntegral_congr_time zeroWork (show (0 : ℝ) ∈ Icc 0 2 by constructor <;> norm_num) hT
    simpa only [intervalIntegral.integral_zero] using same

/-- Constant nonzero normal traction can instead balance a nonzero equilibrium
initial state with no motion and zero actual work. The from-rest premise is essential. -/
theorem nonzero_normal_equilibrium_zero_work (p : Point) (k : Frequency) :
    pressureState p k bothMovingPhases ≠ 0 ∧
      physicalLoad p k (fun _ => bothMovingPhases) (fun _ => 0) (fun _ => 0) 1
        (primitiveVelocity p k bothMovingPhases 0) = 1 ∧
      MemLp (fun _ : ℝ => pressureForm p k bothMovingPhases) 2 (timeMeasure 0 2) ∧
      HasWeakTimeDerivative p k 0 2 (fun _ => pressureForm p k bothMovingPhases)
        (evolutionRhs p k (physicalLoad p k (fun _ => bothMovingPhases) (fun _ => 0) (fun _ => 0))
          (fun _ => pressureForm p k bothMovingPhases)) ∧
      ContinuousOn (fun _ : ℝ => pressureState p k bothMovingPhases) (Icc 0 2) ∧
      ((fun _ : ℝ => pressureState p k bothMovingPhases) =ᵐ[timeMeasure 0 2]
        fun _ => stateInclusion p k (pressureForm p k bothMovingPhases)) ∧
      (∀ r ∈ Icc (0 : ℝ) 2,
        physicalHeight p k (pressureState p k bothMovingPhases) = pressureHeight p k bothMovingPhases) ∧
      ∀ T ∈ Icc (0 : ℝ) 2,
        (∫ r in 0..T, physicalWork p k (fun _ => bothMovingPhases) (fun _ => 0) (fun _ => 0)
          (fun _ => pressureForm p k bothMovingPhases) r) = 0 := by
  refine ⟨?_, ?_, memLp_const _, pressure_equilibrium_weak p k (by norm_num : (0 : ℝ) < 2) _,
    continuousOn_const, ae_of_all _ (fun _ => (pressureForm_inclusion p k _).symm),
    (fun _ _ => pressureState_physicalHeight p k _), ?_⟩
  · intro zeroState
    have zeroHeight := congrArg (physicalHeight p k) zeroState
    rw [pressureState_physicalHeight, map_zero] at zeroHeight
    apply bothMovingPhases_nonzero
    have scaled := congrArg (fun z : PhaseVector => restoringWeight p k • z) zeroHeight
    simpa only [pressureHeight, smul_smul, mul_inv_cancel₀ (restoringWeight_pos p k).ne',
      one_smul, smul_zero] using scaled
  · simp only [physicalLoad, tractionLoad, map_zero, add_zero, normalLoad_apply,
      primitiveVelocity_normal_trace, inner_smul_right]
    norm_num [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, bothMovingPhases, Real.inner_apply]
  · intro T _
    simp only [physicalWork, pressureForm, encodeForm_velocity, map_zero, inner_zero_right,
      add_zero, intervalIntegral.integral_zero]

end
end Navier.Semantics.FreeSurfaceModeTractionResponseRegressions
