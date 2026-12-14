import Navier.Semantics.FreeSurfaceModeTractionContinuousProjection
import Navier.Semantics.FreeSurfaceModeContinuousKinematicsRegressions

/-! Continuous transverse decoupling with actual nonzero L2 inputs and kinetic energy. -/

namespace Navier.Semantics.FreeSurfaceModeTractionContinuousProjectionRegressions

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeFamilyRegressions FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open FreeSurfaceModeTraction FreeSurfaceModeTractionEvolution FreeSurfaceModeTractionContinuous
open FreeSurfaceModeTractionContinuousProjection FreeSurfaceModeTractionRegressions
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def roughTransverseInitial (p : Point) (k : Frequency) : X p k :=
  encodeState p k (energyData p k (fun _ => 0) (fun _ => one)) 0

theorem roughTransverseInitial_not_form (p : Point) (k : Frequency) :
    ∀ w : W p k, stateInclusion p k w ≠ roughTransverseInitial p k := by
  intro w same
  let d := (strainCoordinates p k).symm (formVelocity p k w 0)
  have decoded : FreeSurfaceHilbert.primitiveData d = WithLp.toLp 2 ![0, one] := by
    apply (massCoordinates p k).injective
    exact congrArg (fun x : X p k => velocity p k x 0) same
  have constant : K (d 1) = one := congrArg (fun x : Data => x 1) decoded
  exact one_not_range_K ⟨d 1, constant⟩

theorem roughTransverseInitial_nonzero (p : Point) (k : Frequency) :
    roughTransverseInitial p k ≠ 0 := by
  intro same
  exact roughTransverseInitial_not_form p k 0 (by rw [map_zero, same])

def transversePulse (r : ℝ) : PhaseVector :=
  (Ioc (0 : ℝ) 1).indicator (fun _ => transversePhases) r

theorem transversePulse_memL2 : MemLp transversePulse 2 (timeMeasure 0 2) :=
  (memLp_const transversePhases).indicator measurableSet_Ioc

/-- The pulse has both phases, jumps to zero, and is a nonzero actual boundary functional. -/
theorem transversePulse_is_actual_nonzero_load (p : Point) (k : Frequency) :
    transversePulse 1 = transversePhases ∧ transversePulse (3 / 2) = 0 ∧
      physicalLoad p k (fun _ => 0) (fun _ => 0) transversePulse 1
        (primitiveVelocity p k 0 transversePhases) = 34 := by
  refine ⟨by norm_num [transversePulse], by norm_num [transversePulse], ?_⟩
  simp only [physicalLoad, tractionLoad, map_zero, zero_add, transverseLoad_apply,
    primitiveVelocity_transverse_trace]
  have atOne : transversePulse 1 = transversePhases := by norm_num [transversePulse]
  rw [atOne, PiLp.inner_apply, Fin.sum_univ_two]
  norm_num [transversePhases, Real.inner_apply]

/-- Zero surface and longitudinal history coexist with a discontinuous nonzero transverse
traction and strictly positive initial transverse energy at a nonunit depth/frequency. -/
theorem transverse_pulse_zero_surface_nonzero_energy :
    let p := nonunitDepthPoint
    let k := doubleX
    ∃ (u : ℝ → W p k) (U : ℝ → X p k), MemLp u 2 (timeMeasure 0 2) ∧
      HasWeakTimeDerivative p k 0 2 u
        (evolutionRhs p k (physicalLoad p k (fun _ => 0) (fun _ => 0) transversePulse) u) ∧
      ContinuousOn U (Icc 0 2) ∧
      (U =ᵐ[timeMeasure 0 2] fun r => stateInclusion p k (u r)) ∧
      U 0 = roughTransverseInitial p k ∧ 0 < ‖U 0‖ ^ 2 ∧
      (∀ w : W p k, stateInclusion p k w ≠ U 0) ∧
      (∀ r ∈ Icc (0 : ℝ) 2, stateLongitudinal p k (U r) = 0) ∧
      (∀ r ∈ Icc (0 : ℝ) 2, physicalHeight p k (U r) = 0) ∧
      ((fun r => stateFormLongitudinal p k (u r)) =ᵐ[timeMeasure 0 2] fun _ => 0) := by
  intro p k
  obtain ⟨u, U, hu, weak, continuousU, aeU, initial, _⟩ :=
    physical_traction_solution_exists_unique p k 0 2 (by norm_num) (fun _ => 0) (fun _ => 0)
      transversePulse (memLp_const _) (memLp_const _) transversePulse_memL2 (roughTransverseInitial p k)
  have projectedInitial : stateLongitudinal p k (U 0) = 0 := by
    rw [initial]
    exact stateLongitudinal_transverse_energyData p k _
  obtain ⟨projected, height, raw⟩ := pure_transverse_zero_surface p k (by norm_num : (0 : ℝ) < 2)
    U transversePulse_memL2 hu weak continuousU aeU projectedInitial
  refine ⟨u, U, hu, weak, continuousU, aeU, initial, ?_, ?_, projected, height, raw⟩
  · rw [initial]
    exact sq_pos_of_pos (norm_pos_iff.mpr (roughTransverseInitial_nonzero p k))
  · rw [initial]
    exact roughTransverseInitial_not_form p k

/-- The longitudinal pullback retains physical shear with the correct two phase signs. -/
theorem longitudinal_shear_is_preserved_in_both_phases (p : Point) (k : Frequency) :
    longitudinalLoadPullback p k (longitudinalLoad p k cosinePhase)
      (primitiveVelocity p k sinePhase 0) = (waveNumber k * p.1.depth)⁻¹ ∧
    longitudinalLoadPullback p k (longitudinalLoad p k sinePhase)
      (primitiveVelocity p k (-cosinePhase) 0) = (waveNumber k * p.1.depth)⁻¹ ∧
    0 < (waveNumber k * p.1.depth)⁻¹ := by
  have turnSine := both_phase_basis_signs.2.1
  have turnNegativeCosine := both_phase_basis_signs.2.2.1
  refine ⟨?_, ?_, inv_pos.mpr (mul_pos (waveNumber_pos k) p.2.depth)⟩
  · rw [longitudinalLoadPullback_longitudinalLoad, longitudinalLoad_apply,
      primitiveVelocity_longitudinal_trace, map_smul, turnSine, PiLp.inner_apply, Fin.sum_univ_two]
    simp [cosinePhase]
  · rw [longitudinalLoadPullback_longitudinalLoad, longitudinalLoad_apply,
      primitiveVelocity_longitudinal_trace, map_smul, turnNegativeCosine, PiLp.inner_apply, Fin.sum_univ_two]
    simp [sinePhase]

/-- A physical pressure equilibrium keeps its height under transverse pulses even when
the initial velocity carries a rough, nonzero transverse tail. -/
theorem pressure_height_robust_with_transverse_energy (p : Point) (k : Frequency)
    (n : PhaseVector) :
    ∃ (u : ℝ → W p k) (U : ℝ → X p k), MemLp u 2 (timeMeasure 0 2) ∧
      HasWeakTimeDerivative p k 0 2 u
        (evolutionRhs p k (physicalLoad p k (fun _ => n) (fun _ => 0) transversePulse) u) ∧
      ContinuousOn U (Icc 0 2) ∧
      (U =ᵐ[timeMeasure 0 2] fun r => stateInclusion p k (u r)) ∧
      U 0 = pressureState p k n + roughTransverseInitial p k ∧
      velocity p k (U 0) ≠ 0 ∧
      (∀ r ∈ Icc (0 : ℝ) 2, stateLongitudinal p k (U r) = pressureState p k n) ∧
      (∀ r ∈ Icc (0 : ℝ) 2, physicalHeight p k (U r) = pressureHeight p k n) := by
  obtain ⟨u, U, hu, weak, continuousU, aeU, initial, _⟩ :=
    physical_traction_solution_exists_unique p k 0 2 (by norm_num) (fun _ => n) (fun _ => 0)
      transversePulse (memLp_const _) (memLp_const _) transversePulse_memL2
      (pressureState p k n + roughTransverseInitial p k)
  have projectedInitial : stateLongitudinal p k (U 0) = pressureState p k n := by
    rw [initial, map_add, pressureState_longitudinal, roughTransverseInitial,
      stateLongitudinal_transverse_energyData, add_zero]
  obtain ⟨projected, height, _⟩ := pressure_equilibrium_transverse_robust p k
    (by norm_num : (0 : ℝ) < 2) n U transversePulse_memL2 hu weak continuousU aeU projectedInitial
  refine ⟨u, U, hu, weak, continuousU, aeU, initial, ?_, projected, height⟩
  intro zeroVelocity
  have transverseNonzero : velocity p k (roughTransverseInitial p k) ≠ 0 := by
    intro zeroTail
    apply roughTransverseInitial_nonzero p k
    apply state_ext p k
    · exact zeroTail
    · change heightScale p k • (0 : PhaseVector) = heightEnergy p k 0
      simp only [smul_zero, map_zero]
  apply transverseNonzero
  simpa only [initial, map_add, pressureState_velocity, zero_add] using zeroVelocity

section ExactAxiomGuards

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionContinuousProjection.projected_weak_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionContinuousProjection.projected_weak_solution

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionContinuousProjection.longitudinal_solution_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionContinuousProjection.longitudinal_solution_unique

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionContinuousProjection.transverse_surface_independence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionContinuousProjection.transverse_surface_independence

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionContinuousProjection.pure_transverse_zero_surface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionContinuousProjection.pure_transverse_zero_surface

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionContinuousProjection.pressure_equilibrium_transverse_robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionContinuousProjection.pressure_equilibrium_transverse_robust

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionContinuousProjectionRegressions.transverse_pulse_zero_surface_nonzero_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionContinuousProjectionRegressions.transverse_pulse_zero_surface_nonzero_energy

end ExactAxiomGuards
end
end Navier.Semantics.FreeSurfaceModeTractionContinuousProjectionRegressions
