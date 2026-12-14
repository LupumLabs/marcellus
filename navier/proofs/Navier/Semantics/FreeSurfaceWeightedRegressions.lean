import Navier.Semantics.FreeSurfaceWeightedEnergy
import Navier.Semantics.FreeSurfaceGlobalRegressions

/-! Infinite non-l1 scaled data with nonzero physical sine heights and genuine weighted pulses. -/

namespace Navier.Semantics.FreeSurfaceWeightedRegressions

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeIndex FreeSurfaceWeightedStateSpace FreeSurfaceWeightedEvolution FreeSurfaceWeightedEnergy
open FreeSurfaceGlobalRegressions
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeTractionContinuous
open FreeSurfaceModeTractionContinuousProjectionRegressions
open FreeSurfaceModeTractionRegressions
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- An unweighted consumer requires explicit physical erasure; no encoded-state coercion exists. -/
def explicitErasure (p : Point) (x : State p) : FreeSurfaceGlobalStateSpace.State p := by
  fail_if_success exact (fun y : FreeSurfaceGlobalStateSpace.State p => y) x
  exact erase p x

def sinePhase : PhaseVector := WithLp.toLp 2 ![0, 1]

def heightUnit (p : Point) (i : Index) : X p (frequency i) :=
  energyState p (frequency i) 0 sinePhase

theorem heightUnit_norm (p : Point) (i : Index) : ‖heightUnit p i‖ = 1 := by
  have phase : ‖sinePhase‖ ^ 2 = 1 := by
    simp [PiLp.norm_sq_eq_of_L2, sinePhase, Fin.sum_univ_two]
  have state := state_norm_sq p (frequency i) (heightUnit p i)
  rw [heightUnit, velocity_energyState, heightEnergy_energyState, norm_zero, zero_pow (by decide), zero_add, phase] at state
  change ‖heightUnit p i‖ ^ 2 = 1 at state
  nlinarith [norm_nonneg (heightUnit p i)]

def sineInitial (p : Point) : State p :=
  ⟨FreeSurfaceGlobalStateSpace.ofFamily (fun i => harmonic i • heightUnit p i) (by
    simpa only [norm_smul, heightUnit_norm, mul_one, Real.norm_eq_abs, sq_abs] using harmonic_squared_summable)⟩

theorem sineInitial_coordinate_norm (p : Point) (i : Index) : ‖(sineInitial p).scaled i‖ = harmonic i := by
  simp only [sineInitial, FreeSurfaceGlobalStateSpace.ofFamily_apply, norm_smul, heightUnit_norm,
    mul_one, Real.norm_eq_abs, abs_of_nonneg (harmonic_nonnegative i)]

theorem sineInitial_not_l1 (p : Point) : ¬ Summable (fun i => ‖(sineInitial p).scaled i‖) := by
  simpa only [sineInitial_coordinate_norm] using harmonic_not_summable

theorem sineInitial_physical_height (p : Point) (i : Index) :
    physicalHeight p (frequency i) (physicalCoordinate p (sineInitial p) i) =
      ((weight i)⁻¹ * harmonic i * (heightScale p (frequency i))⁻¹) • sinePhase := by
  simp only [physicalCoordinate, sineInitial, FreeSurfaceGlobalStateSpace.ofFamily_apply, heightUnit,
    map_smul, physicalHeight, smul_apply, heightEnergy_energyState, smul_smul]

theorem sineInitial_sine_positive (p : Point) (n : ℕ) :
    0 < (physicalHeight p (frequency (xAxis n)) (physicalCoordinate p (sineInitial p) (xAxis n))) 1 := by
  rw [sineInitial_physical_height]
  change 0 < ((weight (xAxis n))⁻¹ * harmonic (xAxis n) *
    (heightScale p (frequency (xAxis n)))⁻¹) * 1
  rw [harmonic_xAxis]
  have := weight_pos (xAxis n)
  have := heightScale_pos p (frequency (xAxis n))
  positivity

def weightedPulseInput (p : Point) : Input p 0 2 := ofScaledInput (harmonicPulseInput p)

theorem weighted_pulses_are_nonzero (p : Point) : ∀ n : ℕ,
    0 < physicalLoad p (frequency (xAxis n))
      ((weightedPulseInput p).normal (xAxis n)) ((weightedPulseInput p).longitudinal (xAxis n))
      ((weightedPulseInput p).transverse (xAxis n)) 1
      (primitiveVelocity p (frequency (xAxis n)) 0 transversePhases) := by
  intro n
  have positive := (infinite_pulse_loads_are_nonzero p n).1
  change 0 < physicalLoad p (frequency (xAxis n))
    (fun r => (weight (xAxis n))⁻¹ • (harmonicPulseInput p).normal (xAxis n) r)
    (fun r => (weight (xAxis n))⁻¹ • (harmonicPulseInput p).longitudinal (xAxis n) r)
    (fun r => (weight (xAxis n))⁻¹ • (harmonicPulseInput p).transverse (xAxis n) r) 1 _
  rw [physicalLoad_smul, smul_apply, smul_eq_mul]
  exact mul_pos (inv_pos.mpr (weight_pos _)) positive

/-- Initial weighted coordinates are genuinely infinite and non-l1; physical heights have sine content. -/
theorem infinite_sine_weighted_evolution (p : Point) :
    ∃ solution : Solution (weightedPulseInput p) (sineInitial p),
      ContinuousOn (trace solution) (Icc 0 2) ∧ trace solution 0 = sineInitial p ∧
      (¬ Summable (fun i => ‖(trace solution 0).scaled i‖)) ∧
      (∀ n : ℕ, 0 < (physicalHeight p (frequency (xAxis n))
        (physicalCoordinate p (trace solution 0) (xAxis n))) 1) ∧
      TendstoUniformlyOn (fun s r => truncate s (trace solution r)) (trace solution) atTop (Icc 0 2) ∧
      (∀ᵐ r ∂timeMeasure 0 2, Summable (fun i => dissipation solution i r)) ∧
      (∀ r ∈ Icc (0 : ℝ) 2, ‖trace solution r‖ ^ 2 +
        (∫ t in (0 : ℝ)..r, ∑' i, dissipation solution i t) ≤
          ‖sineInitial p‖ ^ 2 + ∫ t in (0 : ℝ)..r, ∑' i, budgetDensity (weightedPulseInput p) i t) ∧
      (∀ r, (erasedSolution solution).trace r = erase p (trace solution r)) := by
  obtain ⟨solution, continuous, initial, _⟩ := solution_exists p 0 2 (by norm_num) (weightedPulseInput p) (sineInitial p)
  refine ⟨solution, continuous, initial, ?_, ?_, uniform_weighted_truncation (by norm_num) solution,
    (dissipation_series (by norm_num) solution).1,
    weighted_initial_energy_bound (by norm_num) solution, fun r => erasedSolution_trace solution r⟩
  · simpa only [initial] using sineInitial_not_l1 p
  · simpa only [initial] using sineInitial_sine_positive p

section ExactAxiomGuards

/-- info: 'Navier.Semantics.FreeSurfaceWeightedStateSpace.physical_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedStateSpace.physical_energy

/-- info: 'Navier.Semantics.FreeSurfaceWeightedEvolution.erasedSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedEvolution.erasedSolution

/-- info: 'Navier.Semantics.FreeSurfaceWeightedEvolution.solution_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedEvolution.solution_exists

/-- info: 'Navier.Semantics.FreeSurfaceWeightedEnergy.dissipation_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedEnergy.dissipation_series

/-- info: 'Navier.Semantics.FreeSurfaceWeightedEnergy.weighted_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedEnergy.weighted_energy_bound

/-- info: 'Navier.Semantics.FreeSurfaceWeightedEnergy.weighted_load_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedEnergy.weighted_load_comparison

/-- info: 'Navier.Semantics.FreeSurfaceWeightedRegressions.infinite_sine_weighted_evolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedRegressions.infinite_sine_weighted_evolution

end ExactAxiomGuards

end
end Navier.Semantics.FreeSurfaceWeightedRegressions
