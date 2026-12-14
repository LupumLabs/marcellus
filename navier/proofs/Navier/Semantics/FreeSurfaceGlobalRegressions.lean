import Navier.Semantics.FreeSurfaceGlobalProjection
import Navier.Semantics.FreeSurfaceModeTractionContinuousProjectionRegressions
import Mathlib.Analysis.PSeries

/-! Genuine infinite-support lp2 data, a non-l1 control, and physical transverse pulses. -/

namespace Navier.Semantics.FreeSurfaceGlobalRegressions

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeIndex FreeSurfaceGlobalStateSpace FreeSurfaceCountableEnergy FreeSurfaceGlobalTraction
open FreeSurfaceGlobalEvolution FreeSurfaceGlobalEnergy FreeSurfaceGlobalProjection
open FreeSurfaceModeTractionEvolution FreeSurfaceModeTractionRegressions
open FreeSurfaceModeTractionContinuousProjectionRegressions
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem both_axes_and_signs_canonicalize :
    (canonical ⟨![1, 0], by decide⟩) = xAxis 0 ∧
    (canonical ⟨![-1, 0], by decide⟩) = xAxis 0 ∧
    (canonical ⟨![0, 1], by decide⟩) = yAxis 0 ∧
    (canonical ⟨![0, -1], by decide⟩) = yAxis 0 := by
  unfold canonical
  norm_num [Positive, xAxis, yAxis]

def harmonic (i : Index) : ℝ :=
  Function.extend xAxis (fun n : ℕ => ((n : ℝ) + 1)⁻¹) (fun _ => 0) i

theorem harmonic_xAxis (n : ℕ) : harmonic (xAxis n) = ((n : ℝ) + 1)⁻¹ :=
  xAxis_injective.extend_apply _ _ n

theorem harmonic_outside {i : Index} (outside : i ∉ Set.range xAxis) : harmonic i = 0 :=
  Function.extend_apply' _ _ i outside

theorem harmonic_nonnegative (i : Index) : 0 ≤ harmonic i := by
  by_cases h : i ∈ Set.range xAxis
  · obtain ⟨n, rfl⟩ := h
    rw [harmonic_xAxis]
    positivity
  · rw [harmonic_outside h]

theorem harmonic_squared_summable : Summable (fun i => harmonic i ^ 2) := by
  have natural : Summable (fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ 2) := by
    have shifted := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    simpa only [Nat.cast_add, Nat.cast_one, inv_pow] using shifted
  apply (xAxis_injective.summable_iff (f := fun i => harmonic i ^ 2)
    (fun i hi => by rw [harmonic_outside hi]; norm_num)).mp
  simpa only [Function.comp_def, harmonic_xAxis] using natural

theorem harmonic_not_summable : ¬ Summable harmonic := by
  intro h
  have natural := h.comp_injective xAxis_injective
  have shifted : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) := by
    simpa only [Function.comp_def, harmonic_xAxis, Nat.cast_add, Nat.cast_one] using natural
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp shifted)

def unitTransverse (p : Point) (i : Index) : X p (frequency i) :=
  ‖roughTransverseInitial p (frequency i)‖⁻¹ • roughTransverseInitial p (frequency i)

theorem unitTransverse_norm (p : Point) (i : Index) : ‖unitTransverse p i‖ = 1 := by
  rw [unitTransverse, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (roughTransverseInitial_nonzero p (frequency i)))

theorem unitTransverse_projection (p : Point) (i : Index) :
    stateLongitudinal p (frequency i) (unitTransverse p i) = 0 := by
  rw [unitTransverse, map_smul, roughTransverseInitial, stateLongitudinal_transverse_energyData, smul_zero]

def harmonicInitial (p : Point) : State p :=
  ofFamily (fun i => harmonic i • unitTransverse p i) (by
    simpa only [norm_smul, unitTransverse_norm, mul_one, Real.norm_eq_abs, sq_abs] using harmonic_squared_summable)

theorem harmonicInitial_coordinate_norm (p : Point) (i : Index) : ‖harmonicInitial p i‖ = harmonic i := by
  simp only [harmonicInitial, ofFamily_apply, norm_smul, unitTransverse_norm, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (harmonic_nonnegative i)]

theorem harmonicInitial_not_l1 (p : Point) : ¬ Summable (fun i => ‖harmonicInitial p i‖) := by
  simpa only [harmonicInitial_coordinate_norm] using harmonic_not_summable

theorem harmonicInitial_infinite_nonzero_coordinates (p : Point) :
    ∀ n : ℕ, harmonicInitial p (xAxis n) ≠ 0 := by
  intro n
  apply norm_ne_zero_iff.mp
  rw [harmonicInitial_coordinate_norm, harmonic_xAxis]
  positivity

theorem harmonicInitial_projection (p : Point) : longitudinal p (harmonicInitial p) = 0 := by
  apply lp.ext
  funext i
  change stateLongitudinal p (frequency i) (harmonic i • unitTransverse p i) = 0
  rw [map_smul, unitTransverse_projection, smul_zero]

theorem harmonic_pulse_budget_summable (p : Point) : Summable (fun i => ∫ r,
    FreeSurfaceModeTractionContinuous.tractionBudgetDensity p (frequency i) (fun _ => 0) (fun _ => 0)
      (fun r => harmonic i • transversePulse r) r ∂timeMeasure 0 2) := by
  let C : ℝ := ∫ r, ‖transversePulse r‖ ^ 2 ∂timeMeasure 0 2
  have nonnegativeC : 0 ≤ C := integral_nonneg (fun r => sq_nonneg ‖transversePulse r‖)
  have viscosity := p.2.viscosity
  have identity (i : Index) : (∫ r,
      FreeSurfaceModeTractionContinuous.tractionBudgetDensity p (frequency i) (fun _ => 0) (fun _ => 0)
        (fun r => harmonic i • transversePulse r) r ∂timeMeasure 0 2) =
        (harmonic i ^ 2 / (p.1.viscosity * waveNumber (frequency i))) * C := by
    have pointwise (r : ℝ) :
        FreeSurfaceModeTractionContinuous.tractionBudgetDensity p (frequency i) (fun _ => 0) (fun _ => 0)
          (fun r => harmonic i • transversePulse r) r =
          (harmonic i ^ 2 / (p.1.viscosity * waveNumber (frequency i))) * ‖transversePulse r‖ ^ 2 := by
      simp only [FreeSurfaceModeTractionContinuous.tractionBudgetDensity, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_div, zero_add,
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [pointwise]
    exact integral_const_mul _ _
  have bound (i : Index) : (∫ r,
      FreeSurfaceModeTractionContinuous.tractionBudgetDensity p (frequency i) (fun _ => 0) (fun _ => 0)
        (fun r => harmonic i • transversePulse r) r ∂timeMeasure 0 2) ≤
        (C / p.1.viscosity) * harmonic i ^ 2 := by
    have denominator := le_mul_of_one_le_right viscosity.le (waveNumber_ge_one (frequency i))
    have inverseBound := one_div_le_one_div_of_le viscosity denominator
    rw [identity]
    calc
      _ = (C * harmonic i ^ 2) * (1 / (p.1.viscosity * waveNumber (frequency i))) := by ring
      _ ≤ (C * harmonic i ^ 2) * (1 / p.1.viscosity) :=
        mul_le_mul_of_nonneg_left inverseBound (mul_nonneg nonnegativeC (sq_nonneg _))
      _ = (C / p.1.viscosity) * harmonic i ^ 2 := by ring
  apply Summable.of_nonneg_of_le _ bound (harmonic_squared_summable.mul_left (C / p.1.viscosity))
  intro i
  rw [identity]
  exact mul_nonneg (div_nonneg (sq_nonneg _) (mul_pos viscosity (waveNumber_pos (frequency i))).le) nonnegativeC

def harmonicPulseInput (p : Point) : Input p 0 2 where
  normal := fun _ _ => 0
  longitudinal := fun _ _ => 0
  transverse := fun i r => harmonic i • transversePulse r
  normal_memL2 := fun _ => memLp_const _
  longitudinal_memL2 := fun _ => memLp_const _
  transverse_memL2 := fun i => transversePulse_memL2.const_smul (harmonic i)
  budget_summable := harmonic_pulse_budget_summable p

theorem infinite_pulse_loads_are_nonzero (p : Point) : ∀ n : ℕ,
    0 < modalLoad (harmonicPulseInput p) (xAxis n) 1
      (primitiveVelocity p (frequency (xAxis n)) 0 transversePhases) ∧
      modalLoad (harmonicPulseInput p) (xAxis n) (3 / 2) = 0 := by
  intro n
  have pulseAtOne := (transversePulse_is_actual_nonzero_load p (frequency (xAxis n))).1
  have pulseLater := (transversePulse_is_actual_nonzero_load p (frequency (xAxis n))).2.1
  refine ⟨?_, ?_⟩
  · simp only [modalLoad, harmonicPulseInput, FreeSurfaceModeTractionContinuous.physicalLoad,
      FreeSurfaceModeTraction.tractionLoad, map_zero, zero_add,
      FreeSurfaceModeTraction.transverseLoad_apply, primitiveVelocity_transverse_trace,
      pulseAtOne, real_inner_smul_left]
    have squared : inner ℝ transversePhases transversePhases = 34 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      norm_num [transversePhases, Real.inner_apply]
    rw [squared, harmonic_xAxis]
    positivity
  · simp only [modalLoad, harmonicPulseInput, FreeSurfaceModeTractionContinuous.physicalLoad,
      FreeSurfaceModeTraction.tractionLoad, map_zero, zero_add, pulseLater, smul_zero]

/-- The actual countable solution accepts non-l1 initial energy and infinitely many nonzero
physical pulses, while retaining uniform lp2 tails, summed dissipation and transverse decoupling. -/
theorem infinite_harmonic_transverse_evolution (p : Point) :
    ∃ solution : Solution (harmonicPulseInput p) (harmonicInitial p),
      ContinuousOn solution.trace (Icc 0 2) ∧ solution.trace 0 = harmonicInitial p ∧
      (∀ n : ℕ, solution.trace 0 (xAxis n) ≠ 0) ∧
      (¬ Summable (fun i => ‖harmonicInitial p i‖)) ∧
      TendstoUniformlyOn (fun s r => truncate s (solution.trace r)) solution.trace atTop (Icc 0 2) ∧
      (∀ᵐ r ∂timeMeasure 0 2, Summable (fun i => dissipation solution i r)) ∧
      (∀ r ∈ Icc (0 : ℝ) 2, ‖solution.trace r‖ ^ 2 +
        (∫ t in (0 : ℝ)..r, ∑' i, dissipation solution i t) ≤
          ‖harmonicInitial p‖ ^ 2 + ∫ t in (0 : ℝ)..r, ∑' i, budgetDensity (harmonicPulseInput p) i t) ∧
      (∀ r ∈ Icc (0 : ℝ) 2, longitudinal p (solution.trace r) = 0) ∧
      (∀ i r, r ∈ Icc (0 : ℝ) 2 → physicalHeight p (frequency i) (solution.trace r i) = 0) ∧
      (∀ r, r ∉ Icc (0 : ℝ) 2 → solution.trace r = 0) := by
  obtain ⟨solution, outside⟩ := solution_exists p 0 2 (by norm_num) (harmonicPulseInput p) (harmonicInitial p)
  obtain ⟨projection, height⟩ := FreeSurfaceGlobalProjection.pure_transverse_zero_surface
    (by norm_num : (0 : ℝ) < 2) solution (fun _ => rfl) (fun _ => rfl) (harmonicInitial_projection p)
  refine ⟨solution, solution.continuous, solution.initial_eq, ?_, harmonicInitial_not_l1 p,
    uniform_truncation_convergence (by norm_num) solution,
    (dissipation_series (by norm_num) solution).1,
    global_initial_energy_bound (by norm_num) solution, projection, height, outside⟩
  intro n
  rw [solution.initial_eq]
  exact harmonicInitial_infinite_nonzero_coordinates p n

section ExactAxiomGuards

/-- info: 'Navier.Semantics.FreeSurfaceGlobalStateSpace.continuousOn_of_squared_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceGlobalStateSpace.continuousOn_of_squared_bound

/-- info: 'Navier.Semantics.FreeSurfaceCountableEnergy.nonnegative_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCountableEnergy.nonnegative_series

/-- info: 'Navier.Semantics.FreeSurfaceGlobalEvolution.solution_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceGlobalEvolution.solution_exists

/-- info: 'Navier.Semantics.FreeSurfaceGlobalEvolution.uniform_truncation_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceGlobalEvolution.uniform_truncation_convergence

/-- info: 'Navier.Semantics.FreeSurfaceGlobalEnergy.global_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceGlobalEnergy.global_energy_bound

/-- info: 'Navier.Semantics.FreeSurfaceGlobalEnergy.raw_form_energy_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceGlobalEnergy.raw_form_energy_series

/-- info: 'Navier.Semantics.FreeSurfaceGlobalEnergy.global_load_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceGlobalEnergy.global_load_comparison

/-- info: 'Navier.Semantics.FreeSurfaceGlobalProjection.projectedSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceGlobalProjection.projectedSolution

/-- info: 'Navier.Semantics.FreeSurfaceGlobalRegressions.harmonicInitial_not_l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceGlobalRegressions.harmonicInitial_not_l1

/-- info: 'Navier.Semantics.FreeSurfaceGlobalRegressions.infinite_harmonic_transverse_evolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceGlobalRegressions.infinite_harmonic_transverse_evolution

end ExactAxiomGuards

end
end Navier.Semantics.FreeSurfaceGlobalRegressions
