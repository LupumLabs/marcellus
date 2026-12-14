import Navier.Semantics.FreeSurfaceModeTractionContinuous
import Navier.Semantics.FreeSurfaceModeTractionEvolution
import Navier.Semantics.FreeSurfaceModeTractionRegressions
import Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions
import Navier.Semantics.FreeSurfaceModeFamilyRegressions

/-! Actual L2 loads, arbitrary non-form initial states, and pressure equilibrium. -/

namespace Navier.Semantics.FreeSurfaceModeTractionContinuousRegressions

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open FreeSurfaceModeTraction FreeSurfaceModeTractionContinuous FreeSurfaceModeTractionEvolution
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- The zero-data solution is zero at every time, and its raw form history is zero a.e. -/
theorem zero_data_solution_is_zero (p : Point) (k : Frequency)
    (a b : ℝ) (ordered : a < b) :
    ∃ (u : ℝ → W p k) (U : ℝ → X p k), MemLp u 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p k a b u
        (evolutionRhs p k (physicalLoad p k (fun _ => 0) (fun _ => 0) (fun _ => 0)) u) ∧
      ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r)) ∧ U a = 0 ∧
      EqOn U (fun _ => 0) (Icc a b) ∧ (u =ᵐ[timeMeasure a b] fun _ => 0) := by
  have rhsZero : evolutionRhs p k (physicalLoad p k (fun _ => 0) (fun _ => 0) (fun _ => 0))
      (fun _ => 0) = fun _ => 0 := by
    funext r
    simp only [evolutionRhs, physicalLoad, tractionLoad, map_zero, add_zero, sub_zero]
  have weakZero : HasWeakTimeDerivative p k a b (fun _ => 0)
      (evolutionRhs p k (physicalLoad p k (fun _ => 0) (fun _ => 0) (fun _ => 0)) (fun _ => 0)) := by
    rw [rhsZero]
    exact FreeSurfaceHilbertWeakEnergyRegressions.constant_form_history_has_actual_weak_derivative
      (stateInclusion p k) ordered 0
  obtain ⟨u, U, hu, weak, continuousU, aeU, atInitial, _, _, unique⟩ :=
    physical_traction_solution_exists_unique p k a b ordered (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (memLp_const _) (memLp_const _) (memLp_const _) 0
  obtain ⟨same, rawSame⟩ := unique (fun _ => 0) (fun _ => 0) (memLp_const _) weakZero
    continuousOn_const (ae_of_all _ (fun _ => (map_zero _).symm)) rfl
  exact ⟨u, U, hu, weak, continuousU, aeU, atInitial,
    fun r hr => (same hr).symm, rawSame.symm⟩

def testPhase : PhaseVector := WithLp.toLp 2 ![(1 : ℝ), 0]

/-- This admitted pulse is a nonzero physical boundary functional, checked on an actual velocity. -/
theorem nonzero_transverse_pulse_is_admitted (p : Point) (k : Frequency) (initial : X p k) :
    let t : ℝ → PhaseVector := (Ioc (0 : ℝ) 1).indicator (fun _ => testPhase)
    physicalLoad p k (fun _ => 0) (fun _ => 0) t 1
      (FreeSurfaceModeTractionRegressions.primitiveVelocity p k 0 testPhase) = 1 ∧
      physicalLoad p k (fun _ => 0) (fun _ => 0) t (3 / 2) = 0 ∧
      ∃ (u : ℝ → W p k) (U : ℝ → X p k), MemLp u 2 (timeMeasure 0 2) ∧
        HasWeakTimeDerivative p k 0 2 u
          (evolutionRhs p k (physicalLoad p k (fun _ => 0) (fun _ => 0) t) u) ∧
        ContinuousOn U (Icc 0 2) ∧
        (U =ᵐ[timeMeasure 0 2] fun r => stateInclusion p k (u r)) ∧ U 0 = initial := by
  intro t
  have ht : MemLp t 2 (timeMeasure 0 2) := (memLp_const testPhase).indicator measurableSet_Ioc
  obtain ⟨u, U, hu, weak, continuousU, aeU, atInitial, _⟩ :=
    physical_traction_solution_exists_unique p k 0 2 (by norm_num) (fun _ => 0) (fun _ => 0)
      t (memLp_const _) (memLp_const _) ht initial
  refine ⟨?_, ?_, u, U, hu, weak, continuousU, aeU, atInitial⟩
  · simp only [physicalLoad, tractionLoad, map_zero, zero_add,
      transverseLoad_apply, FreeSurfaceModeTractionRegressions.primitiveVelocity_transverse_trace]
    have atOne : t 1 = testPhase := by simp [t]
    rw [atOne, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [testPhase, Real.inner_apply]
  · norm_num [physicalLoad, tractionLoad, t]

/-- Every mode admits initial kinetic states that have no form-space lift. -/
theorem arbitrary_nonform_initial_is_admitted (p : Point) (k : Frequency)
    (a b : ℝ) (ordered : a < b) :
    ∃ initial : X p k, (∀ w : W p k, stateInclusion p k w ≠ initial) ∧
      ∃ (u : ℝ → W p k) (U : ℝ → X p k), MemLp u 2 (timeMeasure a b) ∧
        HasWeakTimeDerivative p k a b u
          (evolutionRhs p k (physicalLoad p k (fun _ => 0) (fun _ => 0) (fun _ => 0)) u) ∧
        ContinuousOn U (Icc a b) ∧
        (U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r)) ∧ U a = initial := by
  have proper := stateInclusion_not_surjective p k
  simp only [Function.Surjective, not_forall, not_exists] at proper
  obtain ⟨initial, outside⟩ := proper
  obtain ⟨u, U, hu, weak, continuousU, aeU, atInitial, _⟩ :=
    physical_traction_solution_exists_unique p k a b ordered (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (memLp_const _) (memLp_const _) (memLp_const _) initial
  exact ⟨initial, outside, u, U, hu, weak, continuousU, aeU, atInitial⟩

/-- Discontinuous physical tractions in all three channels are within the temporal contract. -/
theorem discontinuous_three_channel_inputs (p : Point) (k : Frequency)
    (initial : X p k) (n0 l0 t0 : PhaseVector) :
    let n : ℝ → PhaseVector := (Ioc (0 : ℝ) 1).indicator (fun _ => n0)
    let l : ℝ → PhaseVector := (Ioc (0 : ℝ) 1).indicator (fun _ => l0)
    let t : ℝ → PhaseVector := (Ioc (0 : ℝ) 1).indicator (fun _ => t0)
    n 1 = n0 ∧ l 1 = l0 ∧ t 1 = t0 ∧ n (3 / 2) = 0 ∧ l (3 / 2) = 0 ∧ t (3 / 2) = 0 ∧
      ∃ (u : ℝ → W p k) (U : ℝ → X p k), MemLp u 2 (timeMeasure 0 2) ∧
        HasWeakTimeDerivative p k 0 2 u (evolutionRhs p k (physicalLoad p k n l t) u) ∧
        ContinuousOn U (Icc 0 2) ∧
        (U =ᵐ[timeMeasure 0 2] fun r => stateInclusion p k (u r)) ∧ U 0 = initial ∧
        ∀ r ∈ Icc (0 : ℝ) 2,
          ‖U r‖ ^ 2 + (∫ x in (0 : ℝ)..r, ‖formVelocity p k (u x)‖ ^ 2) ≤
            ‖initial‖ ^ 2 + ∫ x in (0 : ℝ)..r, tractionBudgetDensity p k n l t x := by
  intro n l t
  have hn : MemLp n 2 (timeMeasure 0 2) := (memLp_const n0).indicator measurableSet_Ioc
  have hl : MemLp l 2 (timeMeasure 0 2) := (memLp_const l0).indicator measurableSet_Ioc
  have ht : MemLp t 2 (timeMeasure 0 2) := (memLp_const t0).indicator measurableSet_Ioc
  obtain ⟨u, U, hu, weak, continuousU, aeU, atInitial, _, bound, _⟩ :=
    physical_traction_solution_exists_unique p k 0 2 (by norm_num) n l t hn hl ht initial
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, u, U, hu, weak, continuousU, aeU, atInitial, bound⟩ <;>
    norm_num [n, l, t]

/-- Uniqueness identifies the constructed solution with the physical pressure equilibrium. -/
theorem pressure_equilibrium_continuous (p : Point) (k : Frequency)
    (a b : ℝ) (ordered : a < b) (n : PhaseVector) :
    ∃ (u : ℝ → W p k) (U : ℝ → X p k),
      MemLp u 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p k a b u
        (evolutionRhs p k (physicalLoad p k (fun _ => n) (fun _ => 0) (fun _ => 0)) u) ∧
      ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r)) ∧
      U a = pressureState p k n ∧
      (∀ r ∈ Icc a b, U r = pressureState p k n) ∧
      (∀ r ∈ Icc a b, physicalHeight p k (U r) = (restoringWeight p k)⁻¹ • n) := by
  let f := physicalLoad p k (fun _ => n) (fun _ => 0) (fun _ => 0)
  have rhsZero : evolutionRhs p k f (fun _ => pressureForm p k n) = fun _ => 0 := by
    funext r
    simp only [evolutionRhs, f, physicalLoad, tractionLoad, map_zero, add_zero,
      pressureForm_balance, sub_self]
  have constantWeak :=
    FreeSurfaceHilbertWeakEnergyRegressions.constant_form_history_has_actual_weak_derivative
      (stateInclusion p k) ordered (pressureForm p k n)
  have weakEquilibrium : HasWeakTimeDerivative p k a b (fun _ => pressureForm p k n)
      (evolutionRhs p k f (fun _ => pressureForm p k n)) := by
    rw [rhsZero]
    exact constantWeak
  obtain ⟨u, U, hu, weak, continuousU, aeU, atInitial, _, _, unique⟩ :=
    physical_traction_solution_exists_unique p k a b ordered (fun _ => n) (fun _ => 0)
      (fun _ => 0) (memLp_const _) (memLp_const _) (memLp_const _) (pressureState p k n)
  have same := (unique (fun _ => pressureForm p k n) (fun _ => pressureState p k n)
    (memLp_const _) weakEquilibrium continuousOn_const
    (ae_of_all _ (fun _ => (pressureForm_inclusion p k n).symm)) rfl).1
  refine ⟨u, U, hu, weak, continuousU, aeU, atInitial, ?_, ?_⟩
  · intro r hr
    exact (same hr).symm
  · intro r hr
    rw [← same hr, pressureState_physicalHeight]
    rfl

/-- The first left boundary keeps its negative sign even without an initial form lift. -/
theorem initial_boundary_negative_sign (p : Point) (k : Frequency)
    (a b : ℝ) (ordered : a < b) (f : ℝ → StrongDual ℝ (V p k))
    (hf : MemLp f 2 (timeMeasure a b)) (initial : X p k) :
    ∃ u : ℝ → W p k, MemLp u 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p k a b u (evolutionRhs p k f u) ∧
      (∫ r, deriv (FreeSurfaceModeWeakTraceFormula.leftTest a b) r •
        FreeSurfaceModeWeakEnergy.formPivot p k (u r) ∂timeMeasure a b) +
      (∫ r, FreeSurfaceModeWeakTraceFormula.leftTest a b r •
        evolutionRhs p k f u r ∂timeMeasure a b) = -pivot p k initial := by
  obtain ⟨u, hu, _, weak, boundary⟩ :=
    FreeSurfaceModeWeakSolution.exists_weak_history p k a b ordered f hf initial
  refine ⟨u, hu, weak, ?_⟩
  simpa only [(FreeSurfaceModeWeakTraceFormula.leftTest_endpoints ordered).1, one_smul] using
    boundary (FreeSurfaceModeWeakTraceFormula.leftTest a b)
      ((FreeSurfaceModeWeakTraceFormula.leftTest_contDiff a b).of_le (by norm_num))
      (FreeSurfaceModeWeakTraceFormula.leftTest_endpoints ordered).2

section ExactAxiomGuards

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakSolution.weak_solution_exists_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakSolution.weak_solution_exists_energy

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakUniqueness.weak_solution_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakUniqueness.weak_solution_exists_unique

/-- info: 'Navier.Semantics.FreeSurfaceModeWeakUniqueness.load_comparison_dissipation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeWeakUniqueness.load_comparison_dissipation

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionContinuous.physical_traction_solution_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionContinuous.physical_traction_solution_exists_unique

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionContinuous.physical_energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionContinuous.physical_energy_identity

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionContinuous.physical_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionContinuous.physical_energy_bound

end ExactAxiomGuards

end
end Navier.Semantics.FreeSurfaceModeTractionContinuousRegressions
