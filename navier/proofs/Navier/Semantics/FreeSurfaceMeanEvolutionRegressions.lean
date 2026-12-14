import Navier.Semantics.FreeSurfaceFullEvolution

/-! Exact mean-sector controls: conserved volume, real shear, constrained
pressure, unit mean normalization and an ordinary step at weak entry. -/
namespace Navier.Semantics.FreeSurfaceMeanEvolutionRegressions

open Set Filter MeasureTheory FreeSurfaceMeanState FreeSurfaceMeanEvolution
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def zeroInput (p : Point) (a b : ℝ) : Input p a b where
  tangential := fun _ => 0
  normal := fun _ => 0
  tangential_memL2 := memLp_const _
  normal_memL2 := memLp_const _

private theorem constant_weak_derivative (p : Point) {a b : ℝ} (ordered : a < b) (d : W p) :
    FreeSurfaceMeanWeakEnergy.HasWeakTimeDerivative p a b (fun _ => d) (fun _ => 0) := by
  apply (FreeSurfaceMeanWeakEnergy.hasWeakTimeDerivative_iff p a b _ _).mpr
  intro θ smooth _ support
  have atA : θ a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl a) (support h).1)
  have atB : θ b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl b) (support h).2)
  have identity := FreeSurfaceMeanWeakTraceFormula.classical_boundary_formula p ordered
    (fun _ => d) (fun _ => 0) (fun _ => 0) (fun _ _ => hasDerivAt_const _ _)
    continuousOn_const (fun _ _ => map_zero _) θ (smooth.of_le (by norm_num))
  simpa only [atA, atB, zero_smul, smul_zero, integral_zero, zero_sub, add_zero, neg_zero] using identity

def heightEquilibrium (p : Point) (a b : ℝ) (ordered : a < b) (m : ℝ) :
    Solution (zeroInput p a b) (encodeState p 0 m) where
  raw := fun _ => 0
  kineticTrace := fun _ => 0
  raw_memL2 := memLp_const _
  equation := by
    have rhs : FreeSurfaceMeanWeakSolution.evolutionRhs p (load (zeroInput p a b)) (fun _ => 0) =
        (fun _ => 0) := by
      funext t
      simp only [FreeSurfaceMeanWeakSolution.evolutionRhs, load, zeroInput, map_zero, sub_self]
    rw [rhs]
    exact constant_weak_derivative p ordered 0
  continuous := continuousOn_const
  trace_ae := Filter.Eventually.of_forall (fun _ => (map_zero _).symm)
  initial_eq := by simp only [encodeState, state, velocity, PiLp.proj_apply, smul_zero]

theorem constant_mean_height_equilibrium (p : Point) {a b : ℝ} (ordered : a < b) (m t : ℝ) :
    physicalHeight p (trace (heightEquilibrium p a b ordered m) t) = m ∧
      pressure (zeroInput p a b) m t = p.1.density * p.1.gravity * m := by
  constructor
  · exact encodeState_physicalHeight p 0 m
  · simp only [pressure, zeroInput, sub_zero]

theorem zero_data_zero_energy (p : Point) {a b : ℝ} (ordered : a < b) :
    ∀ t, ‖trace (heightEquilibrium p a b ordered 0) t‖ ^ 2 = 0 := by
  intro t
  have same : trace (heightEquilibrium p a b ordered 0) t = encodeState p 0 0 := by
    apply PiLp.ext
    intro c
    cases c <;> simp [trace, heightEquilibrium, encodeState, state, heightEnergy]
  rw [same, encodeState_energy]
  simp

theorem every_zero_data_solution_is_zero (p : Point) {a b : ℝ} (ordered : a < b)
    (u : Solution (zeroInput p a b) (encodeState p 0 0)) :
    ∀ t ∈ Icc a b, ‖trace u t‖ ^ 2 = 0 := by
  have same := (solution_unique ordered u (heightEquilibrium p a b ordered 0)).1
  intro t ht
  rw [same ht]
  exact zero_data_zero_energy p ordered t

/-- The steady physical velocity is τ(z+h)/μ; d is its weighted y derivative. -/
def steadyRaw (p : Point) (τ : Cartesian) : W p :=
  WithLp.toLp 2 (fun i => (derivativeScale p * τ i) • FreeSurfacePrimitive.one)

theorem steady_top_velocity (p : Point) (τ : Cartesian) (i : Fin 2) :
    top p (steadyRaw p τ) i = (p.1.depth / p.1.viscosity) * τ i := by
  rw [top_apply]
  change derivativeScale p * FreeSurfacePrimitive.trace
    ((derivativeScale p * τ i) • FreeSurfacePrimitive.one) = _
  rw [map_smul, FreeSurfacePrimitive.trace_one, smul_eq_mul, mul_one]
  rw [← mul_assoc, ← pow_two, derivativeScale_sq]

theorem steady_physical_profile (p : Point) (τ : Cartesian) (i : Fin 2) {y : ℝ}
    (inside : y ∈ Icc 0 1) :
    formValue p (steadyRaw p τ) i y = (p.1.depth / p.1.viscosity) * τ i * y := by
  dsimp [formValue, steadyRaw]
  rw [FreeSurfacePrimitive.primitive_smul, FreeSurfacePrimitive.primitive_one inside]
  rw [← mul_assoc, ← mul_assoc, ← pow_two, derivativeScale_sq]

theorem steady_shear_work_dissipation (p : Point) (τ : Cartesian) :
    tractionLoad p τ (steadyRaw p τ) = (p.1.depth / p.1.viscosity) * ‖τ‖ ^ 2 ∧
      ‖steadyRaw p τ‖ ^ 2 = (p.1.depth / p.1.viscosity) * ‖τ‖ ^ 2 := by
  constructor
  · rw [tractionLoad_apply, PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [steady_top_velocity, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    ring
  · rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ‖(derivativeScale p * τ i) • FreeSurfacePrimitive.one‖ ^ 2 = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      FreeSurfacePrimitive.one_norm_sq, mul_one, mul_pow, derivativeScale_sq,
      Real.norm_eq_abs, sq_abs]

theorem pressure_fixed_load_shift_fails (p : Point) {a b : ℝ} (f : Input p a b)
    (m c t : ℝ) :
    -(pressure f m t + c) + p.1.density * p.1.gravity * m - f.normal t = -c ∧
      -(pressure f m t + c) + p.1.density * p.1.gravity * m - (f.normal t - c) = 0 := by
  dsimp [pressure]
  constructor <;> ring

theorem normal_load_has_zero_velocity_work (p : Point) {a b : ℝ} (f : Input p a b) (t : ℝ) :
    f.normal t * normalVelocity p t = 0 := by simp only [normalVelocity, mul_zero]

theorem constant_mean_unit_normalization (m : ℝ) :
    FreeSurfaceHorizontalRealization.patchMean (fun _ => m ^ 2) = m ^ 2 :=
  FreeSurfaceHorizontalRealization.patchMean_const _

theorem mean_height_energy_has_no_phase_duplication (p : Point) (m : ℝ) :
    ‖encodeState p 0 m‖ ^ 2 = p.1.density * p.1.gravity * m ^ 2 := by
  rw [encodeState_energy]
  simp

def stepInput (p : Point) (a b event : ℝ) (τ : Cartesian) : Input p a b where
  tangential := (Ici event).indicator (fun _ => τ)
  normal := fun _ => 0
  tangential_memL2 := (memLp_const _).indicator measurableSet_Ici
  normal_memL2 := memLp_const _

theorem ordinary_step_continuous_energy_entry (p : Point) {a b : ℝ} (ordered : a < b)
    (event : ℝ) (inside : event ∈ Icc a b) (τ : Cartesian) (initial : State p) :
    ∃ u : Solution (stepInput p a b event τ) initial,
      ContinuousWithinAt (trace u) (Icc a b) event ∧ trace u a = initial ∧
        (stepInput p a b event τ).tangential event = τ := by
  obtain ⟨u⟩ := solution_exists p a b ordered (stepInput p a b event τ) initial
  exact ⟨u,trace_continuous u event inside,trace_initial u,by simp only [stepInput, mem_Ici, le_refl, indicator_of_mem]⟩

theorem model_has_zero_body_and_kinematic_inputs (p : Point) (a b t : ℝ) :
    volumeForce p a b t = 0 ∧ kinematicRate p a b t = 0 := ⟨rfl,rfl⟩

end
end Navier.Semantics.FreeSurfaceMeanEvolutionRegressions
