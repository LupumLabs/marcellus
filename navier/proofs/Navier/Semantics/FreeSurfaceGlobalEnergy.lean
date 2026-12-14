import Navier.Semantics.FreeSurfaceGlobalEvolution

/-! Global state and time-integrated form energy, with all series convergence explicit. -/

namespace Navier.Semantics.FreeSurfaceGlobalEnergy

open Set Filter MeasureTheory FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeIndex
open FreeSurfaceGlobalStateSpace FreeSurfaceCountableEnergy FreeSurfaceGlobalTraction FreeSurfaceGlobalEvolution
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def dissipation {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (i : Index) (r : ℝ) : ℝ :=
  ‖formVelocity p (frequency i) (solution.raw i r)‖ ^ 2

theorem dissipation_integrable {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (i : Index) :
    Integrable (dissipation solution i) (timeMeasure a b) :=
  ((formVelocity p (frequency i)).comp_memLp' (solution.raw_memL2 i)).integrable_norm_pow (by norm_num)

theorem integrated_dissipation_le_budget {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) (i : Index) :
    (∫ r, dissipation solution i r ∂timeMeasure a b) ≤ stateBudget f initial i := by
  have bound := modal_energy_bound ordered solution i a ⟨le_rfl, ordered.le⟩ b ⟨ordered.le, le_rfl⟩ ordered.le
  rw [solution.initial_eq] at bound
  rw [← time_integral_eq_interval ordered.le (budgetDensity f i)] at bound
  rw [time_integral_eq_interval ordered.le]
  change ‖solution.trace b i‖ ^ 2 + (∫ r in a..b, dissipation solution i r) ≤ stateBudget f initial i at bound
  linarith [sq_nonneg ‖solution.trace b i‖]

theorem integrated_dissipation_summable {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) :
    Summable (fun i => ∫ r, dissipation solution i r ∂timeMeasure a b) :=
  Summable.of_nonneg_of_le (fun i => integral_nonneg (fun r => sq_nonneg ‖formVelocity p (frequency i) (solution.raw i r)‖))
    (integrated_dissipation_le_budget ordered solution) (stateBudget_summable f initial)

/-- Tonelli first proves a.e. squared form-velocity summability and genuine integrability. -/
theorem dissipation_series {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) :
    (∀ᵐ r ∂timeMeasure a b, Summable (fun i => dissipation solution i r)) ∧
      Integrable (fun r => ∑' i, dissipation solution i r) (timeMeasure a b) ∧
      (∫ r, ∑' i, dissipation solution i r ∂timeMeasure a b) =
        ∑' i, ∫ r, dissipation solution i r ∂timeMeasure a b :=
  nonnegative_series (timeMeasure a b) (dissipation solution) (dissipation_integrable solution)
    (fun i r => sq_nonneg ‖formVelocity p (frequency i) (solution.raw i r)‖) (integrated_dissipation_summable ordered solution)

theorem subinterval_dissipation_summable {p : Point} {a b s t : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (order : s ≤ t) :
    Summable (fun i => ∫ r in s..t, dissipation solution i r) :=
  Summable.of_nonneg_of_le (fun i => interval_integral_nonnegative order (fun r => sq_nonneg ‖formVelocity p (frequency i) (solution.raw i r)‖))
    (fun i => nonnegative_interval_le (dissipation_integrable solution i) (fun r => sq_nonneg ‖formVelocity p (frequency i) (solution.raw i r)‖) hs ht order)
    (integrated_dissipation_summable ordered solution)

/-- The infinite modal energy bound includes the actual integral of the summed squared form velocities. -/
theorem global_energy_bound {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖solution.trace t‖ ^ 2 + (∫ r in s..t, ∑' i, dissipation solution i r) ≤
        ‖solution.trace s‖ ^ 2 + ∫ r in s..t, ∑' i, budgetDensity f i r := by
  intro s hs t ht order
  have dSum := subinterval_dissipation_summable ordered solution hs ht order
  have bSum := subinterval_budget_summable f hs ht order
  have compared := Summable.tsum_le_tsum
    (fun i => modal_energy_bound ordered solution i s hs t ht order)
    ((lp2_summable (solution.trace t)).add dSum) ((lp2_summable (solution.trace s)).add bSum)
  change (∑' i, (‖solution.trace t i‖ ^ 2 + ∫ r in s..t, dissipation solution i r)) ≤
    (∑' i, (‖solution.trace s i‖ ^ 2 + ∫ r in s..t, budgetDensity f i r)) at compared
  rw [(lp2_summable (solution.trace t)).tsum_add dSum,
    (lp2_summable (solution.trace s)).tsum_add bSum,
    ← lp2_norm_sq (solution.trace t), ← lp2_norm_sq (solution.trace s)] at compared
  have dIdentity := (nonnegative_subinterval_series (dissipation solution) (dissipation_integrable solution)
    (fun i r => sq_nonneg ‖formVelocity p (frequency i) (solution.raw i r)‖) dSum hs ht order).2.2
  have bIdentity := (nonnegative_subinterval_series (budgetDensity f) (budgetDensity_integrable f)
    (budgetDensity_nonnegative f) bSum hs ht order).2.2
  rw [← dIdentity, ← bIdentity] at compared
  exact compared

theorem global_initial_energy_bound {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) :
    ∀ t ∈ Icc a b, ‖solution.trace t‖ ^ 2 + (∫ r in a..t, ∑' i, dissipation solution i r) ≤
      ‖initial‖ ^ 2 + ∫ r in a..t, ∑' i, budgetDensity f i r := by
  intro t ht
  simpa only [solution.initial_eq] using global_energy_bound ordered solution a ⟨le_rfl, ordered.le⟩ t ht ht.1

/-- The full raw form family also has summable integrated squared norm.
This states its exact a.e. energy interface, without a globally bounded coupled form. -/
theorem raw_form_energy_summable {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) :
    Summable (fun i => ∫ r, ‖solution.raw i r‖ ^ 2 ∂timeMeasure a b) := by
  have rawIntegrable (i : Index) := (solution.raw_memL2 i).integrable_norm_pow (by norm_num : 2 ≠ 0)
  have bound (i : Index) : (∫ r, ‖solution.raw i r‖ ^ 2 ∂timeMeasure a b) ≤
      (∫ r, dissipation solution i r ∂timeMeasure a b) +
        (timeMeasure a b).real Set.univ * stateBudget f initial i := by
    have compared := integral_mono_ae (rawIntegrable i)
      ((dissipation_integrable solution i).add (integrable_const (stateBudget f initial i))) ?_
    · simp only [Pi.add_apply] at compared
      simpa only [integral_add (dissipation_integrable solution i) (integrable_const _),
        integral_const, smul_eq_mul] using compared
    · filter_upwards [solution.trace_ae i, ae_restrict_mem measurableSet_Icc] with r hr inside
      have stateBound := uniform_coordinate_bound ordered solution r inside i
      rw [hr] at stateBound
      have stateNorm := FreeSurfaceModeStateSpace.state_norm_sq p (frequency i) (solution.trace r i)
      rw [hr, stateInclusion_velocity, stateInclusion_heightEnergy] at stateNorm
      rw [form_norm_sq]
      change ‖formVelocity p (frequency i) (solution.raw i r)‖ ^ 2 +
        ‖formHeightEnergy p (frequency i) (solution.raw i r)‖ ^ 2 ≤
          dissipation solution i r + stateBudget f initial i
      dsimp only [dissipation]
      linarith [sq_nonneg ‖inclusion p (frequency i) (formVelocity p (frequency i) (solution.raw i r))‖]
  exact Summable.of_nonneg_of_le (fun i => integral_nonneg (fun r => sq_nonneg ‖solution.raw i r‖)) bound
    ((integrated_dissipation_summable ordered solution).add
      ((stateBudget_summable f initial).mul_left ((timeMeasure a b).real Set.univ)))

theorem raw_form_energy_series {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) :
    (∀ᵐ r ∂timeMeasure a b, Summable (fun i => ‖solution.raw i r‖ ^ 2)) ∧
      Integrable (fun r => ∑' i, ‖solution.raw i r‖ ^ 2) (timeMeasure a b) ∧
      (∫ r, ∑' i, ‖solution.raw i r‖ ^ 2 ∂timeMeasure a b) =
        ∑' i, ∫ r, ‖solution.raw i r‖ ^ 2 ∂timeMeasure a b :=
  nonnegative_series (timeMeasure a b) (fun i r => ‖solution.raw i r‖ ^ 2)
    (fun i => (solution.raw_memL2 i).integrable_norm_pow (by norm_num))
    (fun i r => sq_nonneg ‖solution.raw i r‖) (raw_form_energy_summable ordered solution)

theorem raw_form_mem_lp2_ae {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) :
    ∀ᵐ r ∂timeMeasure a b, Memℓp (fun i => solution.raw i r) 2 := by
  filter_upwards [(raw_form_energy_series ordered solution).1] with r hr
  exact memℓp_gen (by simpa using hr)

/-- Differences of actual solutions solve the actual three-channel difference load. -/
def differenceSolution {p : Point} {a b : ℝ} {f g : Input p a b} {initial other : State p}
    (u : Solution f initial) (v : Solution g other) :
    Solution (difference f g) (initial - other) where
  raw := fun i => u.raw i - v.raw i
  trace := u.trace - v.trace
  raw_memL2 := fun i => (u.raw_memL2 i).sub (v.raw_memL2 i)
  equation := fun i => by
    rw [difference_modalLoad]
    exact FreeSurfaceModeWeakUniqueness.different_forcing_difference p (frequency i) a b
      (modalLoad_memL2 f i) (modalLoad_memL2 g i) (u.raw_memL2 i) (v.raw_memL2 i)
      (u.equation i) (v.equation i)
  continuous := u.continuous.sub v.continuous
  trace_ae := fun i => by
    filter_upwards [u.trace_ae i, v.trace_ae i] with r hr hs
    simp only [Pi.sub_apply, lp.coeFn_sub, hr, hs, map_sub]
  initial_eq := by simp only [Pi.sub_apply, u.initial_eq, v.initial_eq]

/-- Initial/load comparison is measured with the actual physical difference channels. -/
theorem global_load_comparison {p : Point} {a b : ℝ} (ordered : a < b)
    {f g : Input p a b} {initial other : State p} (u : Solution f initial) (v : Solution g other) :
    ∀ t ∈ Icc a b, ‖u.trace t - v.trace t‖ ^ 2 +
      (∫ r in a..t, ∑' i, ‖formVelocity p (frequency i) (u.raw i r - v.raw i r)‖ ^ 2) ≤
        ‖initial - other‖ ^ 2 + ∫ r in a..t, ∑' i, budgetDensity (difference f g) i r :=
  global_initial_energy_bound ordered (differenceSolution u v)

end
end Navier.Semantics.FreeSurfaceGlobalEnergy
