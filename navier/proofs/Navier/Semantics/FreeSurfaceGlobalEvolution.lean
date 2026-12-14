import Navier.Semantics.FreeSurfaceGlobalTraction
import Navier.Semantics.FreeSurfaceModeTractionContinuousProjection

/-! A countable horizontal Hilbert trajectory constructed from actual modal weak solutions. -/

namespace Navier.Semantics.FreeSurfaceGlobalEvolution

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeIndex FreeSurfaceGlobalStateSpace FreeSurfaceCountableEnergy FreeSurfaceGlobalTraction
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative formPivot)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open FreeSurfaceModeTractionContinuous
open scoped Topology ENNReal BigOperators ContDiff

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- The global state is an actual lp2 value; only its continuity on the declared interval is required.
The raw form coordinates retain their original temporal L2 weak equations. -/
structure Solution {p : Point} {a b : ℝ} (f : Input p a b) (initial : State p) where
  raw : ∀ i : Index, ℝ → W p (frequency i)
  trace : ℝ → State p
  raw_memL2 : ∀ i, MemLp (raw i) 2 (timeMeasure a b)
  equation : ∀ i, HasWeakTimeDerivative p (frequency i) a b (raw i)
    (evolutionRhs p (frequency i) (modalLoad f i) (raw i))
  continuous : ContinuousOn trace (Icc a b)
  trace_ae : ∀ i, (fun r => trace r i) =ᵐ[timeMeasure a b]
    fun r => stateInclusion p (frequency i) (raw i r)
  initial_eq : trace a = initial

def stateBudget {p : Point} {a b : ℝ} (f : Input p a b) (initial : State p) (i : Index) : ℝ :=
  ‖initial i‖ ^ 2 + integratedBudget f i

theorem stateBudget_summable {p : Point} {a b : ℝ} (f : Input p a b) (initial : State p) :
    Summable (stateBudget f initial) := (lp2_summable initial).add (integratedBudget_summable f)

theorem stateBudget_nonnegative {p : Point} {a b : ℝ} (f : Input p a b) (initial : State p) (i : Index) :
    0 ≤ stateBudget f initial i := add_nonneg (sq_nonneg _) (integratedBudget_nonnegative f i)

private theorem modal_uniform_bound {p : Point} {a b : ℝ} (ordered : a < b)
    (f : Input p a b) (i : Index) (initial : X p (frequency i))
    {u : ℝ → W p (frequency i)} (U : ℝ → X p (frequency i))
    (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p (frequency i) a b u (evolutionRhs p (frequency i) (modalLoad f i) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun r => stateInclusion p (frequency i) (u r))
    (atInitial : U a = initial) :
    ∀ r ∈ Icc a b, ‖U r‖ ^ 2 ≤ ‖initial‖ ^ 2 + integratedBudget f i := by
  intro r hr
  have bound := physical_energy_bound p (frequency i) ordered U (f.normal_memL2 i)
    (f.longitudinal_memL2 i) (f.transverse_memL2 i) hu weak continuousU aeU
    a ⟨le_rfl, ordered.le⟩ r hr hr.1
  have dissipation := interval_integral_nonnegative hr.1
    (fun t => sq_nonneg ‖formVelocity p (frequency i) (u t)‖)
  have budget := nonnegative_interval_le (budgetDensity_integrable f i) (budgetDensity_nonnegative f i)
    ⟨le_rfl, ordered.le⟩ hr hr.1
  rw [atInitial] at bound
  change (∫ t in a..r, budgetDensity f i t) ≤ integratedBudget f i at budget
  change ‖U r‖ ^ 2 + _ ≤ ‖initial‖ ^ 2 + (∫ t in a..r, budgetDensity f i t) at bound
  linarith

/-- No supplied modal trajectories, finite support or extra initial regularity are premises. -/
theorem solution_exists (p : Point) (a b : ℝ) (ordered : a < b)
    (f : Input p a b) (initial : State p) :
    ∃ solution : Solution f initial, ∀ r, r ∉ Icc a b → solution.trace r = 0 := by
  classical
  have each (i : Index) : ∃ (u : ℝ → W p (frequency i)) (U : ℝ → X p (frequency i)),
      MemLp u 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p (frequency i) a b u (evolutionRhs p (frequency i) (modalLoad f i) u) ∧
      ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun r => stateInclusion p (frequency i) (u r)) ∧ U a = initial i :=
    FreeSurfaceModeWeakSolution.weak_solution_exists p (frequency i) a b ordered
      (modalLoad f i) (modalLoad_memL2 f i) (initial i)
  choose raw modes rawL2 weak modesContinuous modesAE modesInitial using each
  have bounded (i : Index) : ∀ r ∈ Icc a b, ‖modes i r‖ ^ 2 ≤ stateBudget f initial i :=
    modal_uniform_bound ordered f i (initial i) (modes i) (rawL2 i) (weak i)
      (modesContinuous i) (modesAE i) (modesInitial i)
  let trace : ℝ → State p := fun r => if hr : r ∈ Icc a b then
    ofFamily (fun i => modes i r) (Summable.of_nonneg_of_le (fun i => sq_nonneg _)
      (fun i => bounded i r hr) (stateBudget_summable f initial)) else 0
  have coordinateTrace (i : Index) (r : ℝ) (hr : r ∈ Icc a b) : trace r i = modes i r := by
    simp only [trace, dif_pos hr, ofFamily_apply]
  have continuousTrace : ContinuousOn trace (Icc a b) := by
    apply continuousOn_of_squared_bound (Icc a b) trace (stateBudget_summable f initial)
      (fun r hr i => by rw [coordinateTrace i r hr]; exact bounded i r hr)
    intro i
    apply (modesContinuous i).congr
    intro r hr
    exact coordinateTrace i r hr
  have traceAE (i : Index) : (fun r => trace r i) =ᵐ[timeMeasure a b]
      fun r => stateInclusion p (frequency i) (raw i r) := by
    filter_upwards [modesAE i, ae_restrict_mem measurableSet_Icc] with r hr inside
    exact (coordinateTrace i r inside).trans hr
  have atInitial : trace a = initial := by
    apply lp.ext
    funext i
    exact (coordinateTrace i a ⟨le_rfl, ordered.le⟩).trans (modesInitial i)
  refine ⟨⟨raw, trace, rawL2, weak, continuousTrace, traceAE, atInitial⟩, ?_⟩
  intro r outside
  simp only [trace, dif_neg outside]

theorem coordinate_continuous {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (i : Index) : ContinuousOn (fun r => solution.trace r i) (Icc a b) :=
  (coordinate p i).continuous.comp_continuousOn solution.continuous

theorem simultaneous_trace_ae {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) :
    ∀ᵐ r ∂timeMeasure a b, ∀ i, solution.trace r i = stateInclusion p (frequency i) (solution.raw i r) :=
  eventually_countable_forall.mpr solution.trace_ae

theorem modal_energy_bound {p : Point} {a b : ℝ} (ordered : a < b) {f : Input p a b}
    {initial : State p} (solution : Solution f initial) (i : Index) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖solution.trace t i‖ ^ 2 + (∫ r in s..t, ‖formVelocity p (frequency i) (solution.raw i r)‖ ^ 2) ≤
        ‖solution.trace s i‖ ^ 2 + ∫ r in s..t, budgetDensity f i r :=
  physical_energy_bound p (frequency i) ordered (fun r => solution.trace r i)
    (f.normal_memL2 i) (f.longitudinal_memL2 i) (f.transverse_memL2 i)
    (solution.raw_memL2 i) (solution.equation i) (coordinate_continuous solution i) (solution.trace_ae i)

theorem uniform_coordinate_bound {p : Point} {a b : ℝ} (ordered : a < b) {f : Input p a b}
    {initial : State p} (solution : Solution f initial) :
    ∀ r ∈ Icc a b, ∀ i, ‖solution.trace r i‖ ^ 2 ≤ stateBudget f initial i := by
  intro r hr i
  exact modal_uniform_bound ordered f i (initial i) (fun t => solution.trace t i)
    (solution.raw_memL2 i) (solution.equation i) (coordinate_continuous solution i)
    (solution.trace_ae i) (congrArg (fun x : State p => x i) solution.initial_eq) r hr

theorem uniform_squared_tail {p : Point} {a b : ℝ} (ordered : a < b) {f : Input p a b}
    {initial : State p} (solution : Solution f initial) (s : Finset Index) :
    ∀ r ∈ Icc a b, ‖solution.trace r - truncate s (solution.trace r)‖ ^ 2 ≤
      (∑' i, stateBudget f initial i) - ∑ i ∈ s, stateBudget f initial i := by
  intro r hr
  exact norm_tail_sq_le (solution.trace r) s (stateBudget_summable f initial)
    (uniform_coordinate_bound ordered solution r hr)

theorem uniform_truncation_convergence {p : Point} {a b : ℝ} (ordered : a < b) {f : Input p a b}
    {initial : State p} (solution : Solution f initial) :
    TendstoUniformlyOn (fun s r => truncate s (solution.trace r)) solution.trace atTop (Icc a b) :=
  uniform_truncation (Icc a b) solution.trace (stateBudget_summable f initial)
    (uniform_coordinate_bound ordered solution)

theorem solution_unique {p : Point} {a b : ℝ} (ordered : a < b) {f : Input p a b}
    {initial : State p} (u v : Solution f initial) :
    EqOn u.trace v.trace (Icc a b) ∧ (∀ i, u.raw i =ᵐ[timeMeasure a b] v.raw i) := by
  have each (i : Index) := FreeSurfaceModeWeakUniqueness.same_initial_unique p (frequency i) ordered
    (fun r => u.trace r i) (fun r => v.trace r i) (modalLoad_memL2 f i)
    (u.raw_memL2 i) (v.raw_memL2 i) (u.equation i) (v.equation i)
    (coordinate_continuous u i) (coordinate_continuous v i) (u.trace_ae i) (v.trace_ae i)
    (congrArg (fun x : State p => x i) (u.initial_eq.trans v.initial_eq.symm))
  refine ⟨fun r hr => lp.ext (funext (fun i => each i hr)), ?_⟩
  intro i
  exact FreeSurfaceModeWeakUniqueness.same_initial_raw_ae p (frequency i) ordered
    (fun r => u.trace r i) (fun r => v.trace r i) (modalLoad_memL2 f i)
    (u.raw_memL2 i) (v.raw_memL2 i) (u.equation i) (v.equation i)
    (coordinate_continuous u i) (coordinate_continuous v i) (u.trace_ae i) (v.trace_ae i)
    (congrArg (fun x : State p => x i) (u.initial_eq.trans v.initial_eq.symm))

/-- Finite horizontal tests retain the actual dual weak identity; no unbounded global form is asserted. -/
theorem finite_weak_tests {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (s : Finset Index)
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ ∞ θ) (compact : HasCompactSupport θ)
    (support : tsupport θ ⊆ Ioo a b) (test : ∀ i : Index, W p (frequency i)) :
    (∑ i ∈ s, (∫ r, deriv θ r • formPivot p (frequency i) (solution.raw i r) ∂timeMeasure a b) (test i)) =
      -(∑ i ∈ s, (∫ r, θ r • evolutionRhs p (frequency i) (modalLoad f i) (solution.raw i) r
        ∂timeMeasure a b) (test i)) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have weak := (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p (frequency i) a b _ _).mp
    (solution.equation i) θ smooth compact support
  exact congrArg (fun ell : StrongDual ℝ (W p (frequency i)) => ell (test i)) weak

end
end Navier.Semantics.FreeSurfaceGlobalEvolution
