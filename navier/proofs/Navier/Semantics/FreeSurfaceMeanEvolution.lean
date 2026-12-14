import Navier.Semantics.FreeSurfaceMeanWeakUniqueness

/-! Fixed-volume mean evolution under actual L² Cartesian tractions.
The model has zero body force, zero mean kinematic input and zero normal
velocity. Mean normal traction is retained for a.e. pressure recovery. -/
namespace Navier.Semantics.FreeSurfaceMeanEvolution

open Set Filter MeasureTheory FreeSurfaceMeanState
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceMeanWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceMeanWeakSolution (evolutionRhs)
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def load {p : Point} {a b : ℝ} (f : Input p a b) : ℝ → StrongDual ℝ (V p) :=
  fun t => tractionLoad p (f.tangential t)

theorem load_memL2 {p : Point} {a b : ℝ} (f : Input p a b) :
    MemLp (load f) 2 (timeMeasure a b) := (tractionLoad p).comp_memLp' f.tangential_memL2

/-- A genuine heat-form history and its continuous kinetic representative.
Constant height is assembled from the actual initial state, never reselected. -/
structure Solution {p : Point} {a b : ℝ} (f : Input p a b) (initial : State p) where
  raw : ℝ → W p
  kineticTrace : ℝ → H p
  raw_memL2 : MemLp raw 2 (timeMeasure a b)
  equation : HasWeakTimeDerivative p a b raw (evolutionRhs p (load f) raw)
  continuous : ContinuousOn kineticTrace (Icc a b)
  trace_ae : kineticTrace =ᵐ[timeMeasure a b] fun t => stateInclusion p (raw t)
  initial_eq : kineticTrace a = velocity p initial

def trace {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (t : ℝ) : State p :=
  state p (solution.kineticTrace t) (heightEnergy p initial)

theorem trace_continuous {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) : ContinuousOn (trace solution) (Icc a b) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (StateComponent p)).symm.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro c
  cases c
  · exact solution.continuous
  · exact continuousOn_const

theorem trace_initial {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) : trace solution a = initial := by
  apply PiLp.ext
  intro c
  cases c
  · exact solution.initial_eq
  · rfl

theorem height_constant {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (t : ℝ) :
    physicalHeight p (trace solution t) = physicalHeight p initial := rfl

theorem height_kinematic_equation {p : Point} {a b : ℝ} {f : Input p a b}
    {initial : State p} (solution : Solution f initial) (t : ℝ) :
    HasDerivAt (fun r => physicalHeight p (trace solution r))
      (normalVelocity p t + kinematicRate p a b t) t := by
  simpa only [height_constant, normalVelocity, kinematicRate, add_zero] using
    (hasDerivAt_const t (physicalHeight p initial))

/-- Arbitrary kinetic L² entry; no supplied trajectory or initial stress compatibility. -/
theorem solution_exists (p : Point) (a b : ℝ) (ordered : a < b)
    (f : Input p a b) (initial : State p) : Nonempty (Solution f initial) := by
  obtain ⟨u,U,hu,weak,continuousU,aeU,atInitial⟩ :=
    FreeSurfaceMeanWeakSolution.weak_solution_exists p a b ordered (load f) (load_memL2 f)
      (velocity p initial)
  exact ⟨⟨u,U,hu,weak,continuousU,aeU,atInitial⟩⟩

theorem solution_unique {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (u v : Solution f initial) :
    EqOn (trace u) (trace v) (Icc a b) ∧ (u.raw =ᵐ[timeMeasure a b] v.raw) := by
  have same := FreeSurfaceMeanWeakUniqueness.same_initial_unique p ordered
    u.kineticTrace v.kineticTrace (load_memL2 f) u.raw_memL2 v.raw_memL2
    u.equation v.equation u.continuous v.continuous u.trace_ae v.trace_ae
    (u.initial_eq.trans v.initial_eq.symm)
  refine ⟨?_, FreeSurfaceMeanWeakUniqueness.same_initial_raw_ae p ordered
    u.kineticTrace v.kineticTrace (load_memL2 f) u.raw_memL2 v.raw_memL2
    u.equation v.equation u.continuous v.continuous u.trace_ae v.trace_ae
    (u.initial_eq.trans v.initial_eq.symm)⟩
  intro t ht
  exact congrArg (fun x : H p => state p x (heightEnergy p initial)) (same ht)

def budgetDensity {p : Point} {a b : ℝ} (f : Input p a b) (t : ℝ) : ℝ :=
  (p.1.depth / p.1.viscosity) * ‖f.tangential t‖ ^ 2

theorem budgetDensity_integrable {p : Point} {a b : ℝ} (f : Input p a b) :
    Integrable (budgetDensity f) (timeMeasure a b) :=
  (f.tangential_memL2.integrable_norm_pow (by norm_num : 2 ≠ 0)).const_mul _

/-- Constant height contributes its physical energy, but no velocity work. -/
theorem energy_identity {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖trace solution t‖ ^ 2 - ‖trace solution s‖ ^ 2 +
        2 * (∫ r in s..t, ‖solution.raw r‖ ^ 2) =
      2 * ∫ r in s..t, inner ℝ (f.tangential r) (top p (solution.raw r)) := by
  intro s hs t ht
  have identity := FreeSurfaceMeanWeakUniqueness.solution_energy_identity p ordered
    solution.kineticTrace (load_memL2 f) solution.raw_memL2 solution.equation
    solution.continuous solution.trace_ae s hs t ht
  change ‖solution.kineticTrace t‖ ^ 2 - ‖solution.kineticTrace s‖ ^ 2 +
      2 * (∫ r in s..t, ‖solution.raw r‖ ^ 2) =
      2 * ∫ r in s..t, inner ℝ (f.tangential r) (top p (solution.raw r)) at identity
  rw [state_norm_sq, state_norm_sq]
  change (‖solution.kineticTrace t‖ ^ 2 + |heightEnergy p initial| ^ 2) -
      (‖solution.kineticTrace s‖ ^ 2 + |heightEnergy p initial| ^ 2) + _ = _
  linarith

theorem energy_bound {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖trace solution t‖ ^ 2 + (∫ r in s..t, ‖solution.raw r‖ ^ 2) ≤
        ‖trace solution s‖ ^ 2 + ∫ r in s..t, budgetDensity f r := by
  intro s hs t ht order
  have bound := FreeSurfaceMeanWeakUniqueness.energy_dissipation_bound p ordered
    solution.kineticTrace (load_memL2 f) solution.raw_memL2 solution.equation
    solution.continuous solution.trace_ae s hs t ht order
  have force : IntervalIntegrable (fun r => ‖load f r‖ ^ 2) volume s t := by
    rw [intervalIntegrable_iff]
    have all : IntegrableOn (fun r => ‖load f r‖ ^ 2) (Icc a b) :=
      (load_memL2 f).integrable_norm_pow (by norm_num : 2 ≠ 0)
    exact all.mono_set
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht))
  have density : IntervalIntegrable (budgetDensity f) volume s t := by
    rw [intervalIntegrable_iff]
    have all : IntegrableOn (budgetDensity f) (Icc a b) := budgetDensity_integrable f
    exact all.mono_set
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht))
  have compared := intervalIntegral.integral_mono_on order force density
    (fun r _ => tractionLoad_norm_sq p (f.tangential r))
  change ‖solution.kineticTrace t‖ ^ 2 + (∫ r in s..t, ‖solution.raw r‖ ^ 2) ≤
    ‖solution.kineticTrace s‖ ^ 2 + ∫ r in s..t, ‖load f r‖ ^ 2 at bound
  rw [state_norm_sq, state_norm_sq]
  change (‖solution.kineticTrace t‖ ^ 2 + |heightEnergy p initial| ^ 2) + _ ≤
    (‖solution.kineticTrace s‖ ^ 2 + |heightEnergy p initial| ^ 2) + _
  linarith

/-- Only an almost-everywhere pressure realization is exported. -/
def pressureL2 {p : Point} {a b : ℝ} (f : Input p a b) (initial : State p) :
    Lp ℝ 2 (timeMeasure a b) :=
  (pressure_memL2 f (physicalHeight p initial)).toLp (pressure f (physicalHeight p initial))

theorem pressureL2_normal_stress {p : Point} {a b : ℝ} (f : Input p a b) (initial : State p) :
    (fun t => -(pressureL2 f initial t) + p.1.density * p.1.gravity * physicalHeight p initial)
      =ᵐ[timeMeasure a b] f.normal := by
  filter_upwards [(pressure_memL2 f (physicalHeight p initial)).coeFn_toLp] with t ht
  rw [show pressureL2 f initial t = pressure f (physicalHeight p initial) t from ht]
  dsimp [pressure]
  ring

end
end Navier.Semantics.FreeSurfaceMeanEvolution
