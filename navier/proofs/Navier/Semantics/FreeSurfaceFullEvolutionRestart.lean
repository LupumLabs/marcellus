import Navier.Semantics.FreeSurfaceFullEvolution
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Restriction of the same absolute-time physical history. No candidate reset,
parameter reselection, pressure endpoint or new forcing is introduced. -/
namespace Navier.Semantics.FreeSurfaceFullEvolutionRestart
open Set Filter MeasureTheory FreeSurfaceFullEvolution
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

private theorem weak_restrict {W X : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (I : W →L[ℝ] X) {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {u : ℝ → W} {g : ℝ → StrongDual ℝ W}
    (weak : FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative I a b u g) :
    FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative I s t u g := by
  intro θ smooth compact support
  have inside : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have supportAB : tsupport θ ⊆ Ioo a b := by
    intro r hr
    exact ⟨lt_of_le_of_lt hs.1 (support hr).1, lt_of_lt_of_le (support hr).2 ht.2⟩
  have identity := weak θ smooth compact supportAB
  have weighted (q : ℝ → ℝ) (supportq : tsupport q ⊆ Ioo s t)
      (v : ℝ → StrongDual ℝ W) :
      (∫ r, q r • v r ∂timeMeasure a b) = (∫ r, q r • v r ∂timeMeasure s t) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc inside
    intro r hr
    have zero : q r = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
      hr.2 ⟨(supportq h).1.le,(supportq h).2.le⟩)
    rw [zero, zero_smul]
  rw [weighted (deriv θ) (tsupport_deriv_subset.trans support), weighted θ support] at identity
  exact identity

def restrictInput {p : FreeSurfaceMeanState.Point} {a b s t : ℝ}
    (f : Input p a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (ordered : s < t) : Input p s t where
  mean := {
    tangential := f.mean.tangential
    normal := f.mean.normal
    tangential_memL2 := f.mean.tangential_memL2.mono_measure
      (Measure.restrict_mono (Icc_subset_Icc hs.1 ht.2) le_rfl)
    normal_memL2 := f.mean.normal_memL2.mono_measure
      (Measure.restrict_mono (Icc_subset_Icc hs.1 ht.2) le_rfl) }
  nonzero := {
    normal := f.nonzero.normal
    longitudinal := f.nonzero.longitudinal
    transverse := f.nonzero.transverse
    normal_memL2 := fun i => (f.nonzero.normal_memL2 i).mono_measure
      (Measure.restrict_mono (Icc_subset_Icc hs.1 ht.2) le_rfl)
    longitudinal_memL2 := fun i => (f.nonzero.longitudinal_memL2 i).mono_measure
      (Measure.restrict_mono (Icc_subset_Icc hs.1 ht.2) le_rfl)
    transverse_memL2 := fun i => (f.nonzero.transverse_memL2 i).mono_measure
      (Measure.restrict_mono (Icc_subset_Icc hs.1 ht.2) le_rfl)
    budget_summable := by
      have bound := FreeSurfaceGlobalTraction.subinterval_budget_summable f.nonzero hs ht ordered.le
      simpa only [FreeSurfaceGlobalTraction.budgetDensity, timeMeasure,
        intervalIntegral.integral_of_le ordered.le, integral_Icc_eq_integral_Ioc] using bound }

/-- The initial value is the actual original trace at s, with every raw trajectory retained. -/
def restrictSolution {p : FreeSurfaceMeanState.Point} {a b s t : ℝ} {f : Input p a b}
    {initial : State p} (solution : Solution f initial)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (ordered : s < t) :
    Solution (restrictInput f hs ht ordered) (trace solution s) where
  mean := {
    raw := solution.mean.raw
    kineticTrace := solution.mean.kineticTrace
    raw_memL2 := solution.mean.raw_memL2.mono_measure
      (Measure.restrict_mono (Icc_subset_Icc hs.1 ht.2) le_rfl)
    equation := weak_restrict (FreeSurfaceMeanState.stateInclusion p) hs ht solution.mean.equation
    continuous := solution.mean.continuous.mono (Icc_subset_Icc hs.1 ht.2)
    trace_ae := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs.1 ht.2) solution.mean.trace_ae
    initial_eq := rfl }
  nonzero := {
    raw := solution.nonzero.raw
    trace := solution.nonzero.trace
    raw_memL2 := fun i => (solution.nonzero.raw_memL2 i).mono_measure
      (Measure.restrict_mono (Icc_subset_Icc hs.1 ht.2) le_rfl)
    equation := fun i => weak_restrict (FreeSurfaceModeStateSpace.stateInclusion p (FreeSurfaceModeIndex.frequency i))
      hs ht (solution.nonzero.equation i)
    continuous := solution.nonzero.continuous.mono (Icc_subset_Icc hs.1 ht.2)
    trace_ae := fun i => ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs.1 ht.2) (solution.nonzero.trace_ae i)
    initial_eq := rfl }

theorem restricted_trace_exact {p : FreeSurfaceMeanState.Point} {a b s t : ℝ} {f : Input p a b}
    {initial : State p} (solution : Solution f initial)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (ordered : s < t) :
    trace (restrictSolution solution hs ht ordered) = trace solution := rfl

/-- Any solution restarted from that trace solves the original history on the subinterval. -/
theorem restart_same_history {p : FreeSurfaceMeanState.Point} {a b s t : ℝ} {f : Input p a b}
    {initial : State p} (solution : Solution f initial)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (ordered : s < t)
    (restart : Solution (restrictInput f hs ht ordered) (trace solution s)) :
    EqOn (trace restart) (trace solution) (Icc s t) :=
  (solution_unique ordered restart (restrictSolution solution hs ht ordered)).1

end
end Navier.Semantics.FreeSurfaceFullEvolutionRestart
