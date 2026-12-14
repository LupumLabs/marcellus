import Navier.Semantics.FreeSurfaceWeightedPointSlope
import Navier.Semantics.FreeSurfaceWeightedEnergy

/-! Uniform-norm point-slope traces of the actual weighted physical evolution. -/

namespace Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceModeIndex FreeSurfaceWeightedStateSpace FreeSurfaceWeightedEvolution FreeSurfaceWeightedEnergy
open FreeSurfaceWeightedSquareBand FreeSurfaceWeightedPointSlope FreeSurfacePhysicalFourier
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped Topology ENNReal BigOperators RealInnerProductSpace BoundedContinuousFunction

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def slopeTrace {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (t : ℝ) : SlopeField := pointSlope p (trace solution t)

theorem continuous_slopeTrace {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) : ContinuousOn (slopeTrace solution) (Icc a b) :=
  (pointSlope p).continuous.comp_continuousOn
    ((scaling p).symm.continuous.comp_continuousOn solution.scaled.continuous)

theorem initial_slopeTrace {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) : slopeTrace solution a = pointSlope p initial := by
  change pointSlope p (State.mk (solution.scaled.trace a)) = _
  rw [solution.scaled.initial_eq]

theorem continuous_pointTrace {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (x : FreeSurfaceHorizontalRealization.Horizontal) :
    ContinuousOn (fun t => slopeTrace solution t x) (Icc a b) :=
  (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp_continuousOn (continuous_slopeTrace solution)

def energyBudget {p : Point} {a b : ℝ} (f : Input p a b) (initial : State p) : ℝ :=
  ‖initial‖ ^ 2 + ∑' i, ∫ t, budgetDensity f i t ∂timeMeasure a b

theorem energyBudget_eq_stateBudget {p : Point} {a b : ℝ} (f : Input p a b) (initial : State p) :
    energyBudget f initial = ∑' i, stateBudget f initial i := by
  have integrals : Summable (fun i => ∫ t, budgetDensity f i t ∂timeMeasure a b) := f.budget_summable
  unfold energyBudget stateBudget
  rw [Summable.tsum_add (weighted_energy_summable p initial) integrals, ← norm_sq]

theorem uniform_state_bound {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) :
    ∀ t ∈ Icc a b, ‖trace solution t‖ ^ 2 ≤ energyBudget f initial := by
  intro t inside
  have bound := uniform_weighted_squared_tail ordered solution ∅ t inside
  rw [← energyBudget_eq_stateBudget] at bound
  have empty : truncate (∅ : Finset Index) (trace solution t) = 0 := by rfl
  simpa only [empty, Finset.sum_empty, sub_zero] using bound

theorem uniform_slope_tail_sq {p : Point} {a b : ℝ} (ordered : a < b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial) (R : ℕ) :
    ∀ t ∈ Icc a b,
      ‖slopeTrace solution t - pointSlope p (truncate (squareBand R) (trace solution t))‖ ^ 2 ≤
        tailFactor p R * energyBudget f initial := by
  intro t inside
  exact (uniform_tail_sq_total p (trace solution t) R).trans
    (mul_le_mul_of_nonneg_left (uniform_state_bound ordered solution t inside) (tailFactor_nonnegative p R))

theorem physical_weak_gradient {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (t : ℝ) :
    IsPeriodicWeakGradient (heightL2 p (erase p (trace solution t))) (slopeToL2 (slopeTrace solution t)) :=
  pointSlope_is_weakGradient p (trace solution t)

theorem physical_slope_class {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (t : ℝ) :
    slopeToL2 (slopeTrace solution t) = slopeL2 p ((erasedSolution solution).trace t) :=
  pointSlope_toL2 p (trace solution t)

end
end Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution
