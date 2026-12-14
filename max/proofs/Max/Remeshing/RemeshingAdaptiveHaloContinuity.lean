import Max.Remeshing.RemeshingAdaptiveHaloObservations
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Continuity of the adaptive observation selector

The rational scaling formula is continuous across affordability thresholds.
At a vanishing increment its selected norm is bounded by the increment norm,
even when the budget vanishes at the same input.
-/

namespace Max.RemeshingAdaptiveHalo

open LinearMap (BilinForm)
open PassiveFeedback (IsMetric)
open Filter
open scoped Topology

set_option autoImplicit false

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M : BilinForm ℝ V}

private theorem clip_eq_min (hM : IsMetric M) (b : ℝ) (w : V) :
    clip M b w = min 1 (b / M w w) • w := by
  by_cases zero : w = 0
  · simp [zero, clip]
  have positive := hM.pos w zero
  by_cases fits : M w w ≤ b
  · rw [clip_of_fits M fits, min_eq_left ((one_le_div positive).2 fits), one_smul]
  · rw [clip, if_neg fits, min_eq_right ((div_le_one positive).2 (le_of_not_ge fits))]

private theorem norm_clip_le (M : BilinForm ℝ V) {b : ℝ} (hb : 0 ≤ b) (w : V) :
    ‖clip M b w‖ ≤ ‖w‖ := by
  by_cases fits : M w w ≤ b
  · rw [clip_of_fits M fits]
  have positive : 0 < M w w := hb.trans_lt (lt_of_not_ge fits)
  rw [clip, if_neg fits, norm_smul, Real.norm_of_nonneg (div_nonneg hb positive.le)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one positive).2 (le_of_not_ge fits))

variable [FiniteDimensional ℝ V]

private theorem continuous_energy (M : BilinForm ℝ V) : Continuous fun w => M w w :=
  M.toContinuousBilinearMap.isBoundedBilinearMap.continuous.comp
    (continuous_id.prodMk continuous_id)

/-- Clipping depends continuously on a varying vector and nonnegative budget. -/
theorem continuous_clip (hM : IsMetric M) {b : X → ℝ} {w : X → V}
    (budget : Continuous b) (nonnegative : ∀ x, 0 ≤ b x) (field : Continuous w) :
    Continuous fun x => clip M (b x) (w x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases zero : w x = 0
  · have bound : Tendsto (fun t => ‖w t‖) (𝓝 x) (𝓝 0) := by
      have atInput : ContinuousAt w x := field.continuousAt
      simpa only [zero, norm_zero] using atInput.norm.tendsto
    have small := squeeze_zero_norm (fun t => norm_clip_le M (nonnegative t) (w t)) bound
    simpa only [ContinuousAt, zero, clip, BilinForm.zero_left, if_pos (nonnegative x)] using small
  · simp_rw [clip_eq_min hM]
    have cost := (continuous_energy M).comp field
    exact (continuousAt_const.inf (budget.continuousAt.div cost.continuousAt
      (hM.pos (w x) zero).ne')).smul field.continuousAt

/-- Every stage sees a continuous remaining budget, including after partial clipping. -/
private theorem continuous_directions_allocation (hM : IsMetric M) (U : Submodule ℝ V)
    (groups : List (Submodule ℝ V)) {v preferred : X → V}
    (target : Continuous v) (preference : Continuous preferred) {b : X → ℝ}
    (budget : Continuous b) (nonnegative : ∀ x, 0 ≤ b x) :
    Continuous fun x => allocate M (b x) (directions hM U groups (v x) (preferred x)) := by
  induction groups generalizing U b with
  | nil =>
    have residual := preference.sub ((representative hM U).continuous_of_finiteDimensional.comp preference)
    simpa only [directions, increments, remainingKernel, List.foldl_nil, List.nil_append, allocate,
      add_zero, Function.comp_apply] using continuous_clip hM budget nonnegative residual
  | cons W groups ih =>
    let T := U ⊓ W
    let w := fun x => representative hM T (v x) - representative hM U (v x)
    have field : Continuous w := ((representative hM T).continuous_of_finiteDimensional.comp target).sub
      ((representative hM U).continuous_of_finiteDimensional.comp target)
    let u := fun x => clip M (b x) (w x)
    have selected : Continuous u := continuous_clip hM budget nonnegative field
    let left := fun x => b x - M (u x) (u x)
    have remaining : Continuous left := budget.sub ((continuous_energy M).comp selected)
    have fits (x : X) : 0 ≤ left x := sub_nonneg.mpr (clip_energy_le M (nonnegative x) (w x))
    exact selected.add (ih T remaining fits)

/-- The single selector for all feasible prefixes varies continuously with the
target, the free preference and the available energy on a fixed observation list. -/
theorem continuous_selectKernels (hM : IsMetric M) (groups : List (Submodule ℝ V))
    {v preferred : X → V} {b : X → ℝ} (target : Continuous v) (preference : Continuous preferred)
    (budget : Continuous b) (nonnegative : ∀ x, 0 ≤ b x) :
    Continuous fun x => selectKernels hM (b x) groups (v x) (preferred x) :=
  continuous_directions_allocation hM ⊤ groups target preference budget nonnegative

end Max.RemeshingAdaptiveHalo

/-- info: 'Max.RemeshingAdaptiveHalo.continuous_selectKernels' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAdaptiveHalo.continuous_selectKernels
