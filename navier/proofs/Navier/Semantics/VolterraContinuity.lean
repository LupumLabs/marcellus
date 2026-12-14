import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuity of a causal convolution with an integrable, possibly singular kernel. -/

namespace Navier.Semantics.VolterraComparison

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

theorem causal_integral_continuous {T Q : ℝ} (duration : 0 ≤ T) (cap : 0 ≤ Q)
    {kernel rate : ℝ → ℝ} (integrable : IntervalIntegrable kernel volume 0 T)
    (continuous : Continuous rate) (bounded : ∀ t, |rate t| ≤ Q) :
    ContinuousOn (fun t => ∫ u in 0..t, kernel (t - u) * rate u) (Icc 0 T) := by
  have shifted (t : ℝ) : (∫ u in 0..t, kernel (t - u) * rate u) =
      ∫ u in 0..t, kernel u * rate (t - u) := by
    simpa only [sub_self, sub_zero, sub_sub_cancel] using
      intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
        (f := fun u => kernel u * rate (t - u)) t
  have indicator (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ u in 0..T, (Iic t).indicator (fun u => kernel u * rate (t - u)) u) =
        ∫ u in 0..t, kernel u * rate (t - u) :=
    intervalIntegral.integral_indicator ht
  intro t ht
  rw [continuousWithinAt_congr (fun u hu => (shifted u).trans (indicator u hu).symm)
    ((shifted t).trans (indicator t ht).symm)]
  apply intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun u => |kernel u| * Q)
  · apply Eventually.of_forall
    intro x
    rw [uIoc_of_le duration]
    exact ((integrable.mul_continuousOn
      (continuous.comp (continuous_const.sub continuous_id)).continuousOn).aestronglyMeasurable).indicator
        measurableSet_Iic
  · apply Eventually.of_forall
    intro x
    apply Eventually.of_forall
    intro u _
    by_cases hux : u ≤ x
    · simp only [indicator_of_mem (show u ∈ Iic x from hux), Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (bounded (x - u)) (abs_nonneg _)
    · simp only [indicator_of_notMem (show u ∉ Iic x from hux), norm_zero]
      exact mul_nonneg (abs_nonneg _) cap
  · exact integrable.abs.mul_const Q
  · have apart : ∀ᵐ u : ℝ, u < t ∨ t < u := by
      filter_upwards [show ∀ᵐ u : ℝ, u ≠ t from compl_mem_ae_iff.mpr (measure_singleton t)] with u hu using hu.lt_or_gt
    apply apart.mono
    rintro u (before | after) _
    · have same : (fun x => (Iic x).indicator (fun u => kernel u * rate (x - u)) u) =ᶠ[𝓝[Icc 0 T] t]
          (fun x => kernel u * rate (x - u)) := by
        apply mem_nhdsWithin_of_mem_nhds
        filter_upwards [Ioi_mem_nhds before] with x hx
        exact indicator_of_mem (show u ∈ Iic x from (show u < x from hx).le) _
      exact ((continuous.comp (continuous_id.sub continuous_const)).const_mul (kernel u)).continuousWithinAt
        |>.congr_of_eventuallyEq same (indicator_of_mem (show u ∈ Iic t from before.le) _)
    · have same : (fun x => (Iic x).indicator (fun u => kernel u * rate (x - u)) u) =ᶠ[𝓝[Icc 0 T] t]
          (fun _ => (0 : ℝ)) := by
        apply mem_nhdsWithin_of_mem_nhds
        filter_upwards [Iio_mem_nhds after] with x hx
        exact indicator_of_notMem (show u ∉ Iic x from not_le.mpr (show x < u from hx)) _
      exact continuousWithinAt_const.congr_of_eventuallyEq same (indicator_of_notMem (show u ∉ Iic t from not_le.mpr after) _)

end
end Navier.Semantics.VolterraComparison

/-- info: 'Navier.Semantics.VolterraComparison.causal_integral_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraComparison.causal_integral_continuous
