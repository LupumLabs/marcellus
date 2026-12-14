import Navier.SwappedFace.SmoothedFinish
import Navier.SwappedFace.SmoothingProfile

/-! Local layer witnesses for the stationary-face first-label comparisons. -/

open MeasureTheory Set
open scoped ContDiff

namespace Navier.SwappedFace.SmoothedFinish

open SmoothingProfile
open Navier.ZeroNormalFace (mix)

noncomputable section

/-- The cumulative kernel gives a smooth local layer with the same two outer
laws of the one solved field. Its pointwise divergence vanishes by
`localVelocity_divergence`. -/
theorem kernel_local_layer (kernel : Kernel) {thickness : ℝ} (positive : 0 < thickness) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ localVelocity kernel.cumulative thickness q.1 q.2.1 q.2.2) ∧
    (∀ x y z : ℝ, z ≤ -thickness →
      localVelocity kernel.cumulative thickness x y z =
        ((RoutedGlobal.field.axial .a).rate x, (RoutedGlobal.field.lateral .a).rate y,
          RoutedGlobal.field.normalSlope .a * z)) ∧
    (∀ x y z : ℝ, thickness ≤ z →
      localVelocity kernel.cumulative thickness x y z =
        ((RoutedGlobal.field.axial .b).rate x, (RoutedGlobal.field.lateral .b).rate y,
          RoutedGlobal.field.normalSlope .b * z)) := by
  refine ⟨localVelocity_contDiff kernel.cumulative_contDiff thickness, ?_, ?_⟩
  · intro x y z below
    have scaled : z / thickness ≤ -1 := (div_le_iff₀ positive).2 (by simpa using below)
    exact localVelocity_of_zero (kernel.cumulative_eq_zero scaled)
  · intro x y z above
    have scaled : 1 ≤ z / thickness := (le_div_iff₀ positive).2 (by simpa using above)
    exact localVelocity_of_one (kernel.cumulative_eq_one scaled)

/-- For each such layer, its actual centered trajectory clears the core up to
the continued first axial contact, with the uniform forward speed bound. -/
theorem kernel_firstContact (kernel : Kernel) {thickness : ℝ} (_positive : 0 < thickness) :
    let p := kernel.cumulative 0
    (blendedFlow p).FirstContact 0 routedProblem.xf true (finishTime p) ∧
    ∀ t ∈ Icc 0 (finishTime p),
      SolvesAt kernel.cumulative thickness (axial p) (lateral p) (fun _ ↦ 0) t ∧
      axial p t ∈ Icc 0 routedProblem.xf ∧
      lateral p t ∈ Icc 0 routedProblem.gateHi ∧
      routedJets.upperAxial.intercept ≤
        (localVelocity kernel.cumulative thickness (axial p t) (lateral p t) 0).1 := by
  let p := kernel.cumulative 0
  have center := kernel.cumulative_mem_Icc 0
  refine ⟨axial_firstContact center, ?_⟩
  intro t ht
  obtain ⟨xBounds, yBounds⟩ := core_clearance center ht
  refine ⟨solvesAt_center kernel.cumulative thickness t, xBounds, yBounds, ?_⟩
  simpa only [localVelocity, zero_div, p] using rate_lower center xBounds.1

/-- A centered kernel preserves the full-layer tangential integral at each
horizontal location. The reference uses the fixed lower and upper traces. -/
theorem kernel_layer_integral {kernel : Kernel} (moment : kernel.firstMoment = 0)
    {thickness : ℝ} (positive : 0 < thickness) (x y : ℝ) :
    (∫ z in -thickness..thickness,
      ((localVelocity kernel.cumulative thickness x y z).1 -
          mix (step z) (routedJets.upperAxial.rate x) (routedJets.lowerAxial.rate x),
        (localVelocity kernel.cumulative thickness x y z).2.1 -
          mix (step z) (routedJets.lowerAxial.rate y) (routedJets.upperAxial.rate y))) = 0 := by
  calc
    _ = ∫ z in -thickness..thickness, (kernel.cumulative (z / thickness) - step z) •
          ((routedJets.upperAxial.rate x - routedJets.lowerAxial.rate x),
            (routedJets.lowerAxial.rate y - routedJets.upperAxial.rate y)) := by
      apply intervalIntegral.integral_congr
      intro z _
      ext <;> simp only [localVelocity, blendedFlow_rate, mix,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    _ = _ := by
      rw [Kernel.integral_tangential_correction _ positive, moment, mul_zero, neg_zero, zero_smul]

theorem reference_trio :
    referenceLabel (1 / 4) = .low ∧
    referenceLabel (1 / 2) = .hit ∧
    referenceLabel (3 / 4) = .deadline :=
  ⟨referenceLabel_of_lt_half (by norm_num) (by norm_num), referenceLabel_half,
    referenceLabel_of_half_lt (by norm_num) (by norm_num)⟩

/-- Two smooth, centered kernels with the same fixed outer laws produce
different reference labels at every positive thickness. -/
theorem centered_kernel_labels :
    centeredKernel.reflect.firstMoment = 0 ∧ centeredKernel.firstMoment = 0 ∧
    referenceLabel (centeredKernel.reflect.cumulative 0) = .low ∧
    referenceLabel (centeredKernel.cumulative 0) = .deadline := by
  refine ⟨reflectedCenteredKernel_firstMoment, centeredKernel_firstMoment,
    referenceLabel_of_lt_half (centeredKernel.reflect.cumulative_mem_Icc 0) ?_,
    referenceLabel_of_half_lt (centeredKernel.cumulative_mem_Icc 0) ?_⟩
  · rw [reflectedCenteredKernel_cumulative_zero]
    norm_num
  · rw [centeredKernel_cumulative_zero]
    norm_num

/-- The three near-half choices are realized by actual smooth zero-moment
kernels at each small positive thickness. Their continued paths have the
same limit by `nearHalf_axialPath`. -/
theorem nearHalf_centered_kernels {thickness : ℝ} (thin : thickness ∈ Ioo 0 (1 / 12)) :
    ∃ low middle late : Kernel,
      low.firstMoment = 0 ∧ middle.firstMoment = 0 ∧ late.firstMoment = 0 ∧
      low.cumulative 0 = 1 / 2 - thickness ∧ middle.cumulative 0 = 1 / 2 ∧
      late.cumulative 0 = 1 / 2 + thickness ∧
      referenceLabel (low.cumulative 0) = .low ∧ referenceLabel (middle.cumulative 0) = .hit ∧
      referenceLabel (late.cumulative 0) = .deadline := by
  have lower : (1 : ℝ) / 2 - thickness ∈ Icc (5 / 12) (7 / 12) :=
    ⟨by linarith [thin.2], by linarith [thin.1]⟩
  have middle : (1 / 2 : ℝ) ∈ Icc (5 / 12) (7 / 12) := by norm_num
  have upper : (1 : ℝ) / 2 + thickness ∈ Icc (5 / 12) (7 / 12) :=
    ⟨by linarith [thin.1], by linarith [thin.2]⟩
  have lowWeight := centeredKernelForWeight_cumulative_zero _ lower
  have midWeight := centeredKernelForWeight_cumulative_zero _ middle
  have lateWeight := centeredKernelForWeight_cumulative_zero _ upper
  refine ⟨centeredKernelForWeight _ lower, centeredKernelForWeight _ middle,
    centeredKernelForWeight _ upper, centeredKernelForWeight_firstMoment _ lower,
    centeredKernelForWeight_firstMoment _ middle, centeredKernelForWeight_firstMoment _ upper,
    lowWeight, midWeight, lateWeight, ?_⟩
  rw [lowWeight, midWeight, lateWeight]
  exact nearHalf_referenceLabels ⟨thin.1, thin.2.trans (by norm_num)⟩

end
end Navier.SwappedFace.SmoothedFinish
