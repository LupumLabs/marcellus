import Navier.Semantics.DriftNearUniformMeasurableRamp
import Navier.Semantics.DriftNearUniformNativeSpeed

/-! The original cumulative ramp barrier bounds the anchored native surface speed. -/

namespace Navier.Semantics.DriftNearUniformSurface

open Filter Set MeasureTheory
open DriftNearUniformEnergy (prefixMeasure)
open DriftNearUniformLimit (depthMeasure)
open DriftNearUniformMeasurableRamp (exists_ramp_solution_with_cumulative_barrier)
open DriftNearUniformNativeSpeed (anchoredSpeed anchoredSpeed_eq_traceAt)
open DriftNearUniformSlab (SlabL2 inclusion inclusion_coe traceAt traceAt_eq_integral)
open DriftNearUniformStepComparison (barrier cumulative)
open DriftNearUniformWeakEnergy (WeakSlabSolution)
open DriftShearBound (profileMoment)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped Topology ENNReal

set_option autoImplicit false

noncomputable section

/-- At the surface, the right derivative of the anchored cumulative
velocity is bounded by the linear coefficient of the cumulative barrier. -/
theorem anchored_surface_le_of_cumulative_barrier {h κ q : ℝ}
    (depth : 0 < h) (positive : 0 < κ) (source : 0 ≤ q) (z : SlabL2 h)
    (monotone : MonotoneOn (cumulative (inclusion h depth.le z)) (Icc 0 h))
    (upper : ∀ y ∈ Icc 0 h, cumulative (inclusion h depth.le z) y ≤ barrier h κ q y) :
    0 ≤ anchoredSpeed h z 1 ∧ anchoredSpeed h z 1 ≤ (q / κ) * h := by
  let W (y : ℝ) := cumulative (inclusion h depth.le z) y
  let extended := (Icc (0 : ℝ) h).indicator z
  let velocity (y : ℝ) := ∫ r in h..y, extended r
  have surfacePoint : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, depth.le⟩
  have zero : W 0 = 0 := intervalIntegral.integral_same
  have integrable : Integrable extended volume := by
    change Integrable ((Icc (0 : ℝ) h).indicator (⇑z)) volume
    rw [integrable_indicator_iff measurableSet_Icc]
    exact (Lp.memLp z).integrable (by norm_num)
  have continuous : Continuous velocity := integrable.continuous_primitive h
  have traceContact (y : ℝ) (hy : y ∈ Icc 0 h) : velocity y = traceAt h y z := by
    change (∫ r in h..y, extended r) = _
    rw [traceAt_eq_integral hy z]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_ge hy.2] at hr
    exact indicator_of_mem (show r ∈ Icc 0 h from ⟨hy.1.trans hr.1, hr.2⟩) _
  have cumulativeContact (y : ℝ) (hy : y ∈ Icc 0 h) :
      W y = ∫ r in (0 : ℝ)..y, velocity r := by
    unfold W cumulative
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hy.1]
    have anchored := ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_right hy.2))) (inclusion_coe depth.le z)
    filter_upwards [anchored, ae_restrict_mem measurableSet_Ioc] with r same hr
    rw [same, traceContact r ⟨hr.1.le, hr.2.trans hy.2⟩]
  have derivative : HasDerivAt (fun y => ∫ r in (0 : ℝ)..y, velocity r) (velocity 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (by simp)
      continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt
  have right : HasDerivWithinAt W (velocity 0) (Ioc 0 h) 0 :=
    derivative.hasDerivWithinAt.congr (fun y hy => cumulativeContact y (Ioc_subset_Icc_self hy))
      (cumulativeContact 0 surfacePoint)
  have converges := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioc 0 h)).mp right
  haveI : (𝓝[Ioc 0 h] (0 : ℝ)).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT depth]
    infer_instance
  have divided : ∀ᶠ y in 𝓝[Ioc 0 h] (0 : ℝ),
      0 ≤ slope W 0 y ∧ slope W 0 y ≤ (q / κ) * h := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have admitted := Ioc_subset_Icc_self hy
    have nonnegative : 0 ≤ W y := by
      have lower : W 0 ≤ W y := monotone surfacePoint admitted hy.1.le
      simpa only [zero] using lower
    have linear : W y ≤ (q / κ * h) * y := calc
      _ ≤ barrier h κ q y := upper y admitted
      _ ≤ (q / κ) * (h * y) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg (sq_nonneg y) (by norm_num)))
          (div_nonneg source positive.le)
      _ = _ := by ring
    have slopeValue : slope W 0 y = W y / y := by
      simp only [slope, vsub_eq_sub, zero, sub_zero, smul_eq_mul, inv_mul_eq_div]
    rw [slopeValue]
    exact ⟨div_nonneg nonnegative hy.1.le, (div_le_iff₀ hy.1).mpr linear⟩
  have surface : anchoredSpeed h z 1 = velocity 0 := by
    rw [anchoredSpeed_eq_traceAt depth z (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩),
      sub_self, mul_zero, traceContact 0 surfacePoint]
  rw [surface]
  exact ⟨ge_of_tendsto converges (divided.mono fun _ hb => hb.1),
    le_of_tendsto converges (divided.mono fun _ hb => hb.2)⟩

/-- The same weak ramp gives the anchored surface bound at almost every
original time when its state is attached to the actual slope. -/
theorem anchored_surface_ramp_bound {h T κ qEnd : ℝ} {U Uy K : ℝ → ℝ → ℝ}
    (depth : 0 < h) (horizon : 0 < T) (positive : 0 < κ) (terminalNonnegative : 0 ≤ qEnd)
    (solution : WeakSlabSolution h T depth.le U Uy K (fun t => qEnd * t / T))
    (shape : ∀ t ∈ Icc 0 T, MonotoneOn (cumulative (solution.stateTrace t)) (Icc 0 h))
    (upper : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 h,
      cumulative (solution.stateTrace t) y ≤ barrier h κ (qEnd * t / T) y) :
    ∀ᵐ t ∂timeMeasure 0 T, 0 ≤ anchoredSpeed h (solution.slope t) 1 ∧
      anchoredSpeed h (solution.slope t) 1 ≤ qEnd * t * h / (κ * T) := by
  have inside : ∀ᵐ t ∂timeMeasure 0 T, t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  filter_upwards [inside, solution.stateFromSlope] with t ht anchor
  have monotone := shape t ht
  have cumulativeUpper := upper t ht
  rw [anchor] at monotone cumulativeUpper
  have source : 0 ≤ qEnd * t / T := div_nonneg (mul_nonneg terminalNonnegative ht.1) horizon.le
  obtain ⟨lower, surface⟩ := anchored_surface_le_of_cumulative_barrier depth positive source
    (solution.slope t) monotone cumulativeUpper
  exact ⟨lower, surface.trans_eq (by field_simp [horizon.ne', positive.ne'])⟩

/-- The original measurable one-percent ramp supplies both the moment and
the occupied-cell anchored surface word on one from-rest weak solution. -/
theorem exists_one_percent_surface_and_moment {K : ℝ → ℝ → ℝ}
    (measurable : AEMeasurable (Function.uncurry K) (prefixMeasure 1 (71 / 32)))
    (band : ∀ᵐ p ∂prefixMeasure 1 (71 / 32), K p.1 p.2 ∈ Icc (99 / 100) (101 / 100)) :
    ∃ (U Uy : ℝ → ℝ → ℝ)
      (solution : WeakSlabSolution 1 (71 / 32) (by norm_num) U Uy K (fun t => t / (71 / 32))),
      solution.stateTrace 0 = 0 ∧
      (∀ t ∈ Icc 0 (71 / 32), (∫ y in (0 : ℝ)..1, U t y) ≤ 50 / 99 ∧
        profileMoment 1 (U t) ≤ 1250 / 9801 ∧ profileMoment 1 (U t) < 23 / 64) ∧
      ∀ᵐ t ∂timeMeasure 0 (1 / 256), |anchoredSpeed 1 (solution.slope t) 1| ≤ 25 / 14058 ∧
        |anchoredSpeed 1 (solution.slope t) 1| ≤ 1 / 64 := by
  have unitRamp : (fun t : ℝ => 1 * t / (71 / 32)) = (fun t => t / (71 / 32)) := by
    funext t
    rw [one_mul]
  rw [← unitRamp]
  obtain ⟨U, Uy, solution, rest, bounds, _⟩ := exists_ramp_solution_with_cumulative_barrier
    (qEnd := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one measurable band
  refine ⟨U, Uy, solution, rest, ?_, ?_⟩
  · intro t ht
    let cap := 1 * t * 1 ^ 2 / (2 * (99 / 100 : ℝ) * (71 / 32))
    have timeNonnegative : 0 ≤ t := ht.1
    have nonnegative : 0 ≤ cap := by unfold cap; positivity
    have upper : cap ≤ 50 / 99 := by
      apply (div_le_iff₀ (by norm_num)).mpr
      norm_num
      exact ht.2
    have physical := bounds t ht
    have mass : (∫ y in (0 : ℝ)..1, U t y) ≤ cap := physical.2.2.2.1
    have localMoment : profileMoment 1 (U t) ≤ cap ^ 2 / 2 := physical.2.2.2.2.1
    have moment : profileMoment 1 (U t) ≤ 1250 / 9801 := calc
      _ ≤ cap ^ 2 / 2 := localMoment
      _ ≤ (50 / 99 : ℝ) ^ 2 / 2 := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ nonnegative upper 2) (by norm_num)
      _ = _ := by norm_num
    exact ⟨mass.trans upper, moment, moment.trans_lt (by norm_num)⟩
  · have whole := anchored_surface_ramp_bound (κ := 99 / 100) (qEnd := 1)
      (by norm_num) (by norm_num) (by norm_num) zero_le_one solution
      (fun t ht => (bounds t ht).1) (fun t ht => (bounds t ht).2.2.2.2.2)
    have fits : Icc (0 : ℝ) (1 / 256) ⊆ Icc 0 (71 / 32) :=
      Icc_subset_Icc_right (by norm_num)
    have cell := ae_restrict_of_ae_restrict_of_subset fits whole
    have inside : ∀ᵐ t ∂timeMeasure 0 (1 / 256), t ∈ Icc 0 (1 / 256) :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [cell, inside] with t bound ht
    have word : |anchoredSpeed 1 (solution.slope t) 1| ≤ 25 / 14058 := by
      rw [abs_of_nonneg bound.1]
      refine bound.2.trans ?_
      apply (div_le_iff₀ (by norm_num)).mpr
      norm_num
      exact ht.2
    exact ⟨word, word.trans (by norm_num)⟩

end
end Navier.Semantics.DriftNearUniformSurface

/-- info: 'Navier.Semantics.DriftNearUniformSurface.anchored_surface_le_of_cumulative_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformSurface.anchored_surface_le_of_cumulative_barrier

/-- info: 'Navier.Semantics.DriftNearUniformSurface.anchored_surface_ramp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformSurface.anchored_surface_ramp_bound

/-- info: 'Navier.Semantics.DriftNearUniformSurface.exists_one_percent_surface_and_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformSurface.exists_one_percent_surface_and_moment
