import Navier.Semantics.DriftNearUniformWeakEnergy
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Square-integrable fields on the physical rectangle have square-integrable
time slices with their original depth representatives. -/

namespace Navier.Semantics.DriftNearUniformSections

open MeasureTheory Set Filter TopologicalSpace
open DriftNearUniformEnergy (prefixMeasure)
open DriftNearUniformLimit (depthMeasure)
open DriftNearUniformSlab (SlabL2)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped Topology ENNReal

set_option autoImplicit false

noncomputable section

theorem time_depth_measure (h T : ℝ) :
    (timeMeasure 0 T).prod (depthMeasure h) = prefixMeasure h T := by
  simp only [timeMeasure, depthMeasure, prefixMeasure, Measure.prod_restrict]

private theorem aeStronglyMeasurable_of_dist {E : Type*} [MetricSpace E] [SecondCountableTopology E]
    {μ : Measure ℝ} {v : ℝ → E} (distances : ∀ w : E, AEMeasurable (fun t => dist (v t) w) μ) :
    AEStronglyMeasurable v μ := by
  borelize E
  let balls : Set (Set E) := {b | ∃ w : E, ∃ r : ℝ, b = Metric.ball w r}
  have basis : IsTopologicalBasis balls := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨w, r, rfl⟩
      exact Metric.isOpen_ball
    · intro y s hy hs
      obtain ⟨r, pos, subset⟩ := Metric.isOpen_iff.mp hs y hy
      exact ⟨_, ⟨y, r, rfl⟩, Metric.mem_ball_self pos, subset⟩
  have measurable : NullMeasurable v μ := by
    change @Measurable (NullMeasurableSpace ℝ μ) E _ _ v
    apply measurable_of_isOpen
    intro s hs
    obtain ⟨cover, inside, countable, union⟩ := basis.exists_countable_biUnion_of_isOpen hs
    rw [union]
    simp only [preimage_iUnion]
    apply MeasurableSet.biUnion countable
    intro b hb
    obtain ⟨w, r, rfl⟩ := inside hb
    change NullMeasurableSet ((fun t => dist (v t) w) ⁻¹' Iio r) μ
    exact (distances w).nullMeasurableSet_preimage measurableSet_Iio
  exact measurable.aemeasurable.aestronglyMeasurable

private theorem dist_sq_integral {h : ℝ} {F : ℝ → ℝ} {v : SlabL2 h}
    (contact : ⇑v =ᵐ[depthMeasure h] F) (w : SlabL2 h) :
    dist v w ^ 2 = ∫ y, (F y - w y) ^ 2 ∂depthMeasure h := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub v w, contact] with y diff same
  simp only [diff, Pi.sub_apply, same, RCLike.inner_apply, conj_trivial, pow_two]

/-- A spacetime L² field supplies actual L² depth sections almost everywhere,
and the resulting depth-space-valued curve is itself square integrable. -/
theorem exists_L2_sections {h T : ℝ} {F : ℝ × ℝ → ℝ} (member : MemLp F 2 (prefixMeasure h T)) :
    ∃ v : ℝ → SlabL2 h, MemLp v 2 (timeMeasure 0 T) ∧
      ∀ᵐ t ∂timeMeasure 0 T, ⇑(v t) =ᵐ[depthMeasure h] fun y => F (t, y) := by
  classical
  have physical : MemLp F 2 ((timeMeasure 0 T).prod (depthMeasure h)) := by
    rwa [time_depth_measure]
  have slices : ∀ᵐ t ∂timeMeasure 0 T, MemLp (fun y => F (t, y)) 2 (depthMeasure h) := by
    filter_upwards [physical.1.prodMk_left, physical.integrable_sq.prod_right_ae] with t measured integrable
    exact (memLp_two_iff_integrable_sq measured).mpr integrable
  let v (t : ℝ) : SlabL2 h :=
    if fit : MemLp (fun y => F (t, y)) 2 (depthMeasure h) then fit.toLp (fun y => F (t, y)) else 0
  have original : ∀ᵐ t ∂timeMeasure 0 T, ⇑(v t) =ᵐ[depthMeasure h] fun y => F (t, y) := by
    filter_upwards [slices] with t fit
    simp only [v, dif_pos fit]
    exact fit.coeFn_toLp
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have measurable : AEStronglyMeasurable v (timeMeasure 0 T) := by
    apply aeStronglyMeasurable_of_dist
    intro w
    have diff := physical.sub ((Lp.memLp w).comp_snd (timeMeasure 0 T))
    have integral := diff.integrable_sq.aestronglyMeasurable.integral_prod_right'
    apply (Real.continuous_sqrt.measurable.comp_aemeasurable integral.aemeasurable).congr
    filter_upwards [original] with t ht
    have equal := dist_sq_integral ht w
    change Real.sqrt (∫ y, (F (t, y) - w y) ^ 2 ∂depthMeasure h) = dist (v t) w
    rw [← equal, Real.sqrt_sq dist_nonneg]
  refine ⟨v, (memLp_two_iff_integrable_sq_norm measurable).mpr ?_, original⟩
  apply physical.integrable_sq.integral_prod_left.congr
  filter_upwards [original] with t ht
  have exactNorm := dist_sq_integral ht (0 : SlabL2 h)
  rw [dist_zero_right] at exactNorm
  rw [exactNorm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero ℝ 2 (depthMeasure h)] with y hy
  rw [hy, Pi.zero_apply, sub_zero]

end
end Navier.Semantics.DriftNearUniformSections

/-- info: 'Navier.Semantics.DriftNearUniformSections.exists_L2_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformSections.exists_L2_sections
