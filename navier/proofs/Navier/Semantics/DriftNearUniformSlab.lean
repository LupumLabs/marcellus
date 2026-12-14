import Navier.Semantics.DriftNearUniformLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! The energy space of a physical slab with zero velocity at its bed.
A square-integrable slope determines the anchored velocity and its trace. -/

namespace Navier.Semantics.DriftNearUniformSlab

open MeasureTheory Set Filter
open DriftNearUniformLimit (depthMeasure)
open scoped Topology ENNReal

set_option autoImplicit false

noncomputable section

/-- The real spatial L² space on the original physical depth. -/
abbrev SlabL2 (h : ℝ) := Lp ℝ 2 (depthMeasure h)

private def tailIndicator (h y : ℝ) : SlabL2 h :=
  indicatorConstLp 2 (s := Icc y h) measurableSet_Icc (by finiteness) (1 : ℝ)

/-- Evaluation of the bed-anchored velocity at a prescribed depth. -/
def traceAt (h y : ℝ) : StrongDual ℝ (SlabL2 h) := -(innerSL ℝ (tailIndicator h y))

private def extendSlope (h : ℝ) (f : SlabL2 h) : ℝ → ℝ := (Icc (0 : ℝ) h).indicator f

private theorem extendSlope_integrable {h : ℝ} (f : SlabL2 h) :
    Integrable (extendSlope h f) volume := by
  rw [extendSlope, integrable_indicator_iff measurableSet_Icc]
  exact (Lp.memLp f).integrable (by norm_num)

/-- The trace is the signed integral from the bed, including at both
endpoints of the exact physical interval. -/
private theorem traceAt_eq_primitive {h y : ℝ} (inside : y ∈ Icc 0 h) (f : SlabL2 h) :
    traceAt h y f = ∫ r in h..y, extendSlope h f r := by
  change -inner ℝ (tailIndicator h y) f = _
  rw [tailIndicator, L2.inner_indicatorConstLp_one,
    show (∫ r in h..y, extendSlope h f r) = -(∫ r in y..h, extendSlope h f r) from
      intervalIntegral.integral_symm y h,
    intervalIntegral.integral_of_le inside.2]
  change -(∫ r in Icc y h, f r ∂volume.restrict (Icc 0 h)) = -∫ r in Ioc y h, extendSlope h f r
  rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc inside.1 le_rfl),
    integral_Icc_eq_integral_Ioc]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := y) (b := h))] with r hr
  have inSlab : r ∈ Icc 0 h := ⟨inside.1.trans hr.1.le, hr.2⟩
  exact (indicator_of_mem inSlab f).symm

/-- The physical velocity is the signed integral of its slope from the bed. -/
theorem traceAt_eq_integral {h y : ℝ} (inside : y ∈ Icc 0 h) (f : SlabL2 h) :
    traceAt h y f = ∫ r in h..y, f r := by
  rw [traceAt_eq_primitive inside f]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_ge inside.2] at hr
  have inSlab : r ∈ Icc 0 h := ⟨inside.1.trans hr.1, hr.2⟩
  exact indicator_of_mem inSlab f

theorem trace_bed_eq_zero {h : ℝ} (depth : 0 ≤ h) (f : SlabL2 h) :
    traceAt h h f = 0 := by
  rw [traceAt_eq_primitive ⟨depth, le_rfl⟩, intervalIntegral.integral_same]

private theorem traceAt_continuousOn {h : ℝ} (f : SlabL2 h) :
    ContinuousOn (fun y => traceAt h y f) (Icc 0 h) :=
  ((extendSlope_integrable f).continuous_primitive h).continuousOn.congr
    (fun _ hy => traceAt_eq_primitive hy f)

private theorem traceAt_memLp {h : ℝ} (f : SlabL2 h) :
    MemLp (fun y => traceAt h y f) 2 (depthMeasure h) := by
  have continuous := traceAt_continuousOn f
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous
  refine MemLp.of_bound (continuous.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := h))]
    with y hy
  exact bound y hy

/-- The anchored profile has the original slope almost everywhere. -/
theorem traceAt_derivative_ae {h : ℝ} (f : SlabL2 h) :
    ∀ᵐ y ∂depthMeasure h, HasDerivAt (fun r => traceAt h r f) (f y) y := by
  have derivative : ∀ᵐ y ∂depthMeasure h,
      HasDerivAt (fun r => ∫ s in h..r, extendSlope h f s) (extendSlope h f y) y :=
    ae_restrict_of_ae <| (LocallyIntegrable.ae_hasDerivAt_integral (extendSlope_integrable f).locallyIntegrable).mono fun _ hd => hd h
  have interior : ∀ᵐ y ∂depthMeasure h, y ∈ Ioo 0 h := by
    change ∀ᵐ y ∂volume.restrict (Icc 0 h), y ∈ Ioo 0 h
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [derivative, interior] with y dy hy
  have slopeAt : extendSlope h f y = f y := indicator_of_mem (Ioo_subset_Icc_self hy) _
  apply (dy.congr_deriv slopeAt).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hy.1 hy.2] with z hz
  exact traceAt_eq_primitive hz f

private theorem traceAt_sq_le {h y : ℝ} (inside : y ∈ Icc 0 h) (f : SlabL2 h) :
    (traceAt h y f) ^ 2 ≤ h * ‖f‖ ^ 2 := by
  have indicatorSq : ‖tailIndicator h y‖ ^ 2 = h - y := by
    rw [← real_inner_self_eq_norm_sq, tailIndicator, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
    simp only [inter_self, depthMeasure, measureReal_restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc inside.1 le_rfl), Real.volume_real_Icc_of_le inside.2]
  have bound : ‖traceAt h y f‖ ≤ ‖tailIndicator h y‖ * ‖f‖ := by
    change ‖-inner ℝ (tailIndicator h y) f‖ ≤ _
    rw [norm_neg]
    exact norm_inner_le_norm _ _
  have square := pow_le_pow_left₀ (norm_nonneg _) bound 2
  rw [mul_pow, indicatorSq, Real.norm_eq_abs, sq_abs] at square
  exact square.trans (mul_le_mul_of_nonneg_right (sub_le_self h inside.1) (sq_nonneg _))

private theorem anchor_norm_le {h : ℝ} (depth : 0 ≤ h) (f : SlabL2 h) :
    ‖(traceAt_memLp f).toLp (fun y => traceAt h y f)‖ ≤ h * ‖f‖ := by
  let g := (traceAt_memLp f).toLp (fun y => traceAt h y f)
  have normSq : ‖g‖ ^ 2 = ∫ y, traceAt h y f ^ 2 ∂depthMeasure h := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(traceAt_memLp f).coeFn_toLp] with y hy
    change inner ℝ (g y) (g y) = (traceAt h y f) ^ 2
    change g y = traceAt h y f at hy
    rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have comparison : ‖g‖ ^ 2 ≤ (h * ‖f‖) ^ 2 := calc
    _ = ∫ y, traceAt h y f ^ 2 ∂depthMeasure h := normSq
    _ ≤ ∫ _ : ℝ, h * ‖f‖ ^ 2 ∂depthMeasure h :=
      integral_mono_ae (traceAt_memLp f).integrable_sq (integrable_const _) (by
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := h))]
          with y hy
        exact traceAt_sq_le hy f)
    _ = _ := by
      rw [integral_const, smul_eq_mul]
      change (volume.restrict (Icc (0 : ℝ) h)).real univ * (h * ‖f‖ ^ 2) = (h * ‖f‖) ^ 2
      rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter,
        Real.volume_real_Icc_of_le depth, sub_zero]
      ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg depth (norm_nonneg _))).mp comparison

/-- The energy-space inclusion sends a slope to its actual bed-anchored
velocity in the same spatial L² space. -/
def inclusion (h : ℝ) (depth : 0 ≤ h) : SlabL2 h →L[ℝ] SlabL2 h :=
  LinearMap.mkContinuous
    { toFun := fun f => (traceAt_memLp f).toLp (fun y => traceAt h y f)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(traceAt_memLp (f + g)).coeFn_toLp, (traceAt_memLp f).coeFn_toLp,
          (traceAt_memLp g).coeFn_toLp, Lp.coeFn_add
            ((traceAt_memLp f).toLp (fun y => traceAt h y f))
            ((traceAt_memLp g).toLp (fun y => traceAt h y g))] with y sum a b pointwise
        rw [sum, pointwise]
        simp only [Pi.add_apply, a, b, map_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [(traceAt_memLp (c • f)).coeFn_toLp, (traceAt_memLp f).coeFn_toLp,
          Lp.coeFn_smul c ((traceAt_memLp f).toLp (fun y => traceAt h y f))] with y scaled a pointwise
        rw [RingHom.id_apply, scaled, pointwise]
        simp only [Pi.smul_apply, a, map_smul] }
    h (anchor_norm_le depth)

theorem inclusion_coe {h : ℝ} (depth : 0 ≤ h) (f : SlabL2 h) :
    ⇑(inclusion h depth f) =ᵐ[depthMeasure h] fun y => traceAt h y f :=
  (traceAt_memLp f).coeFn_toLp

end
end Navier.Semantics.DriftNearUniformSlab

/-- info: 'Navier.Semantics.DriftNearUniformSlab.traceAt_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformSlab.traceAt_eq_integral

/-- info: 'Navier.Semantics.DriftNearUniformSlab.traceAt_derivative_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformSlab.traceAt_derivative_ae

/-- info: 'Navier.Semantics.DriftNearUniformSlab.inclusion_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformSlab.inclusion_coe

/-- info: 'Navier.Semantics.DriftNearUniformSlab.trace_bed_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformSlab.trace_bed_eq_zero
