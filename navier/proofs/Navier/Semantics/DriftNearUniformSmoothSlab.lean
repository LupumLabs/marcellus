import Navier.Semantics.DriftNearUniformWeakEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! A smooth conservative solution supplies the variational equation with
the same physical profiles, traces, coefficient, and prescribed flux. -/

namespace Navier.Semantics.DriftNearUniformSmoothSlab

open Set Filter MeasureTheory
open DriftNearUniformLimit (depthMeasure)
open DriftNearUniformEnergy (prefixMeasure)
open DriftNearUniformPDE (SmoothConservative flux cumulative_flux_difference)
open DriftNearUniformPhysical (cumulative)
open DriftNearUniformSlab (SlabL2 inclusion inclusion_coe traceAt traceAt_eq_integral
  trace_bed_eq_zero traceAt_derivative_ae)
open DriftNearUniformWeakEnergy (WeakSlabSolution weakRhs)
open FreeSurfaceHilbertTimeRegularization (timeMeasure formPivot HasWeakTimeDerivative)
open FreeSurfaceHilbertWeakEnergy (formPivot_apply)
open scoped Topology ENNReal ContDiff

set_option autoImplicit false

noncomputable section

private theorem continuous_interval_memLp {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    {f : ℝ → E} {p : ℝ≥0∞} (continuous : ContinuousOn f (Icc a b)) :
    MemLp f p (volume.restrict (Icc a b)) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous
  refine MemLp.of_bound (continuous.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bound t ht

private theorem physical_prod (h T : ℝ) :
    (timeMeasure 0 T).prod (depthMeasure h) = prefixMeasure h T := by
  simp only [timeMeasure, depthMeasure, prefixMeasure, Measure.prod_restrict]

private theorem continuous_rectangle_memLp {h T : ℝ} {F : ℝ × ℝ → ℝ} {p : ℝ≥0∞}
    (continuous : ContinuousOn F (Icc 0 T ×ˢ Icc 0 h)) :
    MemLp F p (prefixMeasure h T) := by
  obtain ⟨C, bound⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn continuous
  letI : IsFiniteMeasure (prefixMeasure h T) := physical_prod h T ▸ inferInstanceAs
    (IsFiniteMeasure ((timeMeasure 0 T).prod (depthMeasure h)))
  refine MemLp.of_bound (continuous.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)) C ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with t ht
  exact bound t ht

private theorem at_depth_continuous {h T : ℝ} {F : ℝ → ℝ → ℝ}
    (continuous : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc 0 h))
    {y : ℝ} (hy : y ∈ Icc 0 h) : ContinuousOn (fun t => F t y) (Icc 0 T) :=
  continuous.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, hy⟩)

private theorem at_time_continuous {h T : ℝ} {F : ℝ → ℝ → ℝ}
    (continuous : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc 0 h))
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContinuousOn (F t) (Icc 0 h) :=
  continuous.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨ht, hy⟩)

private def slice {h T : ℝ} {F : ℝ → ℝ → ℝ}
    (continuous : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc 0 h)) (t : ℝ) :
    SlabL2 h :=
  if ht : t ∈ Icc 0 T then (continuous_interval_memLp (at_time_continuous continuous ht)).toLp (F t)
  else 0

private theorem slice_coe {h T : ℝ} {F : ℝ → ℝ → ℝ}
    (continuous : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc 0 h))
    {t : ℝ} (ht : t ∈ Icc 0 T) : ⇑(slice continuous t) =ᵐ[depthMeasure h] F t := by
  rw [slice, dif_pos ht]
  exact MemLp.coeFn_toLp _

private theorem norm_sq_integral {h : ℝ} (g : SlabL2 h) :
    ‖g‖ ^ 2 = ∫ y, g y ^ 2 ∂depthMeasure h := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, pow_two]

private theorem slice_continuousOn {h T : ℝ} {F : ℝ → ℝ → ℝ}
    (continuous : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc 0 h)) :
    ContinuousOn (slice continuous) (Icc 0 T) := by
  obtain ⟨C, bound⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn continuous
  intro t ht
  have depthMember : ∀ᵐ y ∂depthMeasure h, y ∈ Icc 0 h := ae_restrict_mem measurableSet_Icc
  have timeMember : ∀ᶠ r in 𝓝[Icc 0 T] t, r ∈ Icc 0 T := self_mem_nhdsWithin
  have limit := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝[Icc 0 T] t) (μ := depthMeasure h) (F := fun s y => (F s y - F t y) ^ 2)
    (f := fun _ => (0 : ℝ)) (fun _ => (2 * C) ^ 2) ?_ ?_ (integrable_const _) ?_
  · have matching : (fun s => ∫ y, (F s y - F t y) ^ 2 ∂depthMeasure h) =ᶠ[𝓝[Icc 0 T] t]
        fun s => ‖slice continuous s - slice continuous t‖ ^ 2 := by
      filter_upwards [timeMember] with s hs
      rw [norm_sq_integral]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (slice continuous s) (slice continuous t),
        slice_coe continuous hs, slice_coe continuous ht] with y diff a b
      simp only [diff, Pi.sub_apply, a, b]
    rw [integral_zero] at limit
    apply tendsto_iff_dist_tendsto_zero.mpr
    have result := (Real.continuous_sqrt.tendsto 0).comp (limit.congr' matching)
    simpa only [Function.comp_def, dist_eq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using result
  · filter_upwards [timeMember] with s hs
    have diff := ((at_time_continuous continuous hs).sub (at_time_continuous continuous ht)).pow 2
    exact diff.aestronglyMeasurable measurableSet_Icc
  · filter_upwards [timeMember] with s hs
    filter_upwards [depthMember] with y hy
    have combined : ‖F s y‖ + ‖F t y‖ ≤ C + C :=
      add_le_add (bound (s, y) ⟨hs, hy⟩) (bound (t, y) ⟨ht, hy⟩)
    have delta : ‖F s y - F t y‖ ≤ 2 * C := (norm_sub_le _ _).trans (by rwa [two_mul])
    have square := pow_le_pow_left₀ (norm_nonneg _) delta 2
    simpa only [Real.norm_eq_abs, sq_abs, abs_of_nonneg (sq_nonneg (F s y - F t y))] using square
  · filter_upwards [depthMember] with y hy
    have continuity : Tendsto (fun s => F s y) (𝓝[Icc 0 T] t) (𝓝 (F t y)) :=
      (at_depth_continuous continuous hy) t ht
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (continuity.sub (tendsto_const_nhds (x := F t y))).pow 2

private theorem integral_extend_eq {h a b : ℝ} {f : ℝ → ℝ}
    (ha : a ∈ Icc 0 h) (hb : b ∈ Icc 0 h) :
    (∫ y in a..b, (Icc (0 : ℝ) h).indicator f y) = ∫ y in a..b, f y :=
  intervalIntegral.integral_congr fun _ hy => indicator_of_mem (uIcc_subset_Icc ha hb hy) f

/-- The original conservative PDE against a bed-anchored slope test.
The test vanishes at the bed, and the surface term is the original
prescribed flux times the true velocity trace of the test. -/
theorem depth_pairing {h T : ℝ} (depth : 0 ≤ h)
    {U Ut Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : SmoothConservative h T U Ut Uy K q)
    {t : ℝ} (time : t ∈ Ioc 0 T) (f : SlabL2 h) :
    (∫ y, Ut t y * traceAt h y f ∂depthMeasure h) =
      q t * traceAt h 0 f - ∫ y, flux K Uy t y * f y ∂depthMeasure h := by
  let G := (Icc (0 : ℝ) h).indicator (Ut t)
  let v := (Icc (0 : ℝ) h).indicator (⇑f)
  let H (y : ℝ) := flux K Uy t 0 + ∫ z in (0 : ℝ)..y, G z
  let P (y : ℝ) := ∫ z in h..y, v z
  have zero : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, depth⟩
  have last : h ∈ Icc 0 h := ⟨depth, le_rfl⟩
  have rate := at_time_continuous solution.rate ⟨time.1.le, time.2⟩
  have GInt : Integrable G volume := (integrable_indicator_iff measurableSet_Icc).mpr rate.integrableOn_Icc
  have vInt : Integrable v volume := (integrable_indicator_iff measurableSet_Icc).mpr
    ((Lp.memLp f).integrable (by norm_num))
  have HContact (y : ℝ) (hy : y ∈ Icc 0 h) : H y = flux K Uy t y := by
    have physical := cumulative_flux_difference solution time hy
    simp only [cumulative] at physical
    dsimp only [H, G]
    rw [integral_extend_eq zero hy, physical]
    ring
  have PContact (y : ℝ) (hy : y ∈ Icc 0 h) : P y = traceAt h y f := by
    exact (integral_extend_eq last hy).trans (traceAt_eq_integral hy f).symm
  have constant : AbsolutelyContinuousOnInterval (fun _ : ℝ => flux K Uy t 0) 0 h := by
    simp [AbsolutelyContinuousOnInterval]
    exact tendsto_const_nhds
  have Hac : AbsolutelyContinuousOnInterval H 0 h := constant.fun_add
    (GInt.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have Pac : AbsolutelyContinuousOnInterval P 0 h :=
    vInt.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc
  have interior : ∀ᵐ y ∂depthMeasure h, y ∈ Ioo 0 h := by
    change ∀ᵐ y ∂volume.restrict (Icc 0 h), y ∈ Ioo 0 h
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hDeriv (y : ℝ) (hy : y ∈ Ioo 0 h) : deriv H y = Ut t y := by
    apply HasDerivAt.deriv
    apply (solution.equation t time y hy).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hy.1 hy.2] with z hz
    exact HContact z hz
  have pDeriv : ∀ᵐ y ∂depthMeasure h, deriv P y = f y := by
    filter_upwards [traceAt_derivative_ae f, interior] with y derivative hy
    apply HasDerivAt.deriv
    apply derivative.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hy.1 hy.2] with z hz
    exact PContact z hz
  have left : (fun y => P y * deriv H y) =ᵐ[depthMeasure h] fun y => Ut t y * traceAt h y f := by
    filter_upwards [interior] with y hy
    rw [PContact y (Ioo_subset_Icc_self hy), hDeriv y hy, mul_comm]
  have right : (fun y => deriv P y * H y) =ᵐ[depthMeasure h] fun y => flux K Uy t y * f y := by
    filter_upwards [interior, pDeriv] with y hy dy
    rw [dy, HContact y (Ioo_subset_Icc_self hy), mul_comm]
  have parts := Pac.integral_mul_deriv_eq_deriv_mul Hac
  simp only [intervalIntegral.integral_of_le depth, ← integral_Icc_eq_integral_Ioc] at parts
  rw [integral_congr_ae left, integral_congr_ae right, PContact h last, PContact 0 zero,
    HContact h last, HContact 0 zero, trace_bed_eq_zero depth, solution.surface t time] at parts
  linarith only [parts]

private theorem time_pairing {h T : ℝ} (horizon : 0 ≤ T)
    {U Ut Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : SmoothConservative h T U Ut Uy K q)
    {θ f : ℝ → ℝ} (smooth : ContDiff ℝ ∞ θ) (initial : θ 0 = 0) (final : θ T = 0)
    (fInt : Integrable f (depthMeasure h)) :
    (∫ s, deriv θ s * (∫ y, U s y * f y ∂depthMeasure h) ∂timeMeasure 0 T) =
      -(∫ s, θ s * (∫ y, Ut s y * f y ∂depthMeasure h) ∂timeMeasure 0 T) := by
  have θc : Continuous θ := smooth.continuous
  have dc : Continuous (deriv θ) := smooth.continuous_deriv (by norm_num)
  have product (a : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (ca : Continuous a)
      (cF : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc 0 h)) :
      Integrable (fun p : ℝ × ℝ => (a p.1 * F p.1 p.2) * f p.2)
        ((timeMeasure 0 T).prod (depthMeasure h)) := by
    have base : Integrable (fun p : ℝ × ℝ => f p.2) ((timeMeasure 0 T).prod (depthMeasure h)) := by
      simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod fInt
    have upper : MemLp (fun p : ℝ × ℝ => a p.1 * F p.1 p.2) ∞
        ((timeMeasure 0 T).prod (depthMeasure h)) := by
      rw [physical_prod]
      exact continuous_rectangle_memLp ((ca.comp continuous_fst).continuousOn.mul cF)
    exact base.mul_of_top_right upper
  have swap (a : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (ca : Continuous a)
      (cF : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc 0 h)) :
      (∫ s, a s * (∫ y, F s y * f y ∂depthMeasure h) ∂timeMeasure 0 T) =
        ∫ y, (∫ s, a s * F s y ∂timeMeasure 0 T) * f y ∂depthMeasure h := by
    simp_rw [← integral_const_mul, ← mul_assoc]
    rw [integral_integral_swap (product a F ca cF)]
    simp_rw [integral_mul_const]
  have perDepth (y : ℝ) (hy : y ∈ Icc 0 h) :
      (∫ s, deriv θ s * U s y ∂timeMeasure 0 T) =
        -(∫ s, θ s * Ut s y ∂timeMeasure 0 T) := by
    have velocity := at_depth_continuous solution.velocity hy
    have rate := at_depth_continuous solution.rate hy
    have derivative (s : ℝ) (hs : s ∈ Ioo (min 0 T) (max 0 T)) :
        HasDerivAt (fun r => U r y) (Ut s y) s := by
      rw [min_eq_left horizon, max_eq_right horizon] at hs
      exact (solution.timeDeriv s ⟨hs.1, hs.2.le⟩ y hy).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (by simpa only [uIcc_of_le horizon] using velocity) θc.continuousOn derivative
      (fun _ _ => (smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt)
      (rate.intervalIntegrable_of_Icc horizon) (dc.intervalIntegrable 0 T)
    simp only [timeMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le horizon]
    simpa only [initial, final, mul_zero, zero_mul, sub_self, zero_sub, mul_comm] using parts
  rw [swap (deriv θ) U dc solution.velocity, swap θ Ut θc solution.rate, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := h))] with y hy
  rw [perDepth y hy, neg_mul]

private theorem anchor_state {h T : ℝ} (depth : 0 ≤ h)
    {U Ut Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : SmoothConservative h T U Ut Uy K q)
    (slopeContinuous : ContinuousOn (Function.uncurry Uy) (Icc 0 T ×ˢ Icc 0 h))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    slice solution.velocity t = inclusion h depth (slice slopeContinuous t) := by
  apply Lp.ext
  filter_upwards [slice_coe solution.velocity ht, inclusion_coe depth (slice slopeContinuous t),
    ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := h))] with y value image hy
  rw [value, image, traceAt_eq_integral hy]
  have loss : (∫ z in h..y, (slice slopeContinuous t) z) = ∫ z in h..y, Uy t z := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_ge hy.2]
    exact ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hy.1)))
      (slice_coe slopeContinuous ht)
  rw [loss, intervalIntegral.integral_symm y h]
  have range : Icc y h ⊆ Icc 0 h := Icc_subset_Icc_left hy.1
  have primitive := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.2
    ((at_time_continuous solution.velocity ht).mono range)
    (fun z hz => (solution.depthDeriv t ht z (range (Ioo_subset_Icc_self hz))).hasDerivAt
      (Icc_mem_nhds (hy.1.trans_lt hz.1) hz.2))
    (((at_time_continuous slopeContinuous ht).mono range).intervalIntegrable_of_Icc hy.2)
  rw [primitive, solution.bed t ht, zero_sub, neg_neg]

private theorem positive_time_ae (T : ℝ) : ∀ᵐ s ∂timeMeasure 0 T, s ∈ Ioc 0 T := by
  rw [timeMeasure, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioc

/-- The original prescribed flux belongs to the weak time test space by its
exact conormal contact with the closed-slab solution. -/
theorem forcing_memLp {h T : ℝ} (depth : 0 ≤ h)
    {U Ut Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : SmoothConservative h T U Ut Uy K q) :
    MemLp q 2 (timeMeasure 0 T) := by
  have continuous := (at_depth_continuous (F := flux K Uy) solution.continuousFlux
    (show (0 : ℝ) ∈ Icc 0 h from ⟨le_rfl, depth⟩)).neg
  refine (continuous_interval_memLp continuous).ae_eq ?_
  filter_upwards [positive_time_ae T] with t ht
  rw [solution.surface t ht, neg_neg]

private theorem inner_slice {h T : ℝ} {F : ℝ → ℝ → ℝ}
    (continuous : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc 0 h))
    {t : ℝ} (time : t ∈ Icc 0 T) (f : SlabL2 h) :
    inner ℝ (slice continuous t) f = ∫ y, F t y * f y ∂depthMeasure h := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [slice_coe continuous time] with y actual
  simp only [RCLike.inner_apply, conj_trivial, actual, mul_comm]

private theorem weak_equation {h T : ℝ} (depth : 0 ≤ h) (horizon : 0 ≤ T)
    {U Ut Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : SmoothConservative h T U Ut Uy K q)
    (slopeContinuous : ContinuousOn (Function.uncurry Uy) (Icc 0 T ×ˢ Icc 0 h)) :
    HasWeakTimeDerivative (inclusion h depth) 0 T (slice slopeContinuous)
      (weakRhs h q (slice (F := flux K Uy) solution.continuousFlux)) := by
  intro θ smooth _ support
  let I := inclusion h depth
  let m (s : ℝ) := formPivot I (slice slopeContinuous s)
  let g := weakRhs h q (slice (F := flux K Uy) solution.continuousFlux)
  have h₁ : MemLp (deriv θ) 2 (timeMeasure 0 T) :=
    continuous_interval_memLp (smooth.continuous_deriv (by norm_num)).continuousOn
  have h₂ : MemLp θ 2 (timeMeasure 0 T) := continuous_interval_memLp smooth.continuous.continuousOn
  have mLp : MemLp m 2 (timeMeasure 0 T) :=
    (formPivot I).comp_memLp' (continuous_interval_memLp (slice_continuousOn slopeContinuous))
  have fluxLp : MemLp (slice (F := flux K Uy) solution.continuousFlux) 2 (timeMeasure 0 T) :=
    continuous_interval_memLp (slice_continuousOn (F := flux K Uy) solution.continuousFlux)
  have gLp : MemLp g 2 (timeMeasure 0 T) :=
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (traceAt h 0)).comp_memLp'
      (forcing_memLp depth solution)).sub ((innerSL ℝ).comp_memLp' fluxLp)
  have massInt : Integrable (fun s => deriv θ s • m s) (timeMeasure 0 T) :=
    memLp_one_iff_integrable.mp (mLp.smul h₁)
  have rhsInt : Integrable (fun s => θ s • g s) (timeMeasure 0 T) :=
    memLp_one_iff_integrable.mp (gLp.smul h₂)
  ext f
  change (∫ s, deriv θ s • m s ∂timeMeasure 0 T) f =
    (-(∫ s, θ s • g s ∂timeMeasure 0 T)) f
  rw [ContinuousLinearMap.integral_apply massInt, neg_apply, ContinuousLinearMap.integral_apply rhsInt]
  have massContact : (fun s => (deriv θ s • m s) f) =ᵐ[timeMeasure 0 T] fun s =>
      deriv θ s * (∫ y, U s y * (I f) y ∂depthMeasure h) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := T))] with s hs
    simp only [m, smul_apply, smul_eq_mul, formPivot_apply]
    rw [← anchor_state depth solution slopeContinuous hs, inner_slice solution.velocity hs]
  have rhsContact : (fun s => (θ s • g s) f) =ᵐ[timeMeasure 0 T] fun s =>
      θ s * (∫ y, Ut s y * (I f) y ∂depthMeasure h) := by
    filter_upwards [positive_time_ae T] with s hs
    have anchored : (∫ y, Ut s y * (I f) y ∂depthMeasure h) =
        ∫ y, Ut s y * traceAt h y f ∂depthMeasure h := by
      apply integral_congr_ae
      filter_upwards [inclusion_coe depth f] with y actual
      change Ut s y * (inclusion h depth f) y = _
      rw [actual]
    simp only [g, weakRhs, smul_apply, smul_eq_mul, sub_apply]
    change θ s * (q s * traceAt h 0 f - inner ℝ (slice (F := flux K Uy) solution.continuousFlux s) f) = _
    rw [inner_slice (F := flux K Uy) solution.continuousFlux ⟨hs.1.le, hs.2⟩, anchored, depth_pairing depth solution hs]
  rw [integral_congr_ae massContact, integral_congr_ae rhsContact]
  exact time_pairing horizon solution smooth
    (image_eq_zero_of_notMem_tsupport (fun member => (lt_irrefl (0 : ℝ)) (support member).1))
    (image_eq_zero_of_notMem_tsupport (fun member => (lt_irrefl T) (support member).2))
    ((Lp.memLp (I f)).integrable (by norm_num))

/-- The physical smooth solution produces the weak slab witness with the
same velocity, slope, coefficient, flux and original time trace. -/
def of_smooth {h T : ℝ} (depth : 0 ≤ h) (horizon : 0 ≤ T)
    {U Ut Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : SmoothConservative h T U Ut Uy K q)
    (slopeContinuous : ContinuousOn (Function.uncurry Uy) (Icc 0 T ×ˢ Icc 0 h))
    (coefficient : MemLp (Function.uncurry K) ∞ (prefixMeasure h T)) :
    WeakSlabSolution h T depth U Uy K q where
  stateTrace := slice solution.velocity
  slope := slice slopeContinuous
  flux := slice (F := flux K Uy) solution.continuousFlux
  stateContinuous := slice_continuousOn solution.velocity
  stateFromSlope := (ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun _ ht =>
    anchor_state depth solution slopeContinuous ht
  originalProfile := fun _ ht => slice_coe solution.velocity ht
  originalSlope := (ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun _ ht =>
    slice_coe slopeContinuous ht
  originalFlux := (ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun _ ht =>
    slice_coe (F := flux K Uy) solution.continuousFlux ht
  timeForcing := forcing_memLp depth solution
  timeSlope := continuous_interval_memLp (slice_continuousOn slopeContinuous)
  timeFlux := continuous_interval_memLp (slice_continuousOn (F := flux K Uy) solution.continuousFlux)
  spaceTimeSlope := continuous_rectangle_memLp slopeContinuous
  coefficient := coefficient
  weak := weak_equation depth horizon solution slopeContinuous

/-- The variational witness retains the from-rest profile at physical time zero. -/
theorem state_initial_eq_zero {h T : ℝ} (depth : 0 ≤ h) (horizon : 0 ≤ T)
    {U Ut Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : SmoothConservative h T U Ut Uy K q)
    (slopeContinuous : ContinuousOn (Function.uncurry Uy) (Icc 0 T ×ˢ Icc 0 h))
    (coefficient : MemLp (Function.uncurry K) ∞ (prefixMeasure h T)) :
    (of_smooth depth horizon solution slopeContinuous coefficient).stateTrace 0 = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [(of_smooth depth horizon solution slopeContinuous coefficient).originalProfile 0
    ⟨le_rfl, horizon⟩, ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := h))]
      with y orig hy
  exact orig.trans (solution.initial y hy)

/-- Smooth approximating solutions at the original ramp and depth supply the
survival and moment bounds on the target weak solution's original time trace.
The smooth solutions and the almost-everywhere coefficient approximation
are supplied. Strong convergence of the profiles is derived. -/
theorem ramp_limit_of_smooth_slabs {h T k₀ ε qEnd B : ℝ}
    {V Vt Vy Kₙ Kt Vty : ℕ → ℝ → ℝ → ℝ} {U Uy K : ℝ → ℝ → ℝ}
    (depth : 0 < h) (horizon : 0 < T) (diffusivity : 0 < k₀)
    (epsUpper : ε < 1) (terminalFlux : 0 ≤ qEnd)
    (solutions : ∀ n, SmoothConservative h T (V n) (Vt n) (Vy n) (Kₙ n) (fun t => qEnd * t / T))
    (derivatives : ∀ n, DriftNearUniformPDE.SmoothFluxEvolution h T (Vt n) (Vy n) (Kₙ n) (Kt n) (Vty n))
    (slopeContinuous : ∀ n, ContinuousOn (Function.uncurry (Vy n)) (Icc 0 T ×ˢ Icc 0 h))
    (elliptic : ∀ n t, t ∈ Ioc 0 T → ∀ y ∈ Ioo 0 h, (1 - ε) * k₀ ≤ Kₙ n t y)
    (growth : ∀ n, ∃ rate : ℝ, ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, Kt n t y / Kₙ n t y ≤ rate)
    (approxMeasurable : ∀ n, AEStronglyMeasurable (Function.uncurry (Kₙ n)) (prefixMeasure h T))
    (bounds : ∀ n, ∀ᵐ p ∂prefixMeasure h T, ‖Kₙ n p.1 p.2‖ ≤ B)
    (coefficients : ∀ᵐ p ∂prefixMeasure h T, Tendsto (fun n => Kₙ n p.1 p.2) atTop (𝓝 (K p.1 p.2)))
    (target : WeakSlabSolution h T depth.le U Uy K (fun t => qEnd * t / T))
    (initial : ∀ᵐ y ∂depthMeasure h, U 0 y = 0) :
    let cap := qEnd * h ^ 2 / (2 * (1 - ε) * k₀)
    ∀ t ∈ Icc 0 T, (∀ᵐ y ∂depthMeasure h, 0 ≤ U t y) ∧
      (∫ y in (0 : ℝ)..h, U t y) ≤ cap ∧
      DriftShearBound.profileMoment h (U t) ≤ (∫ y in (0 : ℝ)..h, U t y) ^ 2 / 2 ∧
      DriftShearBound.profileMoment h (U t) ≤ cap ^ 2 / 2 := by
  let approx n := of_smooth depth.le horizon.le (solutions n) (slopeContinuous n)
    (memLp_top_of_bound (approxMeasurable n) B (bounds n))
  have commonInitial (n : ℕ) : V n 0 =ᵐ[depthMeasure h] U 0 := by
    filter_upwards [initial, ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := h))]
      with y zero hy
    exact ((solutions n).initial y hy).trans zero.symm
  have interior : ∀ᵐ p ∂prefixMeasure h T, p.1 ∈ Ioc 0 T ∧ p.2 ∈ Ioo 0 h := by
    have original : prefixMeasure h T = (volume.restrict (Ioc (0 : ℝ) T)).prod
        (volume.restrict (Ioo (0 : ℝ) h)) := by
      rw [prefixMeasure, ← Measure.prod_restrict, Measure.restrict_congr_set Ioc_ae_eq_Icc,
        Measure.restrict_congr_set Ioo_ae_eq_Icc]
    rw [original, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)
  have lower (n : ℕ) : ∀ᵐ p ∂prefixMeasure h T, (1 - ε) * k₀ ≤ Kₙ n p.1 p.2 :=
    interior.mono fun p hp => elliptic n p.1 hp.1 p.2 hp.2
  have strong := DriftNearUniformWeakEnergy.strong_of_weak_slabs horizon
    (mul_pos (sub_pos.mpr epsUpper) diffusivity) (forcing_memLp depth.le (solutions 0))
    approx target commonInitial lower bounds coefficients
  exact DriftNearUniformLimit.ramp_limit_all_prefixes depth horizon diffusivity epsUpper terminalFlux
    solutions derivatives elliptic growth
    (fun t ht => (Lp.memLp (target.stateTrace t)).ae_eq (target.originalProfile t ht)) strong


end
end Navier.Semantics.DriftNearUniformSmoothSlab

/-- info: 'Navier.Semantics.DriftNearUniformSmoothSlab.depth_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformSmoothSlab.depth_pairing

/-- info: 'Navier.Semantics.DriftNearUniformSmoothSlab.forcing_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformSmoothSlab.forcing_memLp

/-- info: 'Navier.Semantics.DriftNearUniformSmoothSlab.of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformSmoothSlab.of_smooth

/-- info: 'Navier.Semantics.DriftNearUniformSmoothSlab.state_initial_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformSmoothSlab.state_initial_eq_zero

/-- info: 'Navier.Semantics.DriftNearUniformSmoothSlab.ramp_limit_of_smooth_slabs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformSmoothSlab.ramp_limit_of_smooth_slabs
