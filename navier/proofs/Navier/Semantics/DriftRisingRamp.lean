import Navier.Semantics.DriftStepBoundary
import Navier.Semantics.DriftStepEvolution
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! A rising constant-diffusivity ramp from the actual finite-slab step. -/

namespace Navier.Semantics.DriftRisingRamp

open Set Filter Real MeasureTheory Erfc ErfcShape ErfcIntegrals DriftSlab DriftStepProfile
open FreeSurfaceModeFamily DriftPort
open scoped Topology Interval

set_option autoImplicit false

noncomputable section

private theorem nu_pos (p : Point) : 0 < kinematic p :=
  div_pos p.2.viscosity p.2.density

private def nativeDepth (p : Point) (y : ℝ) : ℝ := 1 - y / p.1.depth

private theorem native_mem (p : Point) {y : ℝ} (hy : y ∈ Icc 0 p.1.depth) :
    nativeDepth p y ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr ((div_le_one p.2.depth).2 hy.2),
    sub_le_self _ (div_nonneg hy.1 p.2.depth.le)⟩

private theorem native_interior (p : Point) {y : ℝ} (hy : y ∈ Ioo 0 p.1.depth) :
    nativeDepth p y ∈ Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr ((div_lt_one p.2.depth).2 hy.2),
    sub_lt_self _ (div_pos hy.1 p.2.depth)⟩

/-- Speed of the unit kinematic-flux step at physical depth from the surface. -/
def unitSpeed (p : Point) (t y : ℝ) : ℝ :=
  stepSpeed p (kinematic p)⁻¹ t (nativeDepth p y)

/-- Upward shear of the unit kinematic-flux step, so physical depth changes the sign. -/
def unitShear (p : Point) (t y : ℝ) : ℝ :=
  stepShear p (kinematic p)⁻¹ t (nativeDepth p y)

private def unitCurve (p : Point) (t y : ℝ) : ℝ :=
  stepCurve p (kinematic p)⁻¹ t (nativeDepth p y)

/-- Existing positive-age step speed is uniformly small at rest. -/
theorem unitSpeed_bounds (p : Point) {t y : ℝ} (time : 0 < t) (hy : y ∈ Icc 0 p.1.depth) :
    0 ≤ unitSpeed p t y ∧ unitSpeed p t y ≤ 2 * (kinematic p)⁻¹ * stepScale p t * rootPi := by
  have hs := native_mem p hy
  obtain ⟨lower, upper⟩ := stepSpeed_bounds (p := p) (inv_nonneg.mpr (nu_pos p).le) time hs
  refine ⟨lower, upper.trans ?_⟩
  rw [← ierfc_zero]
  exact mul_le_mul_of_nonneg_left (ierfc_antitone
    (mul_nonneg (stepHalf_pos p time).le (sub_nonneg.mpr hs.2)))
    (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (nu_pos p).le)) (Real.sqrt_nonneg _))

theorem tendsto_unitSpeed_rest (p : Point) {y : ℝ} (hy : y ∈ Icc 0 p.1.depth) :
    Tendsto (fun t => unitSpeed p t y) (𝓝[>] 0) (𝓝 0) := by
  have scale : Continuous (stepScale p) := by
    unfold stepScale
    fun_prop
  have upper : Tendsto (fun t => 2 * (kinematic p)⁻¹ * stepScale p t * rootPi) (𝓝[>] 0) (𝓝 0) := by
    have both := ((scale.continuousAt (x := (0 : ℝ))).tendsto.const_mul (2 * (kinematic p)⁻¹)).mul_const rootPi
    simpa only [stepScale, mul_zero, sqrt_zero, zero_mul] using both.mono_left nhdsWithin_le_nhds
  have positive : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact squeeze_zero' (positive.mono fun _ ht => (unitSpeed_bounds p ht hy).1)
    (positive.mono fun _ ht => (unitSpeed_bounds p ht hy).2) upper

theorem unitShear_bounds (p : Point) {t : ℝ} (time : 0 < t) (y : ℝ) :
    0 ≤ unitShear p t y ∧ unitShear p t y ≤ 2 * (kinematic p)⁻¹ := by
  have S : 0 ≤ (kinematic p)⁻¹ := inv_nonneg.mpr (nu_pos p).le
  have R := stepRatio_pos p time
  have hx := stepDepth_mem p t (nativeDepth p y)
  have upper := slabShape_le R hx.1
  have a := erfc_le_one (show 0 ≤ stepDepth p t (nativeDepth p y) / 2 by linarith [hx.1])
  have b := erfc_le_one (show 0 ≤ stepRatio p t - stepDepth p t (nativeDepth p y) / 2 by
    linarith [hx.2, R.le])
  unfold unitShear stepShear
  refine ⟨mul_nonneg S (slabShape_nonneg R hx.1), ?_⟩
  unfold ErfcShape.shape at upper
  have product := mul_le_mul_of_nonneg_left (show
    slabShape (stepRatio p t) (stepDepth p t (nativeDepth p y)) ≤ 2 by linarith) S
  rwa [mul_comm (kinematic p)⁻¹ 2] at product

private def curveBound (p : Point) (t : ℝ) : ℝ :=
  ((kinematic p)⁻¹ / (Real.sqrt (kinematic p) * Real.sqrt Real.pi)) * t ^ (-(1 / 2) : ℝ)

private theorem curveBound_integrable (p : Point) (t : ℝ) :
    IntervalIntegrable (curveBound p) volume 0 t :=
  (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul _

private theorem norm_unitCurve_le (p : Point) {t y : ℝ} (time : 0 < t)
    (hy : y ∈ Icc 0 p.1.depth) :
    ‖unitCurve p t y‖ ≤ curveBound p t := by
  have S : 0 ≤ (kinematic p)⁻¹ := inv_nonneg.mpr (nu_pos p).le
  have upper := abs_stepCurve_le (p := p) S time (native_mem p hy)
  have gaussian := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg (stepHalf p t * (1 - nativeDepth p y))))
  rw [Real.norm_eq_abs]
  have coefficient : 0 ≤ (kinematic p)⁻¹ / (stepScale p t * Real.sqrt Real.pi) :=
    div_nonneg S (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine upper.trans ((mul_le_of_le_one_right coefficient gaussian).trans_eq ?_)
  unfold curveBound stepScale
  rw [Real.rpow_neg time.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul (nu_pos p).le]
  field_simp [(Real.sqrt_pos.2 (nu_pos p)).ne', (Real.sqrt_pos.2 time).ne',
    (Real.sqrt_pos.2 Real.pi_pos).ne']

private theorem continuousOn_unitSpeed_age (p : Point) {y : ℝ} (hy : y ∈ Icc 0 p.1.depth) :
    ContinuousOn (fun t => unitSpeed p t y) (Ioi 0) :=
  fun _ ht => (hasDerivAt_stepSpeed_time p _ ht (native_mem p hy)).continuousAt.continuousWithinAt

private theorem continuousOn_unitShear_age (p : Point) (y : ℝ) :
    ContinuousOn (fun t => unitShear p t y) (Ioi 0) := by
  have scale : Continuous (stepScale p) := by
    unfold stepScale
    fun_prop
  let s := nativeDepth p y
  let R := stepRatio p
  let x := fun t : ℝ => stepDepth p t s
  intro t ht
  have positive : 0 < t := ht
  let J := Icc (t / 2) (2 * t)
  have tJ : J ∈ 𝓝 t := Icc_mem_nhds (by linarith : t / 2 < t) (by linarith : t < 2 * t)
  have timeJ {a : ℝ} (ha : a ∈ J) : 0 < a := (show 0 < t / 2 by positivity).trans_le ha.1
  have rCont : ContinuousOn R J :=
    continuousOn_const.div scale.continuousOn (fun a ha => (stepScale_pos p (timeJ ha)).ne')
  have xCont : ContinuousOn x J := rCont.mul continuousOn_const
  have r₀ : 0 < R (2 * t) := stepRatio_pos p (by positivity)
  have radius {a : ℝ} (ha : a ∈ J) : R (2 * t) ≤ R a := by
    exact div_le_div_of_nonneg_left p.2.depth.le (stepScale_pos p (timeJ ha))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ha.2 (nu_pos p).le))
  have uniform : TendstoUniformlyOn (fun (N : ℕ) a => slabImage (R a) (x a) N)
      (fun a => slabShape (R a) (x a)) atTop J := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε tolerance
    have edge : Tendsto (fun N : ℕ => 2 * erfc (N * R (2 * t))) atTop (𝓝 0) := by
      have limit := (tendsto_erfc.comp (tendsto_natCast_atTop_atTop.atTop_mul_const r₀)).const_mul 2
      simpa only [Function.comp_apply, mul_zero] using limit
    filter_upwards [edge.eventually (gt_mem_nhds tolerance)] with N small a ha
    have hx := stepDepth_mem p a s
    have rN := mul_le_mul_of_nonneg_left (radius ha) (by positivity : 0 ≤ (N : ℝ))
    have left := erfc_antitone (rN.trans (show (N : ℝ) * R a ≤ (N + 1) * R a - x a / 2 by
      nlinarith [hx.2, (stepRatio_pos p (timeJ ha)).le]))
    have right := erfc_antitone (rN.trans (show (N : ℝ) * R a ≤ N * R a + x a / 2 by linarith [hx.1]))
    have dropped := erfc_nonneg ((N + 1) * R a + x a / 2)
    have rem := slabShape_remainder (stepRatio_pos p (timeJ ha)) hx.1 N
    unfold imageBracket at rem
    rw [Real.dist_eq]
    linarith
  have images (N : ℕ) : ContinuousOn (fun a => slabImage (R a) (x a) N) J := by
    unfold slabImage
    have := continuous_erfc
    fun_prop
  exact (((uniform.continuousOn (Frequently.of_forall images)).const_mul _).continuousAt tJ).continuousWithinAt

private theorem unitSpeed_ae (p : Point) {y t : ℝ} (hy : y ∈ Icc 0 p.1.depth) :
    AEStronglyMeasurable (fun a => unitSpeed p a y) (volume.restrict (Ioc 0 t)) :=
  ((continuousOn_unitSpeed_age p hy).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc

private theorem unitShear_ae (p : Point) (y t : ℝ) :
    AEStronglyMeasurable (fun a => unitShear p a y) (volume.restrict (Ioc 0 t)) :=
  ((continuousOn_unitShear_age p y).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc

private theorem unitCurve_ae (p : Point) {y t : ℝ} (hy : y ∈ Icc 0 p.1.depth) :
    AEStronglyMeasurable (fun a => unitCurve p a y) (volume.restrict (Ioc 0 t)) := by
  have measurable := (measurable_deriv (fun a => unitSpeed p a y)).const_mul (kinematic p)⁻¹
  refine measurable.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := t))] with a ha
  unfold unitSpeed unitCurve
  rw [(hasDerivAt_stepSpeed_time p _ ha.1 (native_mem p hy)).deriv]
  exact inv_mul_cancel_left₀ (nu_pos p).ne' _

/-- The step speed is integrable in age up to and including the initial endpoint. -/
theorem unitSpeed_integrable (p : Point) {t y : ℝ} (time : 0 ≤ t)
    (hy : y ∈ Icc 0 p.1.depth) :
    IntervalIntegrable (fun a => unitSpeed p a y) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le time]
  have constant : IntegrableOn (fun _ : ℝ => 2 * (kinematic p)⁻¹ * stepScale p t * rootPi)
      (Ioc 0 t) volume := integrableOn_const (by simp)
  refine constant.mono' (unitSpeed_ae p hy) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := t))] with a ha
  obtain ⟨positive, upper⟩ := unitSpeed_bounds p ha.1 hy
  rw [Real.norm_eq_abs, abs_of_nonneg positive]
  have scale := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ha.2 (nu_pos p).le)
  have prefactor := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (inv_nonneg.mpr (nu_pos p).le)
  exact upper.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left scale prefactor)
    (inv_nonneg.mpr (Real.sqrt_nonneg _)))

/-- The step shear is integrable in age even at the initially incompatible surface. -/
theorem unitShear_integrable (p : Point) {t : ℝ} (time : 0 ≤ t) (y : ℝ) :
    IntervalIntegrable (fun a => unitShear p a y) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le time]
  have constant : IntegrableOn (fun _ : ℝ => 2 * (kinematic p)⁻¹) (Ioc 0 t) volume :=
    integrableOn_const (by simp)
  refine constant.mono' (unitShear_ae p y t) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := t))] with a ha
  obtain ⟨positive, upper⟩ := unitShear_bounds p ha.1 y
  simpa only [Real.norm_eq_abs, abs_of_nonneg positive] using upper

private theorem unitCurve_integrable (p : Point) {t y : ℝ} (time : 0 ≤ t)
    (hy : y ∈ Icc 0 p.1.depth) :
    IntervalIntegrable (fun a => unitCurve p a y) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le time]
  have bound := (intervalIntegrable_iff_integrableOn_Ioc_of_le time).1 (curveBound_integrable p t)
  refine bound.mono' (unitCurve_ae p hy) ?_
  exact (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ha => norm_unitCurve_le p ha.1 hy

/-- Integration in age begins at the actual rest limit, even at the surface. -/
theorem unitSpeed_eq_integral_curve (p : Point) {t y : ℝ} (time : 0 < t)
    (hy : y ∈ Icc 0 p.1.depth) :
    kinematic p * (∫ a in 0..t, unitCurve p a y) = unitSpeed p t y := by
  rw [← intervalIntegral.integral_const_mul]
  have right := (hasDerivAt_stepSpeed_time p (kinematic p)⁻¹ time (native_mem p hy)).continuousAt.tendsto
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto time
    (fun a ha => hasDerivAt_stepSpeed_time p (kinematic p)⁻¹ ha.1 (native_mem p hy))
    ((unitCurve_integrable p time.le hy).const_mul (kinematic p))
    (tendsto_unitSpeed_rest p hy)
    (right.mono_left nhdsWithin_le_nhds)
  simpa only [sub_zero, unitSpeed, unitCurve] using eq

/-- Ramp speed for kinematic-flux rate `q t = a * t`. -/
def speed (p : Point) (a t y : ℝ) : ℝ :=
  a * ∫ r in 0..t, unitSpeed p r y

/-- Upward ramp shear, defined by integration of the actual unit-flux step shear. -/
def shear (p : Point) (a t y : ℝ) : ℝ :=
  a * ∫ r in 0..t, unitShear p r y

@[simp] theorem speed_rest (p : Point) (a y : ℝ) : speed p a 0 y = 0 := by simp [speed]

@[simp] theorem shear_rest (p : Point) (a y : ℝ) : shear p a 0 y = 0 := by simp [shear]

theorem hasDerivAt_speed_time (p : Point) (a : ℝ) {t y : ℝ}
    (time : 0 < t) (hy : y ∈ Icc 0 p.1.depth) :
    HasDerivAt (fun b => speed p a b y) (a * unitSpeed p t y) t := by
  have c := continuousOn_unitSpeed_age p hy
  exact (intervalIntegral.integral_hasDerivAt_right (unitSpeed_integrable p time.le hy)
    (c.stronglyMeasurableAtFilter isOpen_Ioi t time)
    (c.continuousAt (Ioi_mem_nhds time))).const_mul a

theorem hasDerivAt_shear_time (p : Point) (a : ℝ) {t : ℝ} (time : 0 < t) (y : ℝ) :
    HasDerivAt (fun b => shear p a b y) (a * unitShear p t y) t := by
  have c := continuousOn_unitShear_age p y
  exact (intervalIntegral.integral_hasDerivAt_right (unitShear_integrable p time.le y)
    (c.stronglyMeasurableAtFilter isOpen_Ioi t time)
    (c.continuousAt (Ioi_mem_nhds time))).const_mul a

private theorem hasDerivAt_nativeDepth (p : Point) (y : ℝ) :
    HasDerivAt (nativeDepth p) (-(1 / p.1.depth)) y :=
  ((hasDerivAt_id' y).div_const p.1.depth).const_sub 1

private theorem hasDerivAt_unitSpeed_depth (p : Point) (t y : ℝ) :
    HasDerivAt (unitSpeed p t) (-unitShear p t y) y := by
  have d := (hasDerivAt_stepSpeed p (kinematic p)⁻¹ t (nativeDepth p y)).comp y (hasDerivAt_nativeDepth p y)
  exact d.congr_deriv (by unfold unitShear; field_simp [p.2.depth.ne'])

private theorem hasDerivAt_unitShear_depth (p : Point) {t y : ℝ} (time : 0 < t)
    (hy : y ∈ Ioo 0 p.1.depth) : HasDerivAt (unitShear p t) (-unitCurve p t y) y := by
  have d := (hasDerivAt_stepShear p (kinematic p)⁻¹ time (native_interior p hy)).comp y (hasDerivAt_nativeDepth p y)
  exact d.congr_deriv (by unfold unitCurve; field_simp [p.2.depth.ne'])

/-- Interchanging depth differentiation and age integration, using the bounded step shear. -/
theorem hasDerivAt_speed_depth (p : Point) (a : ℝ) {t y : ℝ} (time : 0 < t)
    (hy : y ∈ Ioo 0 p.1.depth) : HasDerivAt (speed p a t) (-shear p a t y) y := by
  have hood : Ioo (0 : ℝ) p.1.depth ∈ 𝓝 y := Ioo_mem_nhds hy.1 hy.2
  have meas : ∀ᶠ z in 𝓝 y, AEStronglyMeasurable (fun r => unitSpeed p r z) (volume.restrict (Ioc 0 t)) :=
    (show ∀ᶠ z in 𝓝 y, z ∈ Ioo (0 : ℝ) p.1.depth from hood).mono fun _ hz =>
      unitSpeed_ae p (Ioo_subset_Icc_self hz)
  have derived := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun z r => unitSpeed p r z) (F' := fun z r => -unitShear p r z)
    (bound := fun _ => 2 * (kinematic p)⁻¹) (a := 0) (b := t) hood
    (uIoc_of_le time.le ▸ meas) (unitSpeed_integrable p time.le (Ioo_subset_Icc_self hy))
    (uIoc_of_le time.le ▸ (unitShear_ae p y t).neg)
    (Eventually.of_forall fun r hr z _ => by
      rw [uIoc_of_le time.le] at hr
      obtain ⟨nonnegative, upper⟩ := unitShear_bounds p hr.1 z
      simpa only [norm_neg, Real.norm_eq_abs, abs_of_nonneg nonnegative] using upper)
    intervalIntegrable_const
    (Eventually.of_forall fun r _ z _ => hasDerivAt_unitSpeed_depth p r z)
  have d := derived.2.const_mul a
  change HasDerivAt (fun z => a * ∫ r in 0..t, unitSpeed p r z)
    (a * ∫ r in 0..t, -unitShear p r y) y at d
  unfold speed shear
  rw [intervalIntegral.integral_neg, mul_neg] at d
  exact d

/-- The integrable inverse square-root age bound allows the second depth derivative. -/
theorem hasDerivAt_negShear_depth (p : Point) (a : ℝ) {t y : ℝ} (time : 0 < t)
    (hy : y ∈ Ioo 0 p.1.depth) :
    HasDerivAt (fun z => -shear p a t z) (a * unitSpeed p t y / kinematic p) y := by
  have hood : Ioo (0 : ℝ) p.1.depth ∈ 𝓝 y := Ioo_mem_nhds hy.1 hy.2
  have derived := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun z r => -unitShear p r z) (F' := fun z r => unitCurve p r z)
    (bound := curveBound p) (a := 0) (b := t) hood
    (Eventually.of_forall fun z => uIoc_of_le time.le ▸ (unitShear_ae p z t).neg)
    (unitShear_integrable p time.le y).neg
    (uIoc_of_le time.le ▸ unitCurve_ae p (Ioo_subset_Icc_self hy))
    (Eventually.of_forall fun r hr z hz => by
      rw [uIoc_of_le time.le] at hr
      exact norm_unitCurve_le p hr.1 (Ioo_subset_Icc_self hz))
    (curveBound_integrable p t)
    (Eventually.of_forall fun r hr z hz => by
      rw [uIoc_of_le time.le] at hr
      exact ((hasDerivAt_unitShear_depth p hr.1 hz).neg).congr_deriv (neg_neg _))
  have same := unitSpeed_eq_integral_curve p time (Ioo_subset_Icc_self hy)
  refine (show HasDerivAt (fun z => -shear p a t z)
      (a * ∫ r in 0..t, unitCurve p r y) y from by
    have d := derived.2.const_mul a
    change HasDerivAt (fun z => a * ∫ r in 0..t, -unitShear p r z)
      (a * ∫ r in 0..t, unitCurve p r y) y at d
    dsimp only [shear]
    simpa only [intervalIntegral.integral_neg, mul_neg] using d).congr_deriv ?_
  apply (eq_div_iff (nu_pos p).ne').2
  rw [← same]
  ring

/-- The actual ramp solves the constant-kinematic-viscosity heat equation in physical depth. -/
theorem speed_heat (p : Point) (a : ℝ) {t y : ℝ} (time : 0 < t) (hy : y ∈ Ioo 0 p.1.depth) :
    HasDerivAt (fun b => speed p a b y) (kinematic p * (a * unitSpeed p t y / kinematic p)) t ∧
      HasDerivAt (fun z => -shear p a t z) (a * unitSpeed p t y / kinematic p) y := by
  refine ⟨(hasDerivAt_speed_time p a time (Ioo_subset_Icc_self hy)).congr_deriv ?_,
    hasDerivAt_negShear_depth p a time hy⟩
  field_simp [(nu_pos p).ne']

/-- The exact surface flux and no-slip bed value of the ramp. -/
theorem surface_shear (p : Point) (a : ℝ) {t : ℝ} (time : 0 ≤ t) :
    shear p a t 0 = a * t / kinematic p := by
  have same : EqOn (fun r => unitShear p r 0) (fun _ => (kinematic p)⁻¹) (Ι (0 : ℝ) t) := by
    rw [uIoc_of_le time]
    intro r hr
    change stepShear p (kinematic p)⁻¹ r (nativeDepth p 0) = (kinematic p)⁻¹
    rw [show nativeDepth p 0 = 1 by simp [nativeDepth], stepShear_surface p _ hr.1]
  unfold shear
  rw [intervalIntegral.integral_congr_ae_restrict ((ae_restrict_mem measurableSet_uIoc).mono same),
    intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, div_eq_mul_inv, mul_assoc]

@[simp] theorem speed_bed (p : Point) (a t : ℝ) : speed p a t p.1.depth = 0 := by
  simp [speed, unitSpeed, nativeDepth, p.2.depth.ne', stepSpeed]

end

end Navier.Semantics.DriftRisingRamp

/-- info: 'Navier.Semantics.DriftRisingRamp.unitSpeed_eq_integral_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.unitSpeed_eq_integral_curve

/-- info: 'Navier.Semantics.DriftRisingRamp.hasDerivAt_speed_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.hasDerivAt_speed_time

/-- info: 'Navier.Semantics.DriftRisingRamp.hasDerivAt_shear_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.hasDerivAt_shear_time

/-- info: 'Navier.Semantics.DriftRisingRamp.hasDerivAt_speed_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.hasDerivAt_speed_depth

/-- info: 'Navier.Semantics.DriftRisingRamp.speed_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.speed_heat

/-- info: 'Navier.Semantics.DriftRisingRamp.surface_shear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.surface_shear

/-- info: 'Navier.Semantics.DriftRisingRamp.unitSpeed_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.unitSpeed_integrable

/-- info: 'Navier.Semantics.DriftRisingRamp.unitShear_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.unitShear_integrable
