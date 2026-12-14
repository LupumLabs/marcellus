import Navier.Semantics.DriftAffineImpulseMixture
import Navier.Semantics.DriftRisingRampStage
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The actual rising slab ramp as a finite positive age mixture. -/

namespace Navier.Semantics.DriftRisingRamp

open Set MeasureTheory Filter FreeSurfaceModeFamily DriftPort DriftStepProfile
open DriftAffineImpulseMixture
open scoped ENNReal Topology

set_option autoImplicit false

noncomputable section

/-- The pushforward of the nonnegative ramp flux to age since injection. -/
def ageMeasure (a t : ℝ) : Measure ℝ :=
  (depthMeasure t).withDensity (fun r => ENNReal.ofReal (a * (t - r)))

private theorem continuous_ageRate (a t : ℝ) : Continuous (fun r : ℝ => a * (t - r)) := by
  fun_prop

instance (a t : ℝ) : IsFiniteMeasure (ageMeasure a t) := by
  have rate : IntegrableOn (fun r => a * (t - r)) (Icc 0 t) volume :=
    (continuous_ageRate a t).integrableOn_Icc
  exact isFiniteMeasure_withDensity_ofReal (rate.mono_set Ioc_subset_Icc_self).2

theorem ageMeasure_ae_mem (a t : ℝ) : ∀ᵐ r ∂ageMeasure a t, r ∈ Ioc 0 t :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (μ := volume) measurableSet_Ioc)

private theorem integral_ageMeasure {a t : ℝ} (slope : 0 ≤ a) (time : 0 ≤ t) (f : ℝ → ℝ) :
    (∫ r, f r ∂ageMeasure a t) = ∫ r in 0..t, (a * (t - r)) * f r := by
  have rates : Measurable (fun r => ENNReal.ofReal (a * (t - r))) :=
    (continuous_ageRate a t).measurable.ennreal_ofReal
  rw [ageMeasure, integral_withDensity_eq_integral_toReal_smul rates
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f, intervalIntegral.integral_of_le time]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := t))] with r hr
  rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg slope (sub_nonneg.mpr hr.2))]

/-- The age measure has exactly the impulse of the original ramp. -/
theorem ageMeasure_mass {a t : ℝ} (slope : 0 ≤ a) (time : 0 ≤ t) :
    (ageMeasure a t).real univ = impulse a t := by
  calc
    _ = ∫ r, (1 : ℝ) ∂ageMeasure a t := by rw [integral_const, smul_eq_mul, mul_one]
    _ = ∫ r in 0..t, a * (t - r) := by rw [integral_ageMeasure slope time]; simp only [mul_one]
    _ = _ := by
      have reverseAge := intervalIntegral.integral_comp_sub_left (fun r : ℝ => a * r) t (a := 0) (b := t)
      simp only [sub_self, sub_zero] at reverseAge
      rw [reverseAge, intervalIntegral.integral_const_mul, integral_id]
      simp only [impulse, zero_pow two_ne_zero, sub_zero]
      ring

theorem speed_eq_ageMeasure (p : Point) {a t y : ℝ} (slope : 0 ≤ a) (time : 0 ≤ t)
    (depth : y ∈ Icc 0 p.1.depth) :
    speed p a t y = ∫ r, impulseColumn p r y ∂ageMeasure a t := by
  rw [integral_ageMeasure slope time]
  exact speed_eq_impulse_integral p a time depth

private theorem speed_eq_ageMeasure_ae (p : Point) {a t : ℝ} (slope : 0 ≤ a) (time : 0 ≤ t) :
    speed p a t =ᵐ[depthMeasure p.1.depth] fun y => ∫ r, impulseColumn p r y ∂ageMeasure a t := by
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_Ioc (a := (0 : ℝ)) (b := p.1.depth))] with y hy
  exact speed_eq_ageMeasure p slope time (Ioc_subset_Icc_self hy)

private theorem aestronglyMeasurable_columns (p : Point) (a t : ℝ) :
    AEStronglyMeasurable (Function.uncurry (impulseColumn p))
      ((ageMeasure a t).prod (depthMeasure p.1.depth)) := by
  let A (r : ℝ) := kinematic p * ((kinematic p)⁻¹ / (stepScale p r * Real.sqrt Real.pi))
  let approximant (n : ℕ) (z : ℝ × ℝ) :=
    A z.1 * curveImage (stepRatio p z.1) (stepDepth p z.1 (1 - z.2 / p.1.depth)) n
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := approximant) ?_ ?_
  · intro n
    have measurable : Measurable (approximant n) := by
      unfold approximant A stepDepth stepRatio stepScale curveImage clamp
      fun_prop
    exact measurable.aestronglyMeasurable
  · filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ageMeasure a t)
      (ν := depthMeasure p.1.depth)).ae (ageMeasure_ae_mem a t)] with z hz
    have inside := stepDepth_mem p z.1 (1 - z.2 / p.1.depth)
    have convergence := (slabCurve_tendstoUniformlyOn (stepRatio_pos p hz.1)).tendsto_at inside
    simpa only [approximant, A, impulseColumn, stepCurve, Function.uncurry, mul_assoc]
      using convergence.const_mul (A z.1)

private def columnMajorant (p : Point) (r : ℝ) : ℝ :=
  (Real.sqrt (kinematic p) * Real.sqrt Real.pi)⁻¹ * r ^ (-(1 / 2) : ℝ)

private theorem norm_impulseColumn_le (p : Point) {r y : ℝ} (age : 0 < r) (hy : y ∈ Icc 0 p.1.depth) :
    ‖impulseColumn p r y‖ ≤ columnMajorant p r := by
  let ν := kinematic p
  have ν₀ : 0 < ν := div_pos p.2.viscosity p.2.density
  have z : 1 - y / p.1.depth ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one p.2.depth).mpr hy.2),
      sub_le_self _ (div_nonneg hy.1 p.2.depth.le)⟩
  have divisor := mul_pos (stepScale_pos p age) (Real.sqrt_pos.2 Real.pi_pos)
  have normBound := abs_stepCurve_le (p := p) (inv_nonneg.mpr ν₀.le) age z
  have dropExp := mul_le_of_le_one_right (div_nonneg (inv_nonneg.mpr ν₀.le) divisor.le)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg (stepHalf p r * (1 - (1 - y / p.1.depth))))))
  rw [Real.norm_eq_abs, impulseColumn, abs_mul, abs_of_pos ν₀]
  refine (mul_le_mul_of_nonneg_left (normBound.trans dropExp) ν₀.le).trans_eq ?_
  rw [columnMajorant, Real.rpow_neg age.le, ← Real.sqrt_eq_rpow]
  change ν * (ν⁻¹ / (Real.sqrt (ν * r) * Real.sqrt Real.pi)) =
    (Real.sqrt ν * Real.sqrt Real.pi)⁻¹ * (Real.sqrt r)⁻¹
  rw [Real.sqrt_mul ν₀.le]
  field_simp [ν₀.ne', (Real.sqrt_pos.2 ν₀).ne', (Real.sqrt_pos.2 age).ne', (Real.sqrt_pos.2 Real.pi_pos).ne']

private theorem integrable_columnMajorant (p : Point) {a t : ℝ} (slope : 0 ≤ a) :
    Integrable (columnMajorant p) (ageMeasure a t) := by
  have ageDom : ageMeasure a t ≤ ENNReal.ofReal (a * t) • depthMeasure t := by
    rw [ageMeasure, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := t))] with r hr
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sub_le_self t hr.1.le) slope)
  have integrable : IntervalIntegrable (columnMajorant p) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul _
  exact (integrable.1.smul_measure ENNReal.ofReal_ne_top).mono_measure ageDom

/-- The image columns are jointly integrable under the actual impulse and depth measures. -/
theorem integrable_impulseColumns (p : Point) {a t : ℝ} (slope : 0 ≤ a) :
    Integrable (Function.uncurry (impulseColumn p)) ((ageMeasure a t).prod (depthMeasure p.1.depth)) := by
  refine ((integrable_columnMajorant p slope).comp_fst (depthMeasure p.1.depth)).mono'
    (aestronglyMeasurable_columns p a t) ?_
  have age := (Measure.quasiMeasurePreserving_fst (μ := ageMeasure a t)
    (ν := depthMeasure p.1.depth)).ae (ageMeasure_ae_mem a t)
  have depth := (Measure.quasiMeasurePreserving_snd (μ := ageMeasure a t)
    (ν := depthMeasure p.1.depth)).ae (ae_restrict_mem (μ := volume) measurableSet_Ioc)
  filter_upwards [age, depth] with z hr hy
  exact norm_impulseColumn_le p hr.1 (Ioc_subset_Icc_self hy)

private theorem weighted_memLp {h : ℝ} {f : ℝ → ℝ} (cf : ContinuousOn f (Icc 0 h)) :
    MemLp (weighted f) 2 (depthMeasure h) := by
  have cw : ContinuousOn (weighted f) (Icc 0 h) := Real.continuous_sqrt.continuousOn.mul cf
  have i : Integrable (weighted f) (depthMeasure h) :=
    (cw.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  exact (memLp_two_iff_integrable_sq i.aestronglyMeasurable).mpr
    (((cw.pow 2).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)

/-- A fixed-age physical image column has a finite weighted second moment. -/
theorem impulseColumn_memLp (p : Point) (r : ℝ) :
    MemLp (weighted (impulseColumn p r)) 2 (depthMeasure p.1.depth) := by
  have depth : Continuous (fun y : ℝ => 1 - y / p.1.depth) := by fun_prop
  have continuous : Continuous (impulseColumn p r) :=
    ((continuous_stepCurve p (kinematic p)⁻¹ r).comp depth).const_mul (kinematic p)
  exact weighted_memLp continuous.continuousOn

private theorem speed_memLp (p : Point) (a : ℝ) {t : ℝ} (time : 0 ≤ t) :
    MemLp (weighted (speed p a t)) 2 (depthMeasure p.1.depth) := by
  have slice : Continuous (fun y : ℝ => (t, y)) := continuous_const.prodMk continuous_id
  have sub : MapsTo (fun y : ℝ => (t, y)) (Icc 0 p.1.depth) (Icc 0 t ×ˢ Icc 0 p.1.depth) :=
    fun _ hy => ⟨⟨time, le_rfl⟩, hy⟩
  apply weighted_memLp
  exact ContinuousOn.comp (g := fun z : ℝ × ℝ => speed p a z.1 z.2)
    (f := fun y : ℝ => (t, y)) (continuousOn_speed p a time) slice.continuousOn sub

/-- The surviving mass is that of the same original ramp and impulse measure. -/
theorem surviving_eq_ageMeasure (p : Point) {a t : ℝ} (slope : 0 ≤ a) (time : 0 ≤ t) :
    (∫ y in 0..p.1.depth, speed p a t y) =
      ∫ r, (∫ y in 0..p.1.depth, impulseColumn p r y) ∂ageMeasure a t :=
  surviving_eq_integral p.2.depth.le (integrable_impulseColumns p (t := t) slope)
    (speed_eq_ageMeasure_ae p slope time)

/-- An affine bound on the matched impulse columns bounds the physical ramp moment. -/
theorem profileMoment_le_affine_of_impulseColumns (p : Point) {a t c d : ℝ}
    (slope : 0 ≤ a) (time : 0 ≤ t)
    (affine : ∀ r ∈ Ioc 0 t, Real.sqrt (DriftShearBound.profileMoment p.1.depth (impulseColumn p r)) ≤
      c + d * ∫ y in 0..p.1.depth, impulseColumn p r y) :
    DriftShearBound.profileMoment p.1.depth (speed p a t) ≤
      (c * impulse a t + d * (∫ y in 0..p.1.depth, speed p a t y)) ^ 2 := by
  have bound := profileMoment_le_affine p.2.depth.le
    (integrable_impulseColumns p (t := t) slope) (speed_eq_ageMeasure_ae p slope time)
    (speed_memLp p a time) (Eventually.of_forall (impulseColumn_memLp p))
    ((ageMeasure_ae_mem a t).mono affine)
  rwa [ageMeasure_mass slope time] at bound

end

end Navier.Semantics.DriftRisingRamp

/-- info: 'Navier.Semantics.DriftRisingRamp.ageMeasure_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.ageMeasure_mass

/-- info: 'Navier.Semantics.DriftRisingRamp.speed_eq_ageMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.speed_eq_ageMeasure

/-- info: 'Navier.Semantics.DriftRisingRamp.integrable_impulseColumns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.integrable_impulseColumns

/-- info: 'Navier.Semantics.DriftRisingRamp.impulseColumn_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.impulseColumn_memLp

/-- info: 'Navier.Semantics.DriftRisingRamp.surviving_eq_ageMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.surviving_eq_ageMeasure

/-- info: 'Navier.Semantics.DriftRisingRamp.profileMoment_le_affine_of_impulseColumns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.profileMoment_le_affine_of_impulseColumns
