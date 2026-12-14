import Navier.Semantics.DriftTailPhysical
import Navier.Semantics.DriftRisingRamp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! The terminal physical moment of a positive boundary impulse mixture. -/

namespace Navier.Semantics.DriftAffineImpulseMixture

open Set MeasureTheory Filter
open scoped ENNReal

set_option autoImplicit false

noncomputable section

abbrev depthMeasure (h : ℝ) : Measure ℝ := volume.restrict (Ioc 0 h)

def weighted (U : ℝ → ℝ) (y : ℝ) : ℝ := Real.sqrt y * U y

private theorem moment_eq_sq_integral {h : ℝ} (depth : 0 ≤ h) (U : ℝ → ℝ) :
    DriftShearBound.profileMoment h U = ∫ y, weighted U y ^ 2 ∂depthMeasure h := by
  rw [DriftShearBound.profileMoment, intervalIntegral.integral_of_le depth]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := h))]
    with y hy
  rw [weighted, mul_pow, Real.sq_sqrt hy.1.le]

private theorem integral_norm_mul_le {ν : Measure ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    (∫ y, ‖f y * g y‖ ∂ν) ≤
      Real.sqrt (∫ y, f y ^ 2 ∂ν) * Real.sqrt (∫ y, g y ^ 2 ∂ν) := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using hf)
    (by simpa only [ENNReal.ofReal_ofNat] using hg)
  simpa only [norm_mul, Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs] using h

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
variable {h : ℝ} {K : α → ℝ → ℝ} {U : ℝ → ℝ}

/-- The surviving mass integrates the column survivals against the original impulse measure. -/
theorem surviving_eq_integral (depth : 0 ≤ h)
    (columns : Integrable (Function.uncurry K) (μ.prod (depthMeasure h)))
    (profile : U =ᵐ[depthMeasure h] fun y => ∫ i, K i y ∂μ) :
    (∫ y in 0..h, U y) = ∫ i, (∫ y in 0..h, K i y) ∂μ := by
  simp only [intervalIntegral.integral_of_le depth]
  exact (integral_congr_ae profile).trans (integral_integral_swap columns.swap)

omit [IsFiniteMeasure μ] in
private theorem survival_integrable (depth : 0 ≤ h)
    (columns : Integrable (Function.uncurry K) (μ.prod (depthMeasure h))) :
    Integrable (fun i => ∫ y in 0..h, K i y) μ := by
  simp only [intervalIntegral.integral_of_le depth]
  exact columns.integral_prod_left

/-- Weighted duality bounds the moment by a support line of the impulse-column norms.
The measure is the unnormalized injected impulse, including when it has zero mass. -/
theorem profileMoment_le_affine (depth : 0 ≤ h) {c d : ℝ}
    (columns : Integrable (Function.uncurry K) (μ.prod (depthMeasure h)))
    (profile : U =ᵐ[depthMeasure h] fun y => ∫ i, K i y ∂μ)
    (profile₂ : MemLp (weighted U) 2 (depthMeasure h))
    (columns₂ : ∀ᵐ i ∂μ, MemLp (weighted (K i)) 2 (depthMeasure h))
    (affine : ∀ᵐ i ∂μ, Real.sqrt (DriftShearBound.profileMoment h (K i)) ≤
      c + d * ∫ y in 0..h, K i y) :
    DriftShearBound.profileMoment h U ≤
      (c * μ.real univ + d * (∫ y in 0..h, U y)) ^ 2 := by
  let ν := depthMeasure h
  let B (i : α) := c + d * ∫ y in 0..h, K i y
  let G (i : α) (y : ℝ) := weighted U y * weighted (K i) y
  let m := DriftShearBound.profileMoment h U
  have mEq : m = ∫ y, weighted U y ^ 2 ∂ν := moment_eq_sq_integral depth U
  have m₀ : 0 ≤ m := mEq ▸ integral_nonneg (fun _ => sq_nonneg _)
  have iB : Integrable B μ := (integrable_const c).add ((survival_integrable depth columns).const_mul d)
  have H (i : α) (hi : MemLp (weighted (K i)) 2 ν) :
      (∫ y, ‖G i y‖ ∂ν) ≤ Real.sqrt m * Real.sqrt (DriftShearBound.profileMoment h (K i)) := by
    rw [mEq, moment_eq_sq_integral depth (K i)]
    exact integral_norm_mul_le profile₂ hi
  have bound : ∀ᵐ i ∂μ, (∫ y, ‖G i y‖ ∂ν) ≤ Real.sqrt m * B i := by
    filter_upwards [columns₂, affine] with i hi hai
    exact (H i hi).trans (mul_le_mul_of_nonneg_left hai (Real.sqrt_nonneg _))
  have measG : AEStronglyMeasurable (Function.uncurry G) (μ.prod ν) := by
    have root : AEStronglyMeasurable (fun y : ℝ => Real.sqrt y) ν :=
      Real.continuous_sqrt.aestronglyMeasurable
    exact profile₂.1.comp_snd.mul (root.comp_snd.mul columns.aestronglyMeasurable)
  have iG : Integrable (Function.uncurry G) (μ.prod ν) := by
    apply (integrable_prod_iff measG).2
    refine ⟨columns₂.mono fun i hi => profile₂.integrable_mul hi, ?_⟩
    refine (iB.const_mul (Real.sqrt m)).mono
      measG.norm.integral_prod_right' ?_
    filter_upwards [bound] with i hi
    change ‖∫ y, ‖G i y‖ ∂ν‖ ≤ ‖Real.sqrt m * B i‖
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hi.trans (le_abs_self _)
  have inner : ∀ᵐ y ∂ν, weighted U y ^ 2 = ∫ i, G i y ∂μ := by
    filter_upwards [profile] with y hy
    simp only [G, weighted, ← mul_assoc, integral_const_mul, ← hy]
    ring
  have upper : (∫ i, ∫ y, G i y ∂ν ∂μ) ≤ Real.sqrt m * ∫ i, B i ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae iG.integral_prod_left (iB.const_mul _)
    filter_upwards [bound] with i hi
    exact (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans hi)
  have mass : (∫ i, B i ∂μ) = c * μ.real univ + d * (∫ y in 0..h, U y) := by
    rw [surviving_eq_integral depth columns profile]
    simp only [B, integral_add (integrable_const c) ((survival_integrable depth columns).const_mul d),
      integral_const, smul_eq_mul, mul_comm (μ.real univ) c, integral_const_mul]
  have le : m ≤ Real.sqrt m * (∫ i, B i ∂μ) := calc
    m = ∫ y, weighted U y ^ 2 ∂ν := mEq
    _ = ∫ y, ∫ i, G i y ∂μ ∂ν := integral_congr_ae inner
    _ = ∫ i, ∫ y, G i y ∂ν ∂μ := integral_integral_swap iG.swap
    _ ≤ _ := upper
  rw [← mass]
  change m ≤ (∫ i, B i ∂μ) ^ 2
  rcases m₀.eq_or_lt with mZero | mPos
  · rw [← mZero]
    exact sq_nonneg _
  have rootPos := Real.sqrt_pos.2 mPos
  have rootLe : Real.sqrt m ≤ ∫ i, B i ∂μ := by
    apply le_of_mul_le_mul_left _ rootPos
    simpa only [← pow_two, Real.sq_sqrt m₀] using le
  exact (Real.sq_sqrt m₀).symm.trans_le (pow_le_pow_left₀ rootPos.le rootLe 2)

/-- With zero injected impulse, the represented profile has zero surviving mass and moment. -/
theorem surviving_moment_eq_zero (depth : 0 ≤ h) (mass : μ.real univ = 0)
    (profile : U =ᵐ[depthMeasure h] fun y => ∫ i, K i y ∂μ) :
    (∫ y in 0..h, U y) = 0 ∧ DriftShearBound.profileMoment h U = 0 := by
  have zero : μ = 0 := Measure.measure_univ_eq_zero.mp
    ((measureReal_eq_zero_iff (μ := μ) (s := univ) (by finiteness)).mp mass)
  have profileZero : U =ᵐ[depthMeasure h] fun _ => 0 := by simpa only [zero, integral_zero_measure] using profile
  constructor
  · rw [intervalIntegral.integral_of_le depth, integral_congr_ae profileZero, integral_zero]
  · rw [moment_eq_sq_integral depth U]
    have integrand : (fun y => weighted U y ^ 2) =ᵐ[depthMeasure h] fun _ => 0 := by
      filter_upwards [profileZero] with y hy
      simp [weighted, hy]
    rw [integral_congr_ae integrand, integral_zero]

/-- Unit-depth impulse columns expressed in physical depth. -/
def physicalColumn (h : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ := g (y / h) / h

theorem physicalColumn_surviving {h : ℝ} (depth : 0 < h) (g : ℝ → ℝ) :
    (∫ y in 0..h, physicalColumn h g y) = ∫ x in (0 : ℝ)..1, g x := by
  have scaled := intervalIntegral.smul_integral_comp_mul_left (physicalColumn h g) h
    (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at scaled
  rw [← scaled, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  have e : h * y / h = y := by field_simp [depth.ne']
  change h * (g (h * y / h) / h) = g y
  rw [e]
  field_simp [depth.ne']

theorem physicalColumn_moment {h : ℝ} (depth : 0 < h) (g : ℝ → ℝ) :
    DriftShearBound.profileMoment h (physicalColumn h g) = DriftShearBound.profileMoment 1 g := by
  rw [DriftDepthMonotone.profileMoment_eq_unit _ (Q := 1) zero_lt_one, one_pow, one_mul]
  congr 1
  funext x
  have e : h * x / h = x := by field_simp [depth.ne']
  rw [DriftDepthMonotone.unitSpeed, physicalColumn, e, div_one]
  field_simp [depth.ne']

end

end Navier.Semantics.DriftAffineImpulseMixture

namespace Navier.Semantics.DriftRisingRamp

open Set Filter MeasureTheory FreeSurfaceModeFamily DriftPort DriftStepProfile
open scoped Topology

noncomputable section

/-- The physical impulse column obtained by differentiating the unit step in age. -/
def impulseColumn (p : Point) (r y : ℝ) : ℝ :=
  kinematic p * stepCurve p (kinematic p)⁻¹ r (1 - y / p.1.depth)

private theorem impulseColumn_integrable (p : Point) {t y : ℝ} (time : 0 ≤ t)
    (hy : y ∈ Icc 0 p.1.depth) :
    IntervalIntegrable (fun r => impulseColumn p r y) volume 0 t := by
  let ν := kinematic p
  have ν₀ : 0 < ν := div_pos p.2.viscosity p.2.density
  have z : 1 - y / p.1.depth ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one p.2.depth).mpr hy.2),
      sub_le_self _ (div_nonneg hy.1 p.2.depth.le)⟩
  let C : ℝ := (Real.sqrt ν * Real.sqrt Real.pi)⁻¹
  have majorant : IntervalIntegrable (fun r : ℝ => C * r ^ (-(1 / 2) : ℝ)) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le time] at majorant ⊢
  have dr : ∀ r ∈ Ioc 0 t, deriv (fun u => unitSpeed p u y) r = impulseColumn p r y :=
    fun r hr => (hasDerivAt_stepSpeed_time p ν⁻¹ hr.1 z).deriv
  have meas : AEStronglyMeasurable (fun r => impulseColumn p r y) (volume.restrict (Ioc 0 t)) :=
    (measurable_deriv (fun r => unitSpeed p r y)).aestronglyMeasurable.congr
      ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono dr)
  refine majorant.mono' meas ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := t))] with r hr
  have divisor := mul_pos (stepScale_pos p hr.1) (Real.sqrt_pos.2 Real.pi_pos)
  have normBound := abs_stepCurve_le (p := p) (inv_nonneg.mpr ν₀.le) hr.1 z
  have dropExp := mul_le_of_le_one_right (div_nonneg (inv_nonneg.mpr ν₀.le) divisor.le)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg (stepHalf p r * (1 - (1 - y / p.1.depth))))))
  have main := mul_le_mul_of_nonneg_left (normBound.trans dropExp) ν₀.le
  rw [Real.norm_eq_abs, impulseColumn, abs_mul, abs_of_pos ν₀]
  refine main.trans_eq ?_
  rw [Real.rpow_neg hr.1.le, ← Real.sqrt_eq_rpow]
  change ν * (ν⁻¹ / (Real.sqrt (ν * r) * Real.sqrt Real.pi)) = C * (Real.sqrt r)⁻¹
  rw [Real.sqrt_mul ν₀.le]
  dsimp only [C]
  field_simp [ν₀.ne', (Real.sqrt_pos.2 ν₀).ne', (Real.sqrt_pos.2 hr.1).ne',
    (Real.sqrt_pos.2 Real.pi_pos).ne']

/-- The actual affine rise integrates the step derivative with the original age weights. -/
theorem speed_eq_impulse_integral (p : Point) (a : ℝ) {t y : ℝ} (time : 0 ≤ t)
    (hy : y ∈ Icc 0 p.1.depth) :
    speed p a t y = ∫ r in 0..t, (a * (t - r)) * impulseColumn p r y := by
  rcases time.eq_or_lt with atRest | time
  · rw [← atRest, speed_rest, intervalIntegral.integral_same]
  have z : 1 - y / p.1.depth ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one p.2.depth).mpr hy.2),
      sub_le_self _ (div_nonneg hy.1 p.2.depth.le)⟩
  let u (r : ℝ) := unitSpeed p r y
  let w (r : ℝ) := t - r
  have cw : Continuous w := continuous_const.sub continuous_id
  have left : Tendsto (fun r => w r * u r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      ((cw.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul
        (tendsto_unitSpeed_rest p hy)
  have right : Tendsto (fun r => w r * u r) (𝓝[<] t) (𝓝 0) := by
    have cu : ContinuousAt u t :=
      (hasDerivAt_stepSpeed_time p (kinematic p)⁻¹ time z).continuousAt
    simpa only [w, sub_self, zero_mul] using
      ((cw.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds).mul
        (cu.tendsto.mono_left nhdsWithin_le_nhds)
  have du i (hi : i ∈ Ioo 0 t) :
      HasDerivAt (fun r => w r * u r) (w i * impulseColumn p i y - u i) i := by
    have slope := (hasDerivAt_id' i).const_sub t
    have step := hasDerivAt_stepSpeed_time p (kinematic p)⁻¹ hi.1 z
    refine (slope.mul step).congr_deriv ?_
    change (-(1 : ℝ)) * u i + w i * impulseColumn p i y = _
    ring
  have incl := (impulseColumn_integrable p time.le hy).continuousOn_mul cw.continuousOn
  have incu := unitSpeed_integrable p time.le hy
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto time du
    (incl.sub incu) left right
  rw [intervalIntegral.integral_sub incl incu, sub_zero, sub_eq_zero] at eq
  unfold speed
  change a * (∫ r in 0..t, u r) = _
  rw [← eq, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  exact (mul_assoc a (t - r) (impulseColumn p r y)).symm

end

end Navier.Semantics.DriftRisingRamp

/-- info: 'Navier.Semantics.DriftAffineImpulseMixture.surviving_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineImpulseMixture.surviving_eq_integral

/-- info: 'Navier.Semantics.DriftAffineImpulseMixture.profileMoment_le_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineImpulseMixture.profileMoment_le_affine

/-- info: 'Navier.Semantics.DriftAffineImpulseMixture.surviving_moment_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineImpulseMixture.surviving_moment_eq_zero

/-- info: 'Navier.Semantics.DriftAffineImpulseMixture.physicalColumn_surviving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineImpulseMixture.physicalColumn_surviving

/-- info: 'Navier.Semantics.DriftAffineImpulseMixture.physicalColumn_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineImpulseMixture.physicalColumn_moment

/-- info: 'Navier.Semantics.DriftRisingRamp.speed_eq_impulse_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.speed_eq_impulse_integral
