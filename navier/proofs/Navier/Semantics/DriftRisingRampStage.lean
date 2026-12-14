import Navier.Semantics.DriftRisingRamp
import Navier.Semantics.DriftDepthMonotoneImpulse
import Navier.Semantics.DriftAffineFlux

/-! The rising image ramp supplies a matched single smooth slab stage. -/

namespace Navier.Semantics.DriftRisingRamp

open Set Filter Real MeasureTheory DriftDepthMonotone DriftAffineFlux
open FreeSurfaceModeFamily DriftPort
open scoped Topology Interval

set_option autoImplicit false

noncomputable section

private theorem nu_pos (p : Point) : 0 < kinematic p :=
  div_pos p.2.viscosity p.2.density

/-- Accumulated prescribed kinematic surface stress for a ramp of slope `a`. -/
def impulse (a t : ℝ) : ℝ := a * t ^ 2 / 2

/-- Cumulative speed from the surface, obtained via the once-integrated momentum balance. -/
def cumulative (p : Point) (a t y : ℝ) : ℝ :=
  impulse a t - kinematic p * ∫ r in 0..t, shear p a r y

private theorem hasDerivAt_impulse (a t : ℝ) :
    HasDerivAt (impulse a) (a * t) t :=
  ((((hasDerivAt_id' t).pow 2).const_mul a).div_const 2).congr_deriv (by dsimp; ring)

private theorem continuous_impulse (a : ℝ) : Continuous (impulse a) := by
  unfold impulse
  fun_prop

private theorem impulse_eq_integral (a t : ℝ) :
    impulse a t = ∫ r in 0..t, a * r := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  unfold impulse
  ring

private theorem continuousOn_shear_time (p : Point) (a : ℝ) {T : ℝ} (hT : 0 ≤ T) (y : ℝ) :
    ContinuousOn (fun t => shear p a t y) (Icc 0 T) := by
  rw [← uIcc_of_le hT]
  exact (intervalIntegral.continuousOn_primitive_interval' (unitShear_integrable p hT y)
    left_mem_uIcc).const_mul a

private theorem shear_integrable (p : Point) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    IntervalIntegrable (fun r => shear p a r y) volume 0 t :=
  (continuousOn_shear_time p a ht y).intervalIntegrable_of_Icc ht

private theorem continuous_unitSpeed_depth (p : Point) (t : ℝ) :
    Continuous (unitSpeed p t) := by
  change Continuous (fun y : ℝ => DriftStepProfile.stepSpeed p (kinematic p)⁻¹ t (1 - y / p.1.depth))
  apply (DriftStepProfile.continuous_stepSpeed p (kinematic p)⁻¹ t).comp
  fun_prop

private theorem continuous_unitShear_depth (p : Point) (t : ℝ) :
    Continuous (unitShear p t) := by
  change Continuous (fun y : ℝ => DriftStepProfile.stepShear p (kinematic p)⁻¹ t (1 - y / p.1.depth))
  apply (DriftStepProfile.continuous_stepShear p (kinematic p)⁻¹ t).comp
  fun_prop

private theorem aperture_const_le (p : Point) {r t y : ℝ} (hr : r ∈ Ioc 0 t)
    (hy : y ∈ Icc 0 p.1.depth) :
    ‖unitSpeed p r y‖ ≤ 2 * (kinematic p)⁻¹ * DriftStepProfile.stepScale p t * ErfcShape.rootPi := by
  obtain ⟨nonnegative, upper⟩ := unitSpeed_bounds p hr.1 hy
  rw [Real.norm_eq_abs, abs_of_nonneg nonnegative]
  have scale := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr.2 (nu_pos p).le)
  have prefactor := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (inv_nonneg.mpr (nu_pos p).le)
  exact upper.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left scale prefactor)
    ErfcShape.rootPi_pos.le)

private theorem continuousOn_speed_depth (p : Point) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (speed p a t) (Icc 0 p.1.depth) := by
  intro y hy
  have hmeas : ∀ᶠ z in 𝓝[Icc 0 p.1.depth] y,
      AEStronglyMeasurable (fun r => unitSpeed p r z) (volume.restrict (Ι (0 : ℝ) t)) :=
    (show ∀ᶠ z in 𝓝[Icc 0 p.1.depth] y, z ∈ Icc 0 p.1.depth from self_mem_nhdsWithin).mono
      fun _ hz => (unitSpeed_integrable p ht hz).def'.aestronglyMeasurable
  have bound : ∀ᶠ z in 𝓝[Icc 0 p.1.depth] y, ∀ᵐ r ∂volume, r ∈ Ι (0 : ℝ) t →
      ‖unitSpeed p r z‖ ≤ 2 * (kinematic p)⁻¹ * DriftStepProfile.stepScale p t * ErfcShape.rootPi :=
    (show ∀ᶠ z in 𝓝[Icc 0 p.1.depth] y, z ∈ Icc 0 p.1.depth from self_mem_nhdsWithin).mono
      fun _ hz => Eventually.of_forall fun _ hr => aperture_const_le p (uIoc_of_le ht ▸ hr) hz
  have c := intervalIntegral.continuousWithinAt_of_dominated_interval
    (F := fun z r => unitSpeed p r z) hmeas bound intervalIntegrable_const
    (Eventually.of_forall fun r _ => (continuous_unitSpeed_depth p r).continuousAt.continuousWithinAt)
  exact c.const_mul a

private theorem continuous_shear_depth (p : Point) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (shear p a t) :=
  (intervalIntegral.continuous_of_dominated_interval
    (F := fun z r => unitShear p r z) (μ := volume) (a := 0) (b := t)
    (bound := fun _ => 2 * (kinematic p)⁻¹)
    (fun z => (unitShear_integrable p ht z).def'.aestronglyMeasurable)
    (fun z => Eventually.of_forall fun r hr => by
      rw [uIoc_of_le ht] at hr
      obtain ⟨nonnegative, upper⟩ := unitShear_bounds p hr.1 z
      simpa only [Real.norm_eq_abs, abs_of_nonneg nonnegative] using upper)
    intervalIntegrable_const
    (Eventually.of_forall fun r _ => continuous_unitShear_depth p r)).const_mul a

private theorem norm_shear_le (p : Point) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    ‖shear p a t y‖ ≤ ‖a‖ * (2 * (kinematic p)⁻¹) * t := by
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r => unitShear p r y) (a := 0) (b := t) (C := 2 * (kinematic p)⁻¹)
    (fun r hr => by
      rw [uIoc_of_le ht] at hr
      obtain ⟨nonnegative, upper⟩ := unitShear_bounds p hr.1 y
      simpa only [Real.norm_eq_abs, abs_of_nonneg nonnegative] using upper)
  unfold shear
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [abs_of_nonneg ht] using bound) (norm_nonneg _)

private theorem continuous_integratedShear_depth (p : Point) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun y => ∫ r in 0..t, shear p a r y) :=
  intervalIntegral.continuous_of_dominated_interval
    (F := fun z r => shear p a r z) (μ := volume) (a := 0) (b := t)
    (bound := fun _ => ‖a‖ * (2 * (kinematic p)⁻¹) * t)
    (fun z => (shear_integrable p a ht z).def'.aestronglyMeasurable)
    (fun z => Eventually.of_forall fun r hr => by
      rw [uIoc_of_le ht] at hr
      exact (norm_shear_le p a hr.1.le z).trans (mul_le_mul_of_nonneg_left hr.2
        (mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (inv_nonneg.mpr (nu_pos p).le)))))
    intervalIntegrable_const (Eventually.of_forall fun r hr => by
      rw [uIoc_of_le ht] at hr
      exact continuous_shear_depth p a hr.1.le)

private theorem continuous_cumulative_depth (p : Point) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (cumulative p a t) :=
  continuous_const.sub ((continuous_integratedShear_depth p a ht).const_mul (kinematic p))

private theorem time_lipschitz_primitive {T B : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (integrable : IntervalIntegrable f volume 0 T) (bound : ∀ r ∈ Ioc 0 T, ‖f r‖ ≤ B) :
    LipschitzOnWith ⟨B, hB⟩ (fun t => ∫ r in 0..t, f r) (Icc 0 T) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  have subinterval (l r : ℝ) (hl : l ∈ Icc 0 T) (hr : r ∈ Icc 0 T) :
      IntervalIntegrable f volume l r := integrable.mono_set (by
    rw [← uIcc_of_le hT] at hl hr
    exact uIcc_subset_uIcc hl hr)
  have add := intervalIntegral.integral_add_adjacent_intervals
    (subinterval 0 v ⟨le_rfl, hT⟩ hv) (subinterval v u hv hu)
  have diff : (∫ r in 0..u, f r) - (∫ r in 0..v, f r) = ∫ r in v..u, f r := by linarith
  rw [Real.dist_eq, Real.dist_eq, diff, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => bound r ?_
  have subset : Ι v u ⊆ Ioc 0 T := by
    rw [uIoc]
    exact Ioc_subset_Ioc (le_min hv.1 hu.1) (max_le hv.2 hu.2)
  exact subset hr

theorem continuousOn_speed (p : Point) (a : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun z : ℝ × ℝ => speed p a z.1 z.2) (Icc 0 T ×ˢ Icc 0 p.1.depth) := by
  let B := 2 * (kinematic p)⁻¹ * DriftStepProfile.stepScale p T * ErfcShape.rootPi
  have bnonneg : 0 ≤ B := by
    unfold B
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (nu_pos p).le))
      (Real.sqrt_nonneg _)) ErfcShape.rootPi_pos.le
  apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ ⟨‖a‖ * B, mul_nonneg (norm_nonneg _) bnonneg⟩
  · exact fun _ ht => continuousOn_speed_depth p a ht.1
  · intro y hy
    have l := time_lipschitz_primitive hT bnonneg (unitSpeed_integrable p hT hy)
      (fun _ hr => aperture_const_le p hr hy)
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have d := l.dist_le_mul u hu v hv
    unfold speed
    rw [Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq]
    change |a| * _ ≤ (‖a‖ * B) * dist u v
    rw [← Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left d (norm_nonneg _)

theorem continuousOn_cumulative (p : Point) (a : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun z : ℝ × ℝ => cumulative p a z.1 z.2) (Icc 0 T ×ˢ Icc 0 p.1.depth) := by
  let B := ‖a‖ * (2 * (kinematic p)⁻¹) * T
  have factor : 0 ≤ ‖a‖ * (2 * (kinematic p)⁻¹) :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (inv_nonneg.mpr (nu_pos p).le))
  have bnonneg : 0 ≤ B := mul_nonneg factor hT
  have c : ContinuousOn (fun z : ℝ × ℝ => ∫ r in 0..z.1, shear p a r z.2)
      (Icc 0 T ×ˢ Icc 0 p.1.depth) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ ⟨B, bnonneg⟩
    · exact fun t ht => (continuous_integratedShear_depth p a ht.1).continuousOn
    · exact fun y _ => time_lipschitz_primitive hT bnonneg (shear_integrable p a hT y)
        (fun r hr => (norm_shear_le p a hr.1.le y).trans (mul_le_mul_of_nonneg_left hr.2 factor))
  exact ((continuous_impulse a).comp continuous_fst).continuousOn.sub (c.const_mul (kinematic p))

theorem hasDerivAt_cumulative_time (p : Point) (a : ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun s => cumulative p a s y) (a * t - kinematic p * shear p a t y) t := by
  have c : ContinuousOn (fun s => shear p a s y) (Ioi 0) :=
    fun _ hs => (hasDerivAt_shear_time p a hs y).continuousAt.continuousWithinAt
  have d := intervalIntegral.integral_hasDerivAt_right (shear_integrable p a ht.le y)
    (c.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (c.continuousAt (Ioi_mem_nhds ht))
  exact (hasDerivAt_impulse a t).sub (d.const_mul (kinematic p))

theorem hasDerivAt_cumulative_depth (p : Point) (a : ℝ) {t y : ℝ}
    (ht : 0 < t) (hy : y ∈ Ioo 0 p.1.depth) :
    HasDerivAt (cumulative p a t) (speed p a t y) y := by
  have hood := Ioo_mem_nhds hy.1 hy.2
  have prefactor : 0 ≤ ‖a‖ / kinematic p := div_nonneg (norm_nonneg _) (nu_pos p).le
  let B := ‖a‖ / kinematic p * (2 * (kinematic p)⁻¹ * DriftStepProfile.stepScale p t * ErfcShape.rootPi)
  have int := (((unitSpeed_integrable p ht.le (Ioo_subset_Icc_self hy)).const_mul a).div_const (kinematic p)).neg
  have d := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun z r => shear p a r z)
    (F' := fun z r => -(a * unitSpeed p r z / kinematic p))
    (bound := fun _ => B) (a := 0) (b := t) hood
    (Eventually.of_forall fun z => (shear_integrable p a ht.le z).def'.aestronglyMeasurable)
    (shear_integrable p a ht.le y)
    int.def'.aestronglyMeasurable
    (Eventually.of_forall fun r hr z hz => by
      rw [uIoc_of_le ht.le] at hr
      rw [norm_neg, norm_div, norm_mul, Real.norm_of_nonneg (nu_pos p).le,
        show ‖a‖ * ‖unitSpeed p r z‖ / kinematic p =
          (‖a‖ / kinematic p) * ‖unitSpeed p r z‖ by ring]
      exact mul_le_mul_of_nonneg_left (aperture_const_le p hr (Ioo_subset_Icc_self hz)) prefactor)
    intervalIntegrable_const
    (Eventually.of_forall fun r hr z hz => by
      rw [uIoc_of_le ht.le] at hr
      have raw := (hasDerivAt_negShear_depth p a hr.1 hz).neg
      exact raw.congr_of_eventuallyEq (Eventually.of_forall fun _ => (neg_neg _).symm))
  have result := (hasDerivAt_const y (impulse a t)).sub (d.2.const_mul (kinematic p))
  have coefficient :
      0 - kinematic p * (∫ r in 0..t, -(a * unitSpeed p r y / kinematic p)) = speed p a t y := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
    unfold speed
    field_simp [(nu_pos p).ne']
    simp
  exact result.congr_deriv coefficient

theorem cumulative_surface (p : Point) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : cumulative p a t 0 = 0 := by
  have eq : EqOn (fun r => shear p a r 0) (fun r => a * r / kinematic p) (Ι (0 : ℝ) t) := by
    rw [uIoc_of_le ht]
    exact fun r hr => surface_shear p a hr.1.le
  unfold cumulative
  rw [intervalIntegral.integral_congr_ae_restrict ((ae_restrict_mem measurableSet_uIoc).mono eq),
    intervalIntegral.integral_div, ← impulse_eq_integral]
  field_simp [(nu_pos p).ne']
  simp

theorem speed_nonneg (p : Point) {a t y : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hy : y ∈ Icc 0 p.1.depth) :
    0 ≤ speed p a t y := by
  rcases ht.eq_or_lt with zero | positive
  · simp [← zero]
  unfold speed
  exact mul_nonneg ha (intervalIntegral.integral_nonneg_of_ae_restrict ht (by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ h => (unitSpeed_bounds p h.1 hy).1))

private theorem shear_nonneg (p : Point) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (y : ℝ) :
    0 ≤ shear p a t y := by
  unfold shear
  exact mul_nonneg ha (intervalIntegral.integral_nonneg_of_ae_restrict ht (by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ h => (unitShear_bounds p h.1 y).1))

theorem cumulative_bounds (p : Point) {a t y : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hy : y ∈ Icc 0 p.1.depth) : 0 ≤ cumulative p a t y ∧ cumulative p a t y ≤ impulse a t := by
  rcases ht.eq_or_lt with zero | positive
  · simp [← zero, cumulative, impulse]
  have mono : MonotoneOn (cumulative p a t) (Icc 0 p.1.depth) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := speed p a t) (convex_Icc _ _)
      (continuous_cumulative_depth p a ht).continuousOn
    · rw [interior_Icc]
      exact fun _ hz => (hasDerivAt_cumulative_depth p a positive hz).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun _ hz => speed_nonneg p ha ht (Ioo_subset_Icc_self hz)
  have lower := mono ⟨le_rfl, p.2.depth.le⟩ hy hy.1
  rw [cumulative_surface p a ht] at lower
  refine ⟨lower, sub_le_self _ (mul_nonneg (nu_pos p).le ?_)⟩
  exact intervalIntegral.integral_nonneg ht fun r hr => shear_nonneg p ha hr.1 y

/-- The actual positive affine ramp is a smooth from-rest slab stage. -/
theorem smoothStage (p : Point) {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T) :
    SmoothStage p.1.depth 0 T (impulse a) (cumulative p a) (speed p a) (fun t => a * t)
      (fun t y => -shear p a t y) (fun t y => a * unitSpeed p t y / kinematic p)
      (fun _ _ => kinematic p) (fun _ _ => 0) where
  ordered := hT
  contQ := (continuous_impulse a).continuousOn
  contW := continuousOn_cumulative p a hT.le
  contU := continuousOn_speed p a hT.le
  mass := fun _ ht _ hy => cumulative_bounds p ha ht.1 hy
  surface := fun _ ht => cumulative_surface p a ht.1
  bed := fun t _ => speed_bed p a t
  positiveU := fun _ ht _ hy => speed_nonneg p ha ht.1 hy
  positiveQ := fun _ ht => mul_nonneg ha ht.1.le
  positiveK := fun _ _ _ _ => (nu_pos p).le
  monotoneK := fun _ _ _ _ => le_rfl
  timeQ := fun t _ => (hasDerivAt_impulse a t).hasDerivWithinAt
  timeW := fun _ ht y _ => by
    simpa only [mul_neg, sub_eq_add_neg] using (hasDerivAt_cumulative_time p a ht.1 y).hasDerivWithinAt
  timeU := fun _ ht _ hy => by
    simpa only [zero_mul, zero_add] using (speed_heat p a ht.1 hy).1.hasDerivWithinAt
  depthW := fun _ ht _ hy => hasDerivAt_cumulative_depth p a ht.1 hy
  depthU := fun _ ht _ hy => hasDerivAt_speed_depth p a ht.1 hy
  depthUy := fun _ ht _ hy => hasDerivAt_negShear_depth p a ht.1 hy

/-- A single stage from zero to the original affine-window endpoint. -/
def node (T : ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else T

/-- A concrete classical witness for the physical affine surface stress starting from zero. -/
theorem matchesStress (p : Point) {T last : ℝ} (hT : 0 < T) (hLast : 0 ≤ last) :
    let a := last / (T * p.1.density)
    SmoothStages.MatchesStress p.1.depth 1 (node T)
      (impulse a) (cumulative p a) (speed p a) (affineStress T 0 last) p.1.density := by
  dsimp
  set a := last / (T * p.1.density)
  intro i hi
  have zero : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  subst i
  simp only [node, zero_add, Nat.one_ne_zero, if_false]
  have nonnegative : 0 ≤ a := div_nonneg hLast (mul_nonneg hT.le p.2.density.le)
  refine ⟨fun t => a * t, fun t y => -shear p a t y, fun t y => a * unitSpeed p t y / kinematic p,
    fun _ _ => kinematic p, fun _ _ => 0, smoothStage p nonnegative hT, ?_, ?_⟩
  · have eq : impulse a = fun t => ∫ r in 0..t, a * r := funext (impulse_eq_integral a)
    rw [eq]
    exact ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 T).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  · exact Eventually.of_forall fun t => by
      unfold affineStress a
      field_simp [hT.ne', p.2.density.ne']
      ring

end

end Navier.Semantics.DriftRisingRamp

/-- info: 'Navier.Semantics.DriftRisingRamp.smoothStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.smoothStage

/-- info: 'Navier.Semantics.DriftRisingRamp.matchesStress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.matchesStress
