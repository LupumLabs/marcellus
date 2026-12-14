import Navier.Semantics.DriftRisingRampStage

/-! The rising ramp speed and upward shear in the normalized port coordinate. -/

namespace Navier.Semantics.DriftRisingRamp

open Set Filter MeasureTheory
open FreeSurfaceModeFamily (Point)
open FreeSurfaceVertical (L2 unitMeasure)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open DriftPort (SpeedOf kinematic)
open scoped NNReal Interval

set_option autoImplicit false

noncomputable section

private def depthAt (p : Point) (s : ℝ) : ℝ := p.1.depth * (1 - s)

/-- The exact ramp speed, with normalized zero at the bed and one at the surface. -/
def normalizedSpeed (p : Point) (a t s : ℝ) : ℝ := speed p a t (depthAt p s)

/-- The upward physical shear evaluated at the same normalized coordinate. -/
def normalizedShear (p : Point) (a t s : ℝ) : ℝ := shear p a t (depthAt p s)

private theorem depthAt_mem (p : Point) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    depthAt p s ∈ Icc 0 p.1.depth :=
  ⟨mul_nonneg p.2.depth.le (sub_nonneg.mpr hs.2),
    mul_le_of_le_one_right p.2.depth.le (sub_le_self 1 hs.1)⟩

private theorem depthAt_interior (p : Point) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    depthAt p s ∈ Ioo 0 p.1.depth :=
  ⟨mul_pos p.2.depth (sub_pos.mpr hs.2), mul_lt_of_lt_one_right p.2.depth (sub_lt_self 1 hs.1)⟩

private theorem hasDerivAt_depthAt (p : Point) (s : ℝ) :
    HasDerivAt (depthAt p) (-p.1.depth) s := by
  unfold depthAt
  simpa only [Pi.sub_apply, zero_sub, mul_neg, mul_one] using
    (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).const_mul p.1.depth)

private theorem hasDerivAt_normalizedSpeed (p : Point) (a : ℝ) {t s : ℝ} (time : 0 < t)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (normalizedSpeed p a t) (p.1.depth * normalizedShear p a t s) s :=
  ((hasDerivAt_speed_depth p a time (depthAt_interior p hs)).comp s
    (hasDerivAt_depthAt p s)).congr_deriv (by unfold normalizedShear; ring)

private theorem continuousOn_normalizedSpeed (p : Point) (a : ℝ) {t : ℝ} (time : 0 ≤ t) :
    ContinuousOn (normalizedSpeed p a t) (Icc 0 1) := by
  have depthContinuous : Continuous (depthAt p) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  have slice : Continuous (fun s : ℝ => (t, depthAt p s)) :=
    continuous_const.prodMk depthContinuous
  have maps : MapsTo (fun s : ℝ => (t, depthAt p s)) (Icc 0 1)
      (Icc 0 t ×ˢ Icc 0 p.1.depth) := fun _ hs => ⟨⟨time, le_rfl⟩, depthAt_mem p hs⟩
  have bound := ContinuousOn.comp (g := fun z : ℝ × ℝ => speed p a z.1 z.2)
    (f := fun s : ℝ => (t, depthAt p s)) (continuousOn_speed p a time) slice.continuousOn maps
  unfold normalizedSpeed
  simpa only [Function.comp_def] using bound

private theorem norm_normalizedShear_le (p : Point) (a : ℝ) {t : ℝ} (time : 0 ≤ t) (s : ℝ) :
    ‖normalizedShear p a t s‖ ≤ ‖a‖ * (2 * (kinematic p)⁻¹) * t := by
  have integral := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r => unitShear p r (depthAt p s)) (a := 0) (b := t) (C := 2 * (kinematic p)⁻¹)
    (fun r hr => by
      rw [uIoc_of_le time] at hr
      obtain ⟨lower, upper⟩ := unitShear_bounds p hr.1 (depthAt p s)
      simpa only [Real.norm_eq_abs, abs_of_nonneg lower] using upper)
  rw [normalizedShear, shear, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [sub_zero, abs_of_nonneg time] using integral) (norm_nonneg _)

private theorem normalizedShear_memLp (p : Point) (a : ℝ) {t : ℝ} (time : 0 < t) :
    MemLp (normalizedShear p a t) 2 unitMeasure := by
  have continuousShear : ContinuousOn (normalizedShear p a t) (Ioo 0 1) := by
    intro s hs
    have depthContinuous : ContinuousAt (shear p a t) (depthAt p s) := by
      have h := ((hasDerivAt_negShear_depth p a time (depthAt_interior p hs)).neg).continuousAt
      change ContinuousAt (fun y : ℝ => -(-shear p a t y)) (depthAt p s) at h
      simpa only [neg_neg] using h
    exact (depthContinuous.comp (hasDerivAt_depthAt p s).continuousAt).continuousWithinAt
  have measurable : AEStronglyMeasurable (normalizedShear p a t) unitMeasure := by
    rw [unitMeasure, ← restrict_Ioo_eq_restrict_Icc]
    exact continuousShear.aestronglyMeasurable measurableSet_Ioo
  exact .of_bound measurable _ (Eventually.of_forall (norm_normalizedShear_le p a time.le))

/-- The exact shear as a port `L²` class at positive time, extended by rest at nonpositive time. -/
def normalizedShearL2 (p : Point) (a t : ℝ) : L2 :=
  if time : 0 < t then (normalizedShear_memLp p a time).toLp (normalizedShear p a t) else 0

/-- The port shear class represents the physical ramp shear almost everywhere. -/
theorem normalizedShearL2_ae (p : Point) (a : ℝ) {t : ℝ} (time : 0 < t) :
    (normalizedShearL2 p a t : ℝ → ℝ) =ᵐ[unitMeasure] normalizedShear p a t := by
  rw [normalizedShearL2, dif_pos time]
  exact MemLp.coeFn_toLp _

/-- The same ramp speed is absolutely continuous in normalized depth and its
derivative is physical depth times the upward shear. -/
theorem normalized_speedOf (p : Point) (a : ℝ) {t : ℝ} (time : 0 < t) :
    SpeedOf p (normalizedShearL2 p a t) (normalizedSpeed p a t) := by
  constructor
  · let bound := ‖a‖ * (2 * (kinematic p)⁻¹) * t
    have nonnegative : 0 ≤ bound := by
      have nu : 0 < kinematic p := div_pos p.2.viscosity p.2.density
      dsimp only [bound]
      positivity
    let K : ℝ≥0 := ⟨p.1.depth * bound, mul_nonneg p.2.depth.le nonnegative⟩
    have interior : LipschitzOnWith K (normalizedSpeed p a t) (Ioo 0 1) := by
      apply (convex_Ioo 0 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun s hs => (hasDerivAt_normalizedSpeed p a time hs).hasDerivWithinAt)
      intro s _
      change ‖p.1.depth * normalizedShear p a t s‖ ≤ p.1.depth * bound
      rw [norm_mul, Real.norm_eq_abs p.1.depth, abs_of_nonneg p.2.depth.le]
      exact mul_le_mul_of_nonneg_left (norm_normalizedShear_le p a time.le s) p.2.depth.le
    have boundary : ContinuousOn (normalizedSpeed p a t) (closure (Ioo 0 1)) := by
      rw [closure_Ioo zero_ne_one]
      exact continuousOn_normalizedSpeed p a time.le
    have closed := interior.closure boundary
    rw [closure_Ioo zero_ne_one, ← uIcc_of_le zero_le_one] at closed
    exact closed.absolutelyContinuousOnInterval
  · have interior : ∀ᵐ s ∂unitMeasure, s ∈ Ioo (0 : ℝ) 1 := by
      rw [unitMeasure, ← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [interior, normalizedShearL2_ae p a time] with s hs shearEq
    rw [shearEq]
    exact hasDerivAt_normalizedSpeed p a time hs

/-- Every nonnegative-time cell has the same physical speed and shear almost everywhere in time. -/
theorem ae_normalized_speedOf (p : Point) (a : ℝ) {first last : ℝ} (start : 0 ≤ first) :
    ∀ᵐ t ∂timeMeasure first last, SpeedOf p (normalizedShearL2 p a t) (normalizedSpeed p a t) := by
  have nonzero : ∀ᵐ t ∂timeMeasure first last, t ≠ 0 := ae_restrict_of_ae (volume.ae_ne 0)
  filter_upwards [ae_restrict_mem measurableSet_Icc, nonzero] with t ht ne
  exact normalized_speedOf p a (lt_of_le_of_ne (start.trans ht.1) ne.symm)

end
end Navier.Semantics.DriftRisingRamp

/-- info: 'Navier.Semantics.DriftRisingRamp.normalizedShearL2_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.normalizedShearL2_ae

/-- info: 'Navier.Semantics.DriftRisingRamp.normalized_speedOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.normalized_speedOf

/-- info: 'Navier.Semantics.DriftRisingRamp.ae_normalized_speedOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.ae_normalized_speedOf
