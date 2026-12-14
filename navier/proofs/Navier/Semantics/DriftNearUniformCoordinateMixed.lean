import Navier.Semantics.DriftNearUniformCoordinateHolder

/-! The two mixed derivatives of the physical pullback share one exact value. -/

namespace Navier.Semantics.DriftNearUniformCoordinate

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff Interval Topology

set_option autoImplicit false

noncomputable section

/-- The shared derivative of the coordinate slope in time and rate in depth. -/
def mixedCoordinate (h : ℝ) (K : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  (fderiv ℝ (fun p : ℝ × ℝ => (K p.1 p.2)⁻¹) (t, y) (1, 0) * resistance K t h -
    (K t y)⁻¹ * resistanceRate K t h) / resistance K t h ^ 2

section Coordinate

variable {h κ B : ℝ} {K : ℝ → ℝ → ℝ} (depth : 0 < h) (positive : 0 < κ)
variable (smooth : ContDiff ℝ ∞ (Function.uncurry K)) (band : ∀ t y, K t y ∈ Icc κ B)

include positive smooth band in
private theorem inverseCoefficient_smooth :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => (K p.1 p.2)⁻¹) :=
  smooth.inv fun p => (positive.trans_le (band p.1 p.2).1).ne'

include depth positive smooth band in
private theorem resistance_pos (t : ℝ) : 0 < resistance K t h :=
  inv_pos.mp ((div_pos positive depth).trans_le (scale_bounds depth positive smooth.continuous band t).1)

private theorem primitive_depth {f : ℝ → ℝ} (continuous : Continuous f) (y : ℝ) :
    HasDerivAt (fun z => ∫ a in (0 : ℝ)..z, f a) (f y) y :=
  intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable (μ := volume) 0 y)
    continuous.stronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt

include depth positive smooth band in
theorem slope_continuous : Continuous (Function.uncurry (slope h K)) := by
  have total : Continuous (fun t => resistance K t h) :=
    continuous_iff_continuousAt.mpr fun t => (resistance_time positive smooth band t h).continuousAt
  have factor : Continuous (scale h K) :=
    total.inv₀ fun t => (resistance_pos depth positive smooth band t).ne'
  exact (factor.comp continuous_fst).div smooth.continuous fun p =>
    (positive.trans_le (band p.1 p.2).1).ne'

include depth positive smooth band in
/-- Actual time derivative of the coordinate's spatial slope. -/
theorem slope_time (t y : ℝ) :
    HasDerivAt (fun s => slope h K s y) (mixedCoordinate h K t y) t := by
  have line : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have numerator : HasDerivAt (fun s => (K s y)⁻¹)
      (fderiv ℝ (fun p : ℝ × ℝ => (K p.1 p.2)⁻¹) (t, y) (1, 0)) t :=
    ((inverseCoefficient_smooth positive smooth band).differentiable (by simp)).differentiableAt
      |>.hasFDerivAt.comp_hasDerivAt t line
  have formula : (fun s => slope h K s y) = fun s => (K s y)⁻¹ / resistance K s h :=
    funext fun s => by simp only [slope, scale, div_eq_mul_inv, mul_comm]
  rw [formula]
  exact numerator.div (resistance_time positive smooth band t h)
    (resistance_pos depth positive smooth band t).ne'

include positive smooth band in
/-- Actual spatial derivative of the coordinate's time rate. -/
theorem rate_depth (t y : ℝ) :
    HasDerivAt (rate h K t) (mixedCoordinate h K t y) y := by
  have invCont := (inverseCoefficient_smooth positive smooth band).continuous
  have rateSmooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      fderiv ℝ (fun a : ℝ × ℝ => (K a.1 a.2)⁻¹) p (1, 0)) :=
    ((inverseCoefficient_smooth positive smooth band).fderiv_right (by simp)).clm_apply contDiff_const
  have line : Continuous (fun z : ℝ => (t, z)) := continuous_const.prodMk continuous_id
  have value := primitive_depth (invCont.comp line) y
  have rateY := primitive_depth (rateSmooth.continuous.comp line) y
  exact ((rateY.mul_const (resistance K t h)).sub (value.mul_const (resistanceRate K t h))).div_const
    (resistance K t h ^ 2)

end Coordinate

/-- The original mixed velocity derivative after composition with the moving depth. -/
def pullbackMixed (h : ℝ) (K Zx Zxx Ztx : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  (pullback h K Ztx t y + pullback h K Zxx t y * rate h K t y) * slope h K t y +
    pullback h K Zx t y * mixedCoordinate h K t y

section Pullback

variable {h T κ B : ℝ} {K Zt Zx Zxx Ztx : ℝ → ℝ → ℝ}
variable (depth : 0 < h) (positive : 0 < κ)
variable (smooth : ContDiff ℝ ∞ (Function.uncurry K)) (band : ∀ t y, K t y ∈ Icc κ B)

include depth positive smooth band in
/-- Both chain rules give the same physical derivative, including at the final time. -/
theorem pullback_mixed_derivatives (t y : ℝ) (inside : y ∈ Icc 0 h)
    (normalizedSlope : let x := coordinate h K t y
      HasFDerivWithinAt (Function.uncurry Zx)
        (Ztx t x • fst ℝ ℝ ℝ + Zxx t x • snd ℝ ℝ ℝ) (Icc 0 T ×ˢ Icc 0 1) (t, x))
    (normalizedSecond : let x := coordinate h K t y
      HasDerivAt (Zx t) (Zxx t x) x)
    (normalizedRate : let x := coordinate h K t y
      HasDerivAt (Zt t) (Ztx t x) x) :
    HasDerivWithinAt (fun s => pullbackSlope h K Zx s y) (pullbackMixed h K Zx Zxx Ztx t y) (Icc 0 T) t ∧
    HasDerivAt (pullbackRate h K Zt Zx t) (pullbackMixed h K Zx Zxx Ztx t y) y := by
  have slopePath := pullback_time depth positive band smooth t y inside normalizedSlope
  constructor
  · exact slopePath.mul (slope_time depth positive smooth band t y).hasDerivWithinAt
  · have coordinateY := coordinate_depth (h := h) positive smooth.continuous band t y
    have timeY := normalizedRate.comp y coordinateY
    have slopeY := normalizedSecond.comp y coordinateY
    have derivative := timeY.add (slopeY.mul (rate_depth (h := h) positive smooth band t y))
    exact derivative.congr_deriv (by simp only [pullbackMixed, pullback, Function.comp_def]; ring)

end Pullback

/-- A candidate solution of the exact doubled Dirichlet equation. -/
structure ReflectedDirichlet (h T : ℝ) (Z Zt Zx Zxx K F : ℝ → ℝ → ℝ) : Prop where
  velocity : ContinuousOn (Function.uncurry Z) (Icc 0 T ×ˢ Icc (-1) 1)
  rate : ContinuousOn (Function.uncurry Zt) (Icc 0 T ×ˢ Icc (-1) 1)
  slope : ContinuousOn (Function.uncurry Zx) (Icc 0 T ×ˢ Icc (-1) 1)
  initial : ∀ x ∈ Icc (-1) 1, Z 0 x = 0
  beds : ∀ t ∈ Icc 0 T, Z t (-1) = 0 ∧ Z t 1 = 0
  jet : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (-1) 1,
    HasFDerivWithinAt (Function.uncurry Z)
      (Zt t x • fst ℝ ℝ ℝ + Zx t x • snd ℝ ℝ ℝ) (Icc 0 T ×ˢ Icc (-1) 1) (t, x)
  second : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo (-1) 1, HasDerivAt (Zx t) (Zxx t x) x
  equation : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo (-1) 1,
    Zt t x = reflectedDiffusivity h K t x * Zxx t x + reflectedDrift h K t x * Zx t x +
      reflectedForcing h K F t x

/-- The higher derivative contacts are needed only at positive time away from the surface and bed. -/
structure ReflectedInteriorMixed (T : ℝ) (Zt Zx Zxx Ztx : ℝ → ℝ → ℝ) : Prop where
  slopeJet : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 1,
    HasFDerivWithinAt (Function.uncurry Zx)
      (Ztx t x • fst ℝ ℝ ℝ + Zxx t x • snd ℝ ℝ ℝ) (Icc 0 T ×ˢ Icc 0 1) (t, x)
  rateDepth : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 1, HasDerivAt (Zt t) (Ztx t x) x

private theorem depth_of_joint {G Gt Gx : ℝ → ℝ → ℝ} {T a b t x : ℝ} (ht : t ∈ Icc 0 T)
    (joint : HasFDerivWithinAt (Function.uncurry G)
      (Gt t x • fst ℝ ℝ ℝ + Gx t x • snd ℝ ℝ ℝ) (Icc 0 T ×ˢ Icc a b) (t, x)) :
    HasDerivWithinAt (G t) (Gx t x) (Icc a b) x := by
  have line : HasDerivAt (fun y : ℝ => (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  have fits : MapsTo (fun y : ℝ => (t, y)) (Icc a b) (Icc 0 T ×ˢ Icc a b) :=
    fun _ hy => ⟨ht, hy⟩
  simpa [Function.comp_def] using joint.comp_hasDerivWithinAt x line.hasDerivWithinAt fits

section Assembly

variable {h T κ B : ℝ} {K F Z Zt Zx Zxx Ztx : ℝ → ℝ → ℝ}
variable (depth : 0 < h) (positive : 0 < κ)
variable (smooth : ContDiff ℝ ∞ (Function.uncurry K)) (band : ∀ t y, K t y ∈ Icc κ B)

include depth positive smooth band in
/-- The exact doubled witness, its evenness and its interior mixed data
give the physical homogeneous problem on the original time and depth. -/
theorem smoothHomogeneous_of_reflected
    (solution : ReflectedDirichlet h T Z Zt Zx Zxx K F)
    (even : ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc (-1) 1, Z t (-x) = Z t x)
    (mixed : ReflectedInteriorMixed T Zt Zx Zxx Ztx) :
    DriftNearUniformRampLift.SmoothHomogeneous h T (pullback h K Z) (pullbackRate h K Zt Zx)
      (pullbackSlope h K Zx) (pullbackMixed h K Zx Zxx Ztx) K F := by
  have half : Icc (0 : ℝ) 1 ⊆ Icc (-1) 1 :=
    Icc_subset_Icc_left (by norm_num)
  have openHalf : Ioo (0 : ℝ) 1 ⊆ Ioo (-1) 1 :=
    Ioo_subset_Ioo_left (by norm_num)
  have fits (t y : ℝ) (hy : y ∈ Icc 0 h) : coordinate h K t y ∈ Icc 0 1 :=
    (coordinate_bijOn depth positive smooth.continuous band t).mapsTo hy
  have inside (t y : ℝ) (hy : y ∈ Ioo 0 h) : coordinate h K t y ∈ Ioo 0 1 := by
    have mono := strictMono_coordinate depth positive smooth.continuous band t
    exact ⟨by simpa only [coordinate_surface] using mono hy.1,
      by simpa only [coordinate_bed depth positive smooth.continuous band] using mono hy.2⟩
  let map (p : ℝ × ℝ) := (p.1, coordinate h K p.1 p.2)
  have mapContinuous : Continuous map :=
    continuous_fst.prodMk (coordinate_continuous depth positive smooth.continuous band)
  have mapFits : MapsTo map (Icc 0 T ×ˢ Icc 0 h) (Icc 0 T ×ˢ Icc (-1) 1) :=
    fun p hp => ⟨hp.1, half (fits p.1 p.2 hp.2)⟩
  have pulled {G : ℝ → ℝ → ℝ}
      (continuous : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ Icc (-1) 1)) :
      ContinuousOn (Function.uncurry (pullback h K G)) (Icc 0 T ×ˢ Icc 0 h) :=
    continuous.comp mapContinuous.continuousOn mapFits
  obtain ⟨initial, bed⟩ := pullback_zero_data depth positive smooth.continuous band Z T
    solution.initial (fun t ht => (solution.beds t ht).2)
  have mixedAt (t : ℝ) (ht : t ∈ Ioc 0 T) (y : ℝ) (hy : y ∈ Ioo 0 h) :=
    pullback_mixed_derivatives depth positive smooth band t y (Ioo_subset_Icc_self hy)
      (mixed.slopeJet t ht _ (inside t y hy))
      (solution.second t ht _ (openHalf (inside t y hy)))
      (mixed.rateDepth t ht _ (inside t y hy))
  refine {
    velocity := pulled solution.velocity
    rate := (pulled solution.rate).add
      ((pulled solution.slope).mul (rate_continuous depth positive smooth band).continuousOn)
    slope := (pulled solution.slope).mul (slope_continuous depth positive smooth band).continuousOn
    initial := initial
    bed := bed
    timeDeriv := ?_
    depthDeriv := ?_
    surface := ?_
    equation := ?_
    timeSlope := fun t ht y hy => (mixedAt t ht y hy).1
    depthRate := fun t ht y hy => (mixedAt t ht y hy).2
  }
  · intro t ht y hy
    have ht' := Ioc_subset_Icc_self ht
    exact pullback_time depth positive band smooth t y hy
      ((solution.jet t ht' _ (half (fits t y hy))).mono (fun _ hp => ⟨hp.1, half hp.2⟩))
  · intro t ht y hy
    exact pullback_depth depth positive smooth.continuous band t y
      ((depth_of_joint ht (solution.jet t ht _ (half (fits t y hy)))).mono half)
  · intro t ht
    apply pullback_surface_of_even h K Z Zx t (even t ht)
    have htime := Ioc_subset_Icc_self ht
    exact (depth_of_joint htime (solution.jet t htime 0 (by norm_num))).hasDerivAt
      (Icc_mem_nhds (by norm_num) zero_lt_one)
  · intro t ht y hy
    have normalized := openHalf (inside t y hy)
    exact pullback_reflected_equation depth positive smooth.continuous band F Zt Zx Zxx t y
      (Ioo_subset_Icc_self hy) (solution.second t ht _ normalized) (solution.equation t ht _ normalized)

end Assembly

/-- Supply the original ramp once the exact doubled problem has a solution
with the required symmetry and positive-time mixed derivatives. -/
theorem smoothRampSolvable_of_reflected {h T κ B qEnd α : ℝ}
    (depth : 0 < h) (positive : 0 < κ) (αpos : 0 < α) (αlt : α < 1)
    (solve : ∀ K : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry K) →
      (∀ t y, K t y ∈ Icc κ B) →
      (∀ t : ℝ, ∀ x ∈ Icc (-1) 1, κ ^ 2 / (B * h ^ 2) ≤ reflectedDiffusivity h K t x) →
      ParabolicHolder T α (reflectedDiffusivity h K) →
      ParabolicHolder T α (reflectedDrift h K) →
      ParabolicHolder T α (reflectedForcing h K (DriftNearUniformRampLift.liftForcing h T qEnd K)) →
      reflectedForcing h K (DriftNearUniformRampLift.liftForcing h T qEnd K) 0 (-1) = 0 →
      reflectedForcing h K (DriftNearUniformRampLift.liftForcing h T qEnd K) 0 1 = 0 →
      ∃ Z Zt Zx Zxx Ztx : ℝ → ℝ → ℝ,
        ReflectedDirichlet h T Z Zt Zx Zxx K (DriftNearUniformRampLift.liftForcing h T qEnd K) ∧
        (∀ t ∈ Ioc 0 T, ∀ x ∈ Icc (-1) 1, Z t (-x) = Z t x) ∧
        ReflectedInteriorMixed T Zt Zx Zxx Ztx) :
    DriftNearUniformRamp.SmoothRampSolvable h T κ B qEnd := by
  apply DriftNearUniformRampLift.smoothRampSolvable_of_homogeneous positive
  intro K smooth band
  obtain ⟨elliptic, principal, first, force, left, right⟩ :=
    ramp_reflected_parabolic_data (T := T) depth positive smooth band qEnd α αpos αlt
  obtain ⟨Z, Zt, Zx, Zxx, Ztx, solution, even, mixed⟩ :=
    solve K smooth band elliptic principal first force left right
  exact ⟨_, _, _, _, smoothHomogeneous_of_reflected depth positive smooth band solution even mixed⟩

end
end Navier.Semantics.DriftNearUniformCoordinate

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.resistance_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.resistance_time

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.slope_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.slope_continuous

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.slope_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.slope_time

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.rate_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.rate_depth

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.pullback_mixed_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.pullback_mixed_derivatives

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.smoothHomogeneous_of_reflected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.smoothHomogeneous_of_reflected

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.smoothRampSolvable_of_reflected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.smoothRampSolvable_of_reflected
