import Navier.Semantics.DriftNearUniformRampLift
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! A normalized reciprocal-diffusivity coordinate for the original slab.
The transformed first-order coefficient vanishes at the reflecting surface. -/

namespace Navier.Semantics.DriftNearUniformCoordinate

open Set MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff Topology Interval

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

/-- Reciprocal diffusivity integrated from the original surface. -/
def resistance (K : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..y, (K t z)⁻¹

/-- The reciprocal of the resistance of the whole layer. -/
def scale (h : ℝ) (K : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (resistance K t h)⁻¹

/-- The fixed normalized coordinate of an original physical point. -/
def coordinate (h : ℝ) (K : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  resistance K t y / resistance K t h

/-- The actual y derivative of the normalized coordinate. -/
def slope (h : ℝ) (K : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  scale h K t / K t y

/-- The transformed second-order coefficient at the original depth. -/
def diffusivity (h : ℝ) (K : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  scale h K t ^ 2 / K t y

@[simp] theorem coordinate_surface (h : ℝ) (K : ℝ → ℝ → ℝ) (t : ℝ) :
    coordinate h K t 0 = 0 := by
  simp [coordinate, resistance]

/-- No time drift occurs at the fixed surface. -/
theorem coordinate_surface_time (h : ℝ) (K : ℝ → ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => coordinate h K s 0) 0 t := by
  have equal : (fun s => coordinate h K s 0) = fun _ => (0 : ℝ) := by funext s; simp
  rw [equal]
  exact hasDerivAt_const t 0

section Depth

variable {h κ B : ℝ} {K : ℝ → ℝ → ℝ} (depth : 0 < h) (positive : 0 < κ)
variable (continuous : Continuous (Function.uncurry K))
variable (band : ∀ t y, K t y ∈ Icc κ B)

include positive band in
private theorem nz (t y : ℝ) : K t y ≠ 0 :=
  (positive.trans_le (band t y).1).ne'

include positive continuous band in
private theorem reciprocal_continuous :
    Continuous (fun p : ℝ × ℝ => (K p.1 p.2)⁻¹) :=
  continuous.inv₀ fun p => nz positive band p.1 p.2

include positive continuous band in
private theorem resistance_continuous : Continuous (Function.uncurry (resistance K)) :=
  intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := 0) (f := fun t y => (K t y)⁻¹)
    (reciprocal_continuous positive continuous band)

include positive continuous band in
private theorem integral_bounds (t : ℝ) {y z : ℝ} (ordered : y ≤ z) :
    (z - y) / B ≤ (∫ x in y..z, (K t x)⁻¹) ∧
    (∫ x in y..z, (K t x)⁻¹) ≤ (z - y) / κ := by
  have integrand : Continuous (fun x => (K t x)⁻¹) :=
    (reciprocal_continuous positive continuous band).comp (continuous_const.prodMk continuous_id)
  have integrable := integrand.intervalIntegrable (μ := volume) y z
  have lo := intervalIntegral.integral_mono_on (f := fun _ => B⁻¹) ordered intervalIntegrable_const integrable
    (fun x _ => by
      simpa only [one_div] using one_div_le_one_div_of_le
        (positive.trans_le (band t x).1) (band t x).2)
  have hi := intervalIntegral.integral_mono_on (g := fun _ => κ⁻¹) ordered integrable intervalIntegrable_const
    (fun x _ => by simpa only [one_div] using one_div_le_one_div_of_le positive (band t x).1)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using And.intro lo hi

include depth positive continuous band in
private theorem total_pos (t : ℝ) : 0 < resistance K t h := by
  have high : 0 < B :=
    positive.trans_le ((band t 0).1.trans (band t 0).2)
  apply (div_pos depth high).trans_le
  simpa [resistance] using (integral_bounds positive continuous band t depth.le).1

include depth positive continuous band in
theorem scale_bounds (t : ℝ) :
    κ / h ≤ scale h K t ∧ scale h K t ≤ B / h := by
  have high : 0 < B :=
    positive.trans_le ((band t 0).1.trans (band t 0).2)
  have total := total_pos depth positive continuous band t
  have bounds := integral_bounds positive continuous band t depth.le
  constructor
  · have ordered := one_div_le_one_div_of_le total (by simpa [resistance] using bounds.2)
    change κ / h ≤ (resistance K t h)⁻¹
    simpa [one_div, inv_div] using ordered
  · have lower : h / B ≤ resistance K t h := by simpa [resistance] using bounds.1
    have ordered := one_div_le_one_div_of_le (div_pos depth high) lower
    change (resistance K t h)⁻¹ ≤ B / h
    simpa [one_div, inv_div] using ordered

include depth positive continuous band in
@[simp] theorem coordinate_bed (t : ℝ) : coordinate h K t h = 1 :=
  div_self (total_pos depth positive continuous band t).ne'

include depth positive continuous band in
theorem coordinate_continuous :
    Continuous (Function.uncurry (coordinate h K)) := by
  have primitive : Continuous (Function.uncurry (resistance K)) :=
    resistance_continuous positive continuous band
  exact primitive.div (primitive.comp (continuous_fst.prodMk continuous_const))
    (fun p => (total_pos depth positive continuous band p.1).ne')

include positive continuous band in
/-- The spatial derivative uses the original value of K. -/
theorem coordinate_depth (t y : ℝ) :
    HasDerivAt (coordinate h K t) (slope h K t y) y := by
  have integrand : Continuous (fun x => (K t x)⁻¹) :=
    (reciprocal_continuous positive continuous band).comp (continuous_const.prodMk continuous_id)
  have derivative := intervalIntegral.integral_hasDerivAt_right
    (integrand.intervalIntegrable (μ := volume) 0 y) integrand.stronglyMeasurable.stronglyMeasurableAtFilter
      integrand.continuousAt
  change HasDerivAt (fun z => resistance K t z / resistance K t h) _ y
  exact (derivative.div_const (resistance K t h)).congr_deriv (by
    simp only [slope, scale, div_eq_mul_inv, mul_comm])

include depth positive continuous band in
theorem slope_pos (t y : ℝ) : 0 < slope h K t y := by
  exact div_pos (inv_pos.mpr (total_pos depth positive continuous band t))
    (positive.trans_le (band t y).1)

include depth positive continuous band in
/-- Positive spatial increments and their upper bound, uniformly in time. -/
theorem coordinate_increment (t : ℝ) {y z : ℝ} (ordered : y ≤ z) :
    κ / (B * h) * (z - y) ≤ coordinate h K t z - coordinate h K t y ∧
    coordinate h K t z - coordinate h K t y ≤ B / (κ * h) * (z - y) := by
  have high : 0 < B := positive.trans_le ((band t 0).1.trans (band t 0).2)
  have integrand : Continuous (fun x => (K t x)⁻¹) :=
    (reciprocal_continuous positive continuous band).comp (continuous_const.prodMk continuous_id)
  have split := intervalIntegral.integral_add_adjacent_intervals
    (integrand.intervalIntegrable (μ := volume) 0 y) (integrand.intervalIntegrable (μ := volume) y z)
  have difference : resistance K t z - resistance K t y = ∫ x in y..z, (K t x)⁻¹ := by
    exact sub_eq_of_eq_add' split.symm
  have step : coordinate h K t z - coordinate h K t y =
      (∫ x in y..z, (K t x)⁻¹) * scale h K t := by
    rw [coordinate, coordinate, ← sub_div, difference, scale, div_eq_mul_inv]
  obtain ⟨lowScale, highScale⟩ := scale_bounds depth positive continuous band t
  obtain ⟨lowIntegral, highIntegral⟩ := integral_bounds positive continuous band t ordered
  have scaleNonnegative : 0 ≤ scale h K t := (div_pos positive depth).le.trans lowScale
  rw [step]
  constructor
  · calc
      _ = ((z - y) / B) * (κ / h) := by field_simp
      _ ≤ ((z - y) / B) * scale h K t :=
        mul_le_mul_of_nonneg_left lowScale (div_nonneg (sub_nonneg.mpr ordered) high.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right lowIntegral scaleNonnegative
  · calc
      _ ≤ ((z - y) / κ) * scale h K t :=
        mul_le_mul_of_nonneg_right highIntegral scaleNonnegative
      _ ≤ ((z - y) / κ) * (B / h) :=
        mul_le_mul_of_nonneg_left highScale (div_nonneg (sub_nonneg.mpr ordered) positive.le)
      _ = _ := by field_simp

include depth positive continuous band in
theorem strictMono_coordinate (t : ℝ) : StrictMono (coordinate h K t) := by
  have high : 0 < B := positive.trans_le ((band t 0).1.trans (band t 0).2)
  intro y z ordered
  have gap := (coordinate_increment depth positive continuous band t ordered.le).1
  exact sub_pos.mp ((mul_pos (div_pos positive (mul_pos high depth)) (sub_pos.mpr ordered)).trans_le gap)

include depth positive continuous band in
theorem coordinate_bijOn (t : ℝ) :
    BijOn (coordinate h K t) (Icc 0 h) (Icc 0 1) := by
  have endpoints := coordinate_bed depth positive continuous band t
  have mono := strictMono_coordinate depth positive continuous band t
  refine ⟨fun y hy => ?_, mono.injective.injOn, ?_⟩
  · exact ⟨by simpa using mono.monotone hy.1, by simpa only [endpoints] using mono.monotone hy.2⟩
  · have slice : Continuous (coordinate h K t) :=
      (coordinate_continuous depth positive continuous band).comp (continuous_const.prodMk continuous_id)
    change Icc (0 : ℝ) 1 ⊆ coordinate h K t '' Icc 0 h
    simpa only [coordinate_surface, endpoints] using intermediate_value_Icc depth.le slice.continuousOn

include depth positive continuous band in
/-- The original depths satisfy the inverse Lipschitz estimate with one constant for every t. -/
theorem inverse_bound (t y z : ℝ) :
    |z - y| ≤ (B * h / κ) * |coordinate h K t z - coordinate h K t y| := by
  have high : 0 < B := positive.trans_le ((band t 0).1.trans (band t 0).2)
  have factor : 0 < κ / (B * h) := div_pos positive (mul_pos high depth)
  have invert : (κ / (B * h))⁻¹ = B * h / κ := inv_div _ _
  have mono := (strictMono_coordinate depth positive continuous band t).monotone
  have forward {u v : ℝ} (ordered : u ≤ v) :
      v - u ≤ (B * h / κ) * (coordinate h K t v - coordinate h K t u) := by
    have orderedGap := (coordinate_increment depth positive continuous band t ordered).1
    rw [← invert, inv_mul_eq_div, le_div_iff₀ factor]
    rwa [mul_comm]
  rcases le_total y z with ordered | ordered
  · rw [abs_of_nonneg (sub_nonneg.mpr ordered), abs_of_nonneg (sub_nonneg.mpr (mono ordered))]
    exact forward ordered
  · rw [abs_sub_comm z y, abs_sub_comm (coordinate h K t z), abs_of_nonneg (sub_nonneg.mpr ordered),
      abs_of_nonneg (sub_nonneg.mpr (mono ordered))]
    exact forward ordered

include depth positive continuous band in
/-- The transformed leading coefficient is uniformly positive on the same layer. -/
theorem diffusivity_lower (t y : ℝ) :
    κ ^ 2 / (B * h ^ 2) ≤ diffusivity h K t y := by
  have high : 0 < B := positive.trans_le ((band t y).1.trans (band t y).2)
  have kval : 0 < K t y := positive.trans_le (band t y).1
  have scaleLow := (scale_bounds depth positive continuous band t).1
  unfold diffusivity
  calc
    _ = (κ / h) ^ 2 / B := by field_simp
    _ ≤ (scale h K t) ^ 2 / B := by gcongr
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) kval (band t y).2


include depth positive continuous band in
theorem diffusivity_continuous : Continuous (Function.uncurry (diffusivity h K)) := by
  have total : Continuous (fun p : ℝ × ℝ => resistance K p.1 h) :=
    (resistance_continuous positive continuous band).comp
    (continuous_fst.prodMk (continuous_const (y := h)))
  have inverse := total.inv₀ fun p => (total_pos depth positive continuous band p.1).ne'
  exact (inverse.pow 2).div continuous fun p => nz positive band p.1 p.2

end Depth

/-- A coefficient constant in depth leaves only the original affine depth map,
even when the coefficient varies with time. -/
theorem spatially_constant (h t y : ℝ) (k : ℝ → ℝ) (depth : 0 < h) (positive : 0 < k t) :
    coordinate h (fun s _ => k s) t y = y / h ∧
      diffusivity h (fun s _ => k s) t y = k t / h ^ 2 := by
  simp only [coordinate, diffusivity, scale, resistance, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  constructor <;> field_simp [depth.ne', positive.ne']

/-- A uniform-in-depth coefficient produces no transformed drift. -/
theorem spatially_constant_time (h t y : ℝ) (k : ℝ → ℝ) (depth : 0 < h)
    (positive : ∀ s, 0 < k s) :
    HasDerivAt (fun s => coordinate h (fun r _ => k r) s y) 0 t := by
  have equal : (fun s => coordinate h (fun r _ => k r) s y) = fun _ => y / h :=
    funext fun s => (spatially_constant h s y k depth (positive s)).1
  rw [equal]
  exact hasDerivAt_const t (y / h)

/-- Integrate the actual time derivative of the reciprocal coefficient. -/
def resistanceRate (K : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..y, fderiv ℝ (fun p : ℝ × ℝ => (K p.1 p.2)⁻¹) (t, z) (1, 0)

/-- The actual time rate of the normalized coordinate, including its denominator. -/
def rate (h : ℝ) (K : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  (resistanceRate K t y * resistance K t h - resistance K t y * resistanceRate K t h) /
    resistance K t h ^ 2

section Time

variable {h κ B : ℝ} {K : ℝ → ℝ → ℝ} (depth : 0 < h) (positive : 0 < κ)
variable (smooth : ContDiff ℝ ∞ (Function.uncurry K)) (band : ∀ t y, K t y ∈ Icc κ B)

include positive smooth band in
private theorem reciprocal_smooth :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => (K p.1 p.2)⁻¹) :=
  smooth.inv fun p => nz positive band p.1 p.2

include positive smooth band in
private theorem reciprocal_rate_continuous :
    Continuous (fun p : ℝ × ℝ => fderiv ℝ (fun s : ℝ × ℝ => (K s.1 s.2)⁻¹) p (1, 0)) := by
  have differentiable : ContDiff ℝ ∞
      (fun p : ℝ × ℝ => fderiv ℝ (fun s : ℝ × ℝ => (K s.1 s.2)⁻¹) p (1, 0)) :=
    ((reciprocal_smooth positive smooth band).fderiv_right (by simp)).clm_apply contDiff_const
  exact differentiable.continuous

include positive smooth band in
theorem resistance_time (t y : ℝ) :
    HasDerivAt (fun s => resistance K s y) (resistanceRate K t y) t := by
  let invK (s z : ℝ) := (K s z)⁻¹
  let invRate (s z : ℝ) := fderiv ℝ (Function.uncurry invK) (s, z) (1, 0)
  have invCont : Continuous (Function.uncurry invK) := (reciprocal_smooth positive smooth band).continuous
  have rateCont : Continuous (Function.uncurry invRate) := reciprocal_rate_continuous positive smooth band
  have diff (s z : ℝ) : HasDerivAt (fun a => invK a z) (invRate s z) s := by
    have pair : HasDerivAt (fun a : ℝ => (a, z)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
    exact ((reciprocal_smooth positive smooth band).differentiable (by simp)).differentiableAt
      |>.hasFDerivAt.comp_hasDerivAt s pair
  have hood : Icc (t - 1) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨bound, bounded⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (f := Function.uncurry invRate) (s := Icc (t - 1) (t + 1) ×ˢ uIcc 0 y) rateCont.continuousOn
  have invSlice (s : ℝ) : Continuous (invK s) := invCont.comp (continuous_const.prodMk continuous_id)
  have rateSlice (s : ℝ) : Continuous (invRate s) := rateCont.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := invK) (F' := invRate) (bound := fun _ => bound) (a := 0) (b := y) hood
    (Eventually.of_forall fun s => (invSlice s).aestronglyMeasurable)
    ((invSlice t).intervalIntegrable 0 y) (rateSlice t).aestronglyMeasurable
    (Eventually.of_forall fun z hz s hs => bounded (s, z) ⟨hs, uIoc_subset_uIcc hz⟩)
    intervalIntegrable_const (Eventually.of_forall fun z _ s _ => diff s z)).2

include depth positive smooth band in
theorem coordinate_time (t y : ℝ) :
    HasDerivAt (fun s => coordinate h K s y) (rate h K t y) t :=
  (resistance_time positive smooth band t y).div (resistance_time positive smooth band t h)
    (total_pos depth positive smooth.continuous band t).ne'

@[simp] theorem rate_surface (h : ℝ) (K : ℝ → ℝ → ℝ) (t : ℝ) :
    rate h K t 0 = 0 := by
  simp [rate, resistance, resistanceRate]

include depth positive smooth band in
theorem rate_continuous :
    Continuous (Function.uncurry (rate h K)) := by
  have value : Continuous (Function.uncurry (resistance K)) :=
    resistance_continuous positive smooth.continuous band
  have rateY : Continuous (Function.uncurry (resistanceRate K)) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ := volume) (a₀ := 0)
      (f := fun t z => fderiv ℝ (fun p : ℝ × ℝ => (K p.1 p.2)⁻¹) (t, z) (1, 0))
      (reciprocal_rate_continuous positive smooth band)
  have total : Continuous (fun p : ℝ × ℝ => resistance K p.1 h) :=
    value.comp (continuous_fst.prodMk continuous_const)
  have totalRate : Continuous (fun p : ℝ × ℝ => resistanceRate K p.1 h) :=
    rateY.comp (continuous_fst.prodMk continuous_const)
  exact ((rateY.mul total).sub (value.mul totalRate)).div (total.pow 2)
    (fun p => pow_ne_zero _ (total_pos depth positive smooth.continuous band p.1).ne')

end Time

/-- Pull a normalized solution or coefficient back to its original depth. -/
def pullback (h : ℝ) (K Z : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  Z t (coordinate h K t y)

/-- The spatial derivative of the pulled-back solution. -/
def pullbackSlope (h : ℝ) (K Zx : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  pullback h K Zx t y * slope h K t y

/-- The time derivative includes motion of the normalized coordinate. -/
def pullbackRate (h : ℝ) (K Zt Zx : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  pullback h K Zt t y + pullback h K Zx t y * rate h K t y

section Pullback

variable {h T κ B : ℝ} {K Z Zt Zx Zxx : ℝ → ℝ → ℝ} (depth : 0 < h) (positive : 0 < κ)
variable (continuous : Continuous (Function.uncurry K))
variable (band : ∀ t y, K t y ∈ Icc κ B)

include depth positive continuous band in
theorem pullback_depth (t y : ℝ)
    (normalized : HasDerivWithinAt (Z t) (Zx t (coordinate h K t y))
      (Icc 0 1) (coordinate h K t y)) :
    HasDerivWithinAt (pullback h K Z t) (pullbackSlope h K Zx t y) (Icc 0 h) y :=
  normalized.comp y (coordinate_depth (h := h) positive continuous band t y).hasDerivWithinAt
    (coordinate_bijOn depth positive continuous band t).mapsTo

omit continuous in
include depth positive band in
theorem pullback_time (smooth : ContDiff ℝ ∞ (Function.uncurry K)) (t y : ℝ)
    (hy : y ∈ Icc 0 h)
    (normalized : HasFDerivWithinAt (Function.uncurry Z)
      (Zt t (coordinate h K t y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Zx t (coordinate h K t y) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Icc 0 T ×ˢ Icc 0 1) (t, coordinate h K t y)) :
    HasDerivWithinAt (fun s => pullback h K Z s y) (pullbackRate h K Zt Zx t y) (Icc 0 T) t := by
  have path : HasDerivAt (fun s => (s, coordinate h K s y)) (1, rate h K t y) t :=
    (hasDerivAt_id t).prodMk (coordinate_time depth positive smooth band t y)
  have fits : MapsTo (fun s => (s, coordinate h K s y)) (Icc 0 T) (Icc 0 T ×ˢ Icc 0 1) :=
    fun s hs => ⟨hs, (coordinate_bijOn depth positive smooth.continuous band s).mapsTo hy⟩
  simpa [pullback, pullbackRate, Function.comp_def] using
    normalized.comp_hasDerivWithinAt t path.hasDerivWithinAt fits

include positive band in
/-- The conservative flux cancels the reciprocal coefficient exactly. -/
theorem pullback_flux (t y : ℝ) :
    DriftNearUniformPDE.flux K (pullbackSlope h K Zx) t y =
      scale h K t * pullback h K Zx t y := by
  unfold DriftNearUniformPDE.flux pullbackSlope slope
  field_simp [nz positive band t y]

include positive continuous band in
/-- The derivative of the original divergence flux uses only the transformed
second-order coefficient and the actual second normalized derivative. -/
theorem pullback_divergence (t y : ℝ)
    (normalized : HasDerivAt (Zx t) (Zxx t (coordinate h K t y)) (coordinate h K t y)) :
    HasDerivAt (DriftNearUniformPDE.flux K (pullbackSlope h K Zx) t)
      (diffusivity h K t y * pullback h K Zxx t y) y := by
  have flux : DriftNearUniformPDE.flux K (pullbackSlope h K Zx) t =
      fun d => scale h K t * pullback h K Zx t d :=
    funext (pullback_flux (h := h) (Zx := Zx) positive band t)
  rw [flux]
  have chained := (normalized.comp y (coordinate_depth (h := h) positive continuous band t y)).const_mul
    (scale h K t)
  exact chained.congr_deriv (by simp only [diffusivity, slope, pullback]; ring)

include positive continuous band in
theorem pullback_equation {F : ℝ → ℝ → ℝ} (t y : ℝ)
    (normalized : HasDerivAt (Zx t) (Zxx t (coordinate h K t y)) (coordinate h K t y))
    (equation : pullback h K Zt t y = diffusivity h K t y * pullback h K Zxx t y -
      rate h K t y * pullback h K Zx t y + F t y) :
    HasDerivAt (DriftNearUniformPDE.flux K (pullbackSlope h K Zx) t)
      (pullbackRate h K Zt Zx t y - F t y) y :=
  (pullback_divergence (h := h) positive continuous band t y normalized).congr_deriv (by
    unfold pullbackRate
    rw [equation]
    ring)

end Pullback

end
end Navier.Semantics.DriftNearUniformCoordinate

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.coordinate_surface_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.coordinate_surface_time
/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.coordinate_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.coordinate_bijOn
/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.inverse_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.inverse_bound
/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.diffusivity_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.diffusivity_lower
/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.coordinate_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.coordinate_time
/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.pullback_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.pullback_equation

/-- info: 'Navier.Semantics.DriftNearUniformCoordinate.spatially_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoordinate.spatially_constant_time
