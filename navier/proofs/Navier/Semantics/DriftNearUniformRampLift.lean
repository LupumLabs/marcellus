import Navier.Semantics.DriftNearUniformRamp
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The affine boundary lift for the original prescribed ramp reduces the
strong evolution to a forced problem with homogeneous mixed boundaries. -/

namespace Navier.Semantics.DriftNearUniformRampLift

open Set
open DriftNearUniformPDE (SmoothConservative flux)
open DriftNearUniformRamp (SmoothRampSolvable)
open scoped ContDiff

set_option autoImplicit false

noncomputable section

/-- Physical surface slope magnitude of the affine lift. -/
def liftFactor (T qEnd : ℝ) (K : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (qEnd * t / T) / K t 0

/-- The affine velocity with the original prescribed conormal and zero bed. -/
def lift (h T qEnd : ℝ) (K : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  (qEnd * t / T) * (h - y) / K t 0

theorem lift_eq_factor (h T qEnd : ℝ) (K : ℝ → ℝ → ℝ) (t y : ℝ) :
    lift h T qEnd K t y = liftFactor T qEnd K t * (h - y) := by
  unfold lift liftFactor
  ring

/-- Depth derivative of the original physical lift. -/
def liftSlope (T qEnd : ℝ) (K : ℝ → ℝ → ℝ) (t _y : ℝ) : ℝ :=
  -liftFactor T qEnd K t

/-- Time derivative of the original physical lift. -/
def liftRate (h T qEnd : ℝ) (K : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  deriv (liftFactor T qEnd K) t * (h - y)

/-- The volume forcing in the homogeneous problem for the velocity minus the lift. -/
def liftForcing (h T qEnd : ℝ) (K : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  deriv (K t) y * liftSlope T qEnd K t y - liftRate h T qEnd K t y

@[simp] theorem lift_initial (h T qEnd : ℝ) (K : ℝ → ℝ → ℝ) (y : ℝ) :
    lift h T qEnd K 0 y = 0 := by
  simp [lift]

@[simp] theorem lift_bed (h T qEnd : ℝ) (K : ℝ → ℝ → ℝ) (t : ℝ) :
    lift h T qEnd K t h = 0 := by
  simp [lift]

/-- The sign is the inward-depth conormal of the original problem. -/
theorem lift_surface {T qEnd t : ℝ} {K : ℝ → ℝ → ℝ} (nonzero : K t 0 ≠ 0) :
    flux K (liftSlope T qEnd K) t 0 = -(qEnd * t / T) := by
  unfold flux liftSlope liftFactor
  rw [mul_neg, mul_comm (K t 0), div_mul_cancel₀ _ nonzero]

/-- The forcing is compatible with zero rate at the initial absorbing bed. -/
theorem liftForcing_initial_bed (h T qEnd : ℝ) (K : ℝ → ℝ → ℝ) :
    liftForcing h T qEnd K 0 h = 0 := by
  simp [liftForcing, liftSlope, liftFactor, liftRate]

section SmoothLift

variable {K : ℝ → ℝ → ℝ} {h T qEnd : ℝ}
variable (smooth : ContDiff ℝ ∞ (Function.uncurry K)) (surface : ∀ t, K t 0 ≠ 0)

include smooth surface

private theorem factor_contDiff : ContDiff ℝ ∞ (liftFactor T qEnd K) := by
  have denominator : ContDiff ℝ ∞ (fun t => K t 0) :=
    smooth.comp (contDiff_prodMk_left (0 : ℝ))
  have numerator : ContDiff ℝ ∞ (fun t : ℝ => qEnd * t / T) := by fun_prop
  exact numerator.div denominator surface

private theorem rate_contDiff : ContDiff ℝ ∞ (Function.uncurry (liftRate h T qEnd K)) :=
  (((contDiff_infty_iff_deriv.mp (factor_contDiff (T := T) (qEnd := qEnd) smooth surface)).2).comp
    contDiff_fst).mul (contDiff_const.sub contDiff_snd)

private theorem lift_contDiff : ContDiff ℝ ∞ (Function.uncurry (lift h T qEnd K)) := by
  have equal : Function.uncurry (lift h T qEnd K) =
      fun p => liftFactor T qEnd K p.1 * (h - p.2) := funext fun p => lift_eq_factor h T qEnd K p.1 p.2
  rw [equal]
  exact ((factor_contDiff (T := T) (qEnd := qEnd) smooth surface).comp contDiff_fst).mul
    (contDiff_const.sub contDiff_snd)

private theorem slope_contDiff : ContDiff ℝ ∞ (Function.uncurry (liftSlope T qEnd K)) :=
  ((factor_contDiff (T := T) (qEnd := qEnd) smooth surface).comp contDiff_fst).neg

/-- Actual time derivative, with the surface coefficient retained in the quotient. -/
theorem lift_time_derivative (t y : ℝ) :
    HasDerivAt (fun s => lift h T qEnd K s y) (liftRate h T qEnd K t y) t := by
  simp only [lift_eq_factor]
  exact (((factor_contDiff (T := T) (qEnd := qEnd) smooth surface).differentiable
    (by simp)).differentiableAt.hasDerivAt).mul_const (h - y)

omit smooth surface in
/-- Actual depth derivative of the affine lift. -/
theorem lift_depth_derivative (t y : ℝ) :
    HasDerivAt (lift h T qEnd K t) (liftSlope T qEnd K t y) y := by
  have rate := ((hasDerivAt_const y h).sub (hasDerivAt_id y)).const_mul (liftFactor T qEnd K t)
  have equal : lift h T qEnd K t = fun z => liftFactor T qEnd K t * (h - z) :=
    funext (lift_eq_factor h T qEnd K t)
  rw [equal]
  simpa only [liftSlope, Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one] using rate

private theorem mixed_time_derivative (t y : ℝ) :
    HasDerivAt (fun s => liftSlope T qEnd K s y) (-deriv (liftFactor T qEnd K) t) t :=
  (((factor_contDiff (T := T) (qEnd := qEnd) smooth surface).differentiable
    (by simp)).differentiableAt.hasDerivAt).neg

omit smooth surface in
private theorem mixed_depth_derivative (t y : ℝ) :
    HasDerivAt (liftRate h T qEnd K t) (-deriv (liftFactor T qEnd K) t) y := by
  have rate := ((hasDerivAt_const y h).sub (hasDerivAt_id y)).const_mul (deriv (liftFactor T qEnd K) t)
  have actual : HasDerivAt (fun z => deriv (liftFactor T qEnd K) t * (h - z))
      (-deriv (liftFactor T qEnd K) t) y := by
    simpa only [Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one] using rate
  exact actual

omit surface in
private theorem coefficient_depth (t y : ℝ) :
    HasDerivAt (K t) (deriv (K t) y) y :=
  (((smooth.comp (contDiff_prodMk_right t)).differentiable (by simp)).differentiableAt).hasDerivAt

omit surface in
theorem lift_flux_derivative (t y : ℝ) :
    HasDerivAt (flux K (liftSlope T qEnd K) t)
      (liftRate h T qEnd K t y + liftForcing h T qEnd K t y) y := by
  have derivative : HasDerivAt (flux K (liftSlope T qEnd K) t)
      (deriv (K t) y * liftSlope T qEnd K t y) y :=
    (coefficient_depth smooth t y).mul_const (-liftFactor T qEnd K t)
  refine derivative.congr_deriv ?_
  unfold liftForcing
  ring

/-- Exact forcing identity for the same original coefficient and lift. -/
theorem liftForcing_eq_derivatives (t y : ℝ) :
    liftForcing h T qEnd K t y =
      deriv (flux K (liftSlope T qEnd K) t) y - deriv (fun s => lift h T qEnd K s y) t := by
  rw [(lift_flux_derivative (h := h) smooth t y).deriv,
    (lift_time_derivative smooth surface t y).deriv]
  ring

omit surface in
private theorem coefficient_depth_eq (t y : ℝ) :
    deriv (K t) y = fderiv ℝ (Function.uncurry K) (t, y) (0, 1) := by
  have pair : HasDerivAt (fun s : ℝ => (t, s)) (0, 1) y :=
    (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
  exact ((smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt y pair).deriv

/-- The homogeneous problem has smooth forcing from the generated smooth coefficient. -/
theorem liftForcing_contDiff : ContDiff ℝ ∞ (Function.uncurry (liftForcing h T qEnd K)) := by
  have depthDiff : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry K) p (0, 1)) :=
    (smooth.fderiv_right (by simp)).clm_apply contDiff_const
  have contact : Function.uncurry (liftForcing h T qEnd K) =
      fun p => fderiv ℝ (Function.uncurry K) p (0, 1) * liftSlope T qEnd K p.1 p.2 -
        liftRate h T qEnd K p.1 p.2 := by
    funext p
    change deriv (K p.1) p.2 * _ - _ = _
    rw [coefficient_depth_eq smooth]
  rw [contact]
  exact (depthDiff.mul (slope_contDiff (T := T) (qEnd := qEnd) smooth surface)).sub
    (rate_contDiff (h := h) smooth surface)

end SmoothLift

/-- The exact strong homogeneous problem after subtracting the physical lift.
Mixed derivatives enter only where the original flux sign proof uses them. -/
structure SmoothHomogeneous (h T : ℝ) (W Wt Wy Wty K F : ℝ → ℝ → ℝ) : Prop where
  velocity : ContinuousOn (Function.uncurry W) (Icc 0 T ×ˢ Icc 0 h)
  rate : ContinuousOn (Function.uncurry Wt) (Icc 0 T ×ˢ Icc 0 h)
  slope : ContinuousOn (Function.uncurry Wy) (Icc 0 T ×ˢ Icc 0 h)
  initial : ∀ y ∈ Icc 0 h, W 0 y = 0
  bed : ∀ t ∈ Icc 0 T, W t h = 0
  timeDeriv : ∀ t ∈ Ioc 0 T, ∀ y ∈ Icc 0 h,
    HasDerivWithinAt (fun s => W s y) (Wt t y) (Icc 0 T) t
  depthDeriv : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 h, HasDerivWithinAt (W t) (Wy t y) (Icc 0 h) y
  surface : ∀ t ∈ Ioc 0 T, Wy t 0 = 0
  equation : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (flux K Wy t) (Wt t y - F t y) y
  timeSlope : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h,
    HasDerivWithinAt (fun s => Wy s y) (Wty t y) (Icc 0 T) t
  depthRate : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (Wt t) (Wty t y) y

/-- Add back the affine lift, restoring the original ramp, flux and both
realizations of the actual mixed velocity derivative. -/
theorem original_of_homogeneous {h T qEnd : ℝ} {W Wt Wy Wty K : ℝ → ℝ → ℝ}
    (smooth : ContDiff ℝ ∞ (Function.uncurry K)) (surface : ∀ t, K t 0 ≠ 0)
    (homogeneous : SmoothHomogeneous h T W Wt Wy Wty K (liftForcing h T qEnd K)) :
    ∃ V Vt Vy Vty : ℝ → ℝ → ℝ,
      SmoothConservative h T V Vt Vy K (fun t => qEnd * t / T) ∧
      ContinuousOn (Function.uncurry Vy) (Icc 0 T ×ˢ Icc 0 h) ∧
      (∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h,
        HasDerivWithinAt (fun s => Vy s y) (Vty t y) (Icc 0 T) t) ∧
      (∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (Vt t) (Vty t y) y) := by
  let V (t y : ℝ) := W t y + lift h T qEnd K t y
  let Vt (t y : ℝ) := Wt t y + liftRate h T qEnd K t y
  let Vy (t y : ℝ) := Wy t y + liftSlope T qEnd K t y
  let Vty (t y : ℝ) := Wty t y - deriv (liftFactor T qEnd K) t
  have continuousSlope : ContinuousOn (Function.uncurry Vy) (Icc 0 T ×ˢ Icc 0 h) :=
    homogeneous.slope.add (slope_contDiff (T := T) (qEnd := qEnd) smooth surface).continuous.continuousOn
  refine ⟨V, Vt, Vy, Vty, ?_, continuousSlope, ?_, ?_⟩
  · refine {
      velocity := homogeneous.velocity.add (lift_contDiff smooth surface).continuous.continuousOn
      rate := homogeneous.rate.add (rate_contDiff smooth surface).continuous.continuousOn
      continuousFlux := smooth.continuous.continuousOn.mul continuousSlope
      initial := fun y hy => by simp only [V, homogeneous.initial y hy, lift_initial, add_zero]
      bed := fun t ht => by simp only [V, homogeneous.bed t ht, lift_bed, add_zero]
      timeDeriv := fun t ht y hy => (homogeneous.timeDeriv t ht y hy).add
        (lift_time_derivative smooth surface t y).hasDerivWithinAt
      depthDeriv := fun t ht y hy => (homogeneous.depthDeriv t ht y hy).add
        (lift_depth_derivative t y).hasDerivWithinAt
      surface := ?_
      equation := ?_
    }
    · intro t ht
      change K t 0 * (Wy t 0 + liftSlope T qEnd K t 0) = _
      rw [homogeneous.surface t ht, zero_add]
      exact lift_surface (surface t)
    · intro t ht y hy
      have formula : flux K Vy t = flux K Wy t + flux K (liftSlope T qEnd K) t := by
        funext z
        simp only [flux, Vy, Pi.add_apply, mul_add]
      rw [formula]
      refine ((homogeneous.equation t ht y hy).add
        (lift_flux_derivative (h := h) (T := T) (qEnd := qEnd) smooth t y)).congr_deriv ?_
      unfold Vt
      ring
  · intro t ht y hy
    have formula : (fun s => Vy s y) = (fun s => Wy s y) + fun s => liftSlope T qEnd K s y := rfl
    rw [formula]
    simpa only [Vty, sub_eq_add_neg] using
      (homogeneous.timeSlope t ht y hy).add (mixed_time_derivative smooth surface t y).hasDerivWithinAt
  · intro t ht y hy
    have formula : Vt t = Wt t + liftRate h T qEnd K t := rfl
    rw [formula]
    simpa only [Vty, sub_eq_add_neg] using
      (homogeneous.depthRate t ht y hy).add (mixed_depth_derivative t y)

/-- Exact reduction of the original smooth solvability obligation. -/
theorem smoothRampSolvable_of_homogeneous {h T κ B qEnd : ℝ} (positive : 0 < κ)
    (solve : ∀ K : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry K) →
      (∀ t y, K t y ∈ Icc κ B) →
      ∃ W Wt Wy Wty : ℝ → ℝ → ℝ, SmoothHomogeneous h T W Wt Wy Wty K (liftForcing h T qEnd K)) :
    SmoothRampSolvable h T κ B qEnd := by
  intro K smooth band
  obtain ⟨W, Wt, Wy, Wty, homogeneous⟩ := solve K smooth band
  exact original_of_homogeneous smooth (fun t => (positive.trans_le (band t 0).1).ne') homogeneous

end
end Navier.Semantics.DriftNearUniformRampLift

/-- info: 'Navier.Semantics.DriftNearUniformRampLift.liftForcing_eq_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformRampLift.liftForcing_eq_derivatives

/-- info: 'Navier.Semantics.DriftNearUniformRampLift.liftForcing_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformRampLift.liftForcing_contDiff

/-- info: 'Navier.Semantics.DriftNearUniformRampLift.smoothRampSolvable_of_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformRampLift.smoothRampSolvable_of_homogeneous
