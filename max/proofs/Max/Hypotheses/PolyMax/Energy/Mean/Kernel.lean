import Max.Hypotheses.PolyMax.Energy.Mean.Kernel.Profile
import Max.Hypotheses.PolyMax.Energy.Ratio.Smooth
import Max.Hypotheses.PolyMax.Energy.Weighted.Basic

/-! # Local means from a smooth inverse-distance test

This C² kernel agrees with inverse distance outside its smoothing ball.
Its negative Laplacian is a nonnegative, compactly supported quadratic
weight. Both estimates at infinity needed for flux tests hold globally.
-/

namespace Max.Hypotheses.PolyMax.Energy.Mean

open Filter Topology Laplacian
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {r : ℝ}

private theorem kernel_eq (x : Space) (hr : 0 < r) :
    kernel x r = Profile.value r ∘ (fun y => ‖y-x‖^2) := by
  ext y
  rw [kernel, dist_comm, dist_eq_norm, Function.comp_apply, Profile.value]
  simp only [sq_le_sq₀ (norm_nonneg _) hr.le, Real.sqrt_sq (norm_nonneg _)]

theorem smooth (x : Space) (hr : 0 < r) : ContDiff ℝ 2 (kernel x r) := by
  rw [kernel_eq x hr]
  exact (Profile.smooth hr).comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)

private theorem sq_gradient (x y : Space) :
    HasGradientAt (fun z => ‖z-x‖^2) ((2:ℝ) • (y-x)) y := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).norm_sq using 1
  ext v
  simp

theorem gradient (x : Space) (hr : 0 < r) (y : Space) :
    HasGradientAt (kernel x r) ((2 * Profile.slope r (‖y-x‖^2)) • (y-x)) y := by
  rw [kernel_eq x hr, mul_comm, ← smul_smul]
  exact Ratio.compose_gradient (Profile.value_deriv hr _) (sq_gradient x y)

private theorem radial_laplacian (x : Space) (hr : 0 < r) (y : Space) :
    (Δ (kernel x r)) y =
      6 * Profile.slope r (‖y-x‖^2) + 4 * Profile.second r (‖y-x‖^2) * ‖y-x‖^2 := by
  have a := Ratio.compose_gradient (f := fun z => ‖z-x‖^2) (x := y)
    ((Profile.slope_deriv hr (‖y-x‖^2)).const_mul 2)
    (sq_gradient x y)
  have b : DifferentiableAt ℝ (fun z : Space => z-x) y := differentiableAt_id.sub_const x
  have d : ∀ᶠ z in 𝓝 y, HasGradientAt (kernel x r)
      ((2 * Profile.slope r (‖z-x‖^2)) • (z-x)) z := Eventually.of_forall (gradient x hr)
  erw [laplacian_gradient d (a.differentiableAt.smul b), Ratio.trace_smul a b]
  have id : fderiv ℝ (fun z : Space => z-x) y = ContinuousLinearMap.id ℝ Space :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).fderiv
  rw [id, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [Function.comp_apply,
    show (ContinuousLinearMap.id ℝ Space).toLinearMap = LinearMap.id by rfl, Curvature.tr,
    LinearMap.trace_id, Space, finrank_euclideanSpace_fin, Nat.cast_ofNat]
  ring

theorem laplacian_kernel (x : Space) (hr : 0 < r) (y : Space) :
    (Δ (kernel x r)) y = -weight x r y := by
  rw [radial_laplacian x hr y, Profile.slope, Profile.second]
  by_cases h : ‖y-x‖ ≤ r
  · have e := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [if_pos e, max_eq_right e, Real.sqrt_sq hr.le, weight, dist_comm, dist_eq_norm,
      max_eq_left (sub_nonneg.mpr ((div_le_one (by positivity : 0 < r^2)).mpr e))]
    field_simp
    ring
  · have d := lt_of_not_ge h
    have e := pow_lt_pow_left₀ d hr.le (by decide : (2:ℕ) ≠ 0)
    have nz := hr.trans d
    rw [if_neg e.not_ge, max_eq_left e.le, Real.sqrt_sq (norm_nonneg _),
      weight_eq_zero x hr y (by rw [dist_comm, dist_eq_norm]; exact d.le)]
    field_simp
    ring

theorem far (x : Space) (hr : 0 < r) :
    Tendsto (kernel x r) (cocompact Space) (𝓝 0) := by
  have d := tendsto_dist_right_cocompact_atTop x
  apply d.inv_tendsto_atTop.congr'
  filter_upwards [d.eventually (eventually_ge_atTop r)] with y hy
  rw [outside x hr y (by rwa [dist_comm]), dist_comm, one_div]
  rfl

theorem deriv_far (x : Space) (hr : 0 < r) :
    Tendsto (fun y => ‖y‖ * ‖fderiv ℝ (kernel x r) y‖) (cocompact Space) (𝓝 0) := by
  have d := tendsto_dist_right_cocompact_atTop x
  have z := d.inv_tendsto_atTop
  have lim := z.add ((z.pow 2).const_mul ‖x‖)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at lim
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ lim
  filter_upwards [d.eventually (eventually_gt_atTop r)] with y hy
  change r < dist y x at hy
  rw [dist_eq_norm] at hy
  have e := pow_lt_pow_left₀ hy hr.le (by decide : (2:ℕ) ≠ 0)
  have nz := hr.trans hy
  have neg : 2 * (-1 / (2 * ‖y-x‖^3)) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  rw [(gradient x hr y).hasFDerivAt.fderiv, LinearIsometryEquiv.norm_map, norm_smul,
    Profile.slope, if_neg e.not_ge, Real.sqrt_sq (norm_nonneg _),
    Real.norm_eq_abs, abs_of_neg neg]
  change _ ≤ (dist y x)⁻¹ + ‖x‖ * (dist y x)⁻¹ ^ 2
  rw [dist_eq_norm]
  field_simp
  linarith [norm_le_norm_sub_add y x]

theorem kernel_weight {n : ℕ} (p : Fin n → Space) (x : Space) (hr : 0 < r) :
    Flux.Weight p (kernel x r) 0 :=
  Flux.weight_of_smooth p (smooth x hr) (nonneg x hr) (far x hr) (deriv_far x hr)

end
end Max.Hypotheses.PolyMax.Energy.Mean
