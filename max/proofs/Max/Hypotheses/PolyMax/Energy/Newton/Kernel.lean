import Max.Hypotheses.PolyMax.Energy.Ratio.Smooth

/-! # Smooth Newton kernels and their derivatives in three dimensions -/

namespace Max.Hypotheses.PolyMax.Energy.Newton

open Filter Topology Laplacian
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ε : ℝ}

def kernel (x : Space) (ε : ℝ) (y : Space) : ℝ := (Real.sqrt (‖y-x‖^2 + ε^2))⁻¹

theorem nonneg (x : Space) (ε : ℝ) (y : Space) : 0 ≤ kernel x ε y :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem smooth (x : Space) (hε : 0 < ε) : ContDiff ℝ 2 (kernel x ε) := by
  have h : ContDiff ℝ 2 (fun y : Space => ‖y-x‖^2 + ε^2) :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const
  exact (h.sqrt (by intro y; positivity)).inv (by intro y; positivity)

theorem le_inv (x : Space) (hε : 0 < ε) (y : Space) : kernel x ε y ≤ ε⁻¹ := by
  rw [kernel, ← one_div, ← one_div ε]
  exact one_div_le_one_div_of_le hε ((Real.sqrt_sq hε.le).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))))

theorem mul_le_one (x : Space) (hε : 0 < ε) (y : Space) :
    ‖y-x‖ * kernel x ε y ≤ 1 := by
  rw [kernel, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε)))

theorem gradient (x : Space) (hε : 0 < ε) (y : Space) :
    HasGradientAt (kernel x ε) ((-(kernel x ε y)^3) • (y-x)) y := by
  have d := (((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).norm_sq.add_const (ε^2)).sqrt
    (by change ‖y-x‖^2 + ε^2 ≠ 0; positivity)
  have h : 0 < Real.sqrt (‖y-x‖^2 + ε^2) := by positivity
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! (hasDerivAt_inv h.ne').comp_hasFDerivAt y d using 1
  ext v
  simp [kernel]
  ring

theorem laplacian_kernel (x : Space) (hε : 0 < ε) (y : Space) :
    (Δ (kernel x ε)) y = -3 * ε^2 / (Real.sqrt (‖y-x‖^2 + ε^2))^5 := by
  have h := gradient x hε y
  have h' := ((hasDerivAt_pow 3 (kernel x ε y)).neg)
  have a := Ratio.compose_gradient h' h
  have b : DifferentiableAt ℝ (fun z : Space => z-x) y := differentiableAt_id.sub_const x
  have d : ∀ᶠ z in 𝓝 y, HasGradientAt (kernel x ε) ((-(kernel x ε z)^3) • (z-x)) z :=
    Eventually.of_forall (gradient x hε)
  erw [laplacian_gradient d (a.differentiableAt.smul b), Ratio.trace_smul a b]
  have id : fderiv ℝ (fun z : Space => z-x) y = ContinuousLinearMap.id ℝ Space :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).fderiv
  rw [id, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [Function.comp_apply, Pi.neg_apply,
    show (ContinuousLinearMap.id ℝ Space).toLinearMap = LinearMap.id by rfl, Curvature.tr,
    LinearMap.trace_id, Space, finrank_euclideanSpace_fin, Nat.cast_ofNat, Nat.reduceSub, kernel]
  have hr : 0 < Real.sqrt (‖y-x‖^2 + ε^2) := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (show 0 ≤ ‖y-x‖^2 + ε^2 by positivity)]

theorem laplacian_kernel_rpow (x : Space) (hε : 0 < ε) (y : Space) :
    (Δ (kernel x ε)) y = -3 * ε^2 / (‖y-x‖^2 + ε^2) ^ (5/2 : ℝ) := by
  rw [laplacian_kernel x hε, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem far (x : Space) (hε : 0 < ε) :
    Tendsto (kernel x ε) (cocompact Space) (𝓝 0) := by
  have h := tendsto_dist_right_cocompact_atTop x
  refine squeeze_zero' (Eventually.of_forall (nonneg x ε)) ?_ h.inv_tendsto_atTop
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with y hy
  change kernel x ε y ≤ (dist y x)⁻¹
  rw [← one_div, le_div_iff₀ hy, dist_eq_norm, mul_comm]
  exact mul_le_one x hε y

theorem deriv_far (x : Space) (hε : 0 < ε) :
    Tendsto (fun y => ‖y‖ * ‖fderiv ℝ (kernel x ε) y‖) (cocompact Space) (𝓝 0) := by
  have h := far x hε
  have v := h.add ((h.pow 2).const_mul ‖x‖)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at v
  refine squeeze_zero (fun _ => by positivity) (fun y => ?_) v
  rw [(gradient x hε y).hasFDerivAt.fderiv, LinearIsometryEquiv.norm_map, norm_smul,
    norm_neg, norm_pow, Real.norm_of_nonneg (nonneg x ε y)]
  have a := nonneg x ε y
  have b := mul_le_one x hε y
  calc
    _ = (‖y‖ * kernel x ε y) * (‖y-x‖ * kernel x ε y) * kernel x ε y := by ring
    _ ≤ (1 + ‖x‖ * kernel x ε y) * 1 * kernel x ε y := by
      gcongr
      exact (mul_le_mul_of_nonneg_right (norm_le_norm_sub_add y x) a).trans
        (by rw [add_mul]; gcongr)
    _ = _ := by ring

end
end Max.Hypotheses.PolyMax.Energy.Newton
