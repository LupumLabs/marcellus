import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Pointwise projection estimates for the anisotropic gradient symbol.
The relative frequency ratio controls the approximation, even for moving modes. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.MixedScale

noncomputable section

abbrev Fiber := EuclideanSpace ℝ (Fin 2)

def normal (ξ η : ℝ) : Fiber := !₂[ξ, η]

/-- The physical gradient line takes the already rescaled tangential frequency. -/
abbrev weakFiber (ξ η : ℝ) : Submodule ℝ Fiber := ℝ ∙ normal ξ η

private theorem normal_norm_sq (ξ η : ℝ) : ‖normal ξ η‖ ^ 2 = ξ ^ 2 + η ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two, normal]

private theorem inner_normal (ξ η : ℝ) (u : Fiber) :
    inner ℝ (normal ξ η) u = ξ * u 0 + η * u 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, normal, mul_comm]

/-- The squared error symbol is scalar on the two vector components. -/
theorem weakFiber_error_sq {ξ η : ℝ} (h : 0 < ξ ^ 2 + η ^ 2) (u : Fiber) :
    ‖(weakFiber ξ η).starProjection u - (weakFiber 1 0).starProjection u‖ ^ 2 =
      (η ^ 2 / (ξ ^ 2 + η ^ 2)) * ‖u‖ ^ 2 := by
  rw [Submodule.starProjection_singleton, Submodule.starProjection_singleton,
    normal_norm_sq, normal_norm_sq, inner_normal, inner_normal]
  simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, zero_pow (by decide : 2 ≠ 0),
    add_zero, div_one, one_mul, zero_mul]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, WithLp.ofLp_sub,
    WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, normal,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero, sub_zero]
  field_simp [h.ne']
  ring

/-- A relative angular cutoff controls the error uniformly over the retained fibers. -/
theorem weakFiber_error_sq_le {ξ η ρ : ℝ} (h : 0 < ξ ^ 2 + η ^ 2) (hρ : 0 ≤ ρ)
    (hband : |η| ≤ ρ * |ξ|) (u : Fiber) :
    ‖(weakFiber ξ η).starProjection u - (weakFiber 1 0).starProjection u‖ ^ 2 ≤
      (ρ ^ 2 / (1 + ρ ^ 2)) * ‖u‖ ^ 2 := by
  rw [weakFiber_error_sq h]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  apply (div_le_div_iff₀ h (by positivity)).2
  have hs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hρ (abs_nonneg _))).2 hband
  rw [mul_pow, sq_abs, sq_abs] at hs
  nlinarith

/-- For shrinking scale `1/k` and matching tangential frequency `k`, the projection
error on the first component retains squared norm one half. -/
theorem moving_frequency_control {k : ℝ} (hk : k ≠ 0) :
    ‖(weakFiber 1 ((1 / k) * k)).starProjection (normal 1 0) -
      (weakFiber 1 0).starProjection (normal 1 0)‖ ^ 2 = 1 / 2 := by
  rw [div_mul_cancel₀ _ hk, weakFiber_error_sq (by norm_num), normal_norm_sq]
  norm_num

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.MixedScale
