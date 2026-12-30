import Max.Hypotheses.PolyMax.Resolution.SplitGain

/-! # Lower bound on field size near a conditioned zero -/
namespace Max.Hypotheses.PolyMax.Diagonal.JointWeakDeleteGain

open Electrostatics Conditioned Resolution.SplitScale Resolution.SplitGain

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {δ : ℝ} {x y : Space}

theorem lower (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (gain : Gain p q x L) (near : dist x y ≤ 2 * reach p x L) :
    slope p q x * dist x y ≤ 2 * 2^L * ‖field p q y‖ := by
  have e := Resolution.SplitScale.error active root.1 (centre root.1 L) near
  rw [root.2,sub_zero] at e
  have h := gain (y-x)
  rw [← dist_eq_norm,dist_comm] at h
  have t := mul_le_mul_of_nonneg_left
    (norm_sub_norm_le (fderiv ℝ (field p q) x (y-x)) (field p q y))
    (show (0:ℝ) ≤ 2^L by positivity)
  rw [norm_sub_rev] at t
  linarith only [h,e,t,mul_nonneg (show (0:ℝ) ≤ 2^L by positivity)
    (norm_nonneg (field p q y))]

theorem same (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (gain : Gain p q x L) (near : dist x y ≤ 2 * reach p x L)
    (zero : field p q y = 0) : x = y := by
  have le := lower active root gain near
  rw [zero,norm_zero,mul_zero] at le
  exact dist_le_zero.mp (nonpos_of_mul_nonpos_right le (slope_pos active root.1))

end
end Max.Hypotheses.PolyMax.Diagonal.JointWeakDeleteGain
