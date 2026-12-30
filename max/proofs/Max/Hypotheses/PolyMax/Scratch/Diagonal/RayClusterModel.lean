import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeBall
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterScale

/-! # Visibility of the quantitative support test

The model imposes its own two size floors relative to the unsigned
slope. They are enough for the radius locator, with the same level
as the local comparison ball. No field-size threshold is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterModel

open Electrostatics Conditioned Resolution Resolution.SplitScale Resolution.BranchCuspImplicit
open RayExposeFrame RayExposeBall RayExposeLocal RayClusterScale Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {C D : ℝ} {M : Model}

theorem size (M : Model) : M.b < ‖M.K‖ ∧ 4*M.α ≤ 1 := by
  have rise : M.b < ‖M.K‖ := by
    by_contra! le
    have small := RayExposeControl.estimate M.K M.e M.e M.e
    rw [M.unit,one_mul,mul_one,mul_one] at small
    have full := M.form M.e M.unit (small.trans le)
    linarith only [M.pos,le,full,(le_abs_self _).trans small]
  refine ⟨rise,le_of_mul_le_mul_right ?_ (M.pos.trans rise)⟩
  rw [one_mul]
  exact M.small.trans rise.le

theorem visible (off : ∀ i, x ≠ p i) (h : Fits p q x L C M) :
    Visible p q x L C := by
  obtain ⟨rise,small⟩ := size M
  constructor
  · apply h.width.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have a := norm_sub_norm_le M.A (J p q x)
    rw [norm_sub_rev] at a
    linarith only [a,h.linear,mul_le_mul_of_nonneg_right small (norm_nonneg M.A),M.live]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 by norm_num)
  rw [← mul_assoc]
  apply h.rise.trans
  have a := norm_sub_norm_le M.K (H p q x)
  erw [norm_sub_rev M.K (H p q x)] at a
  have b : M.b ≤ 4 * ‖H p q x‖ := by linarith only [a,rise,h.second,M.pos]
  linarith only [mul_le_mul_of_nonneg_left b
    (mul_nonneg (show (0:ℝ) ≤ 2^L by positivity) (gap_pos off).le)]

theorem lower (le : D ≤ C) (h : Fits p q x L C M) : Fits p q x L D M := by
  have s : 0 ≤ slope p q x := Finset.sum_nonneg fun _ _ => by positivity
  exact ⟨h.linear,h.second,h.width,(mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 4)) s).trans h.rise⟩

structure Constants (C : ℝ) : Prop where
  pos : 0 < C
  cap : RayClusterHessian.Cap C
  localize : ∀ {N : ℕ} [NeZero N] {u : Fin N → Space} {w : Fin N → ℝ}
    {y : Space} {k : ℕ} {M : Model}, (∃ i, w i ≠ 0) → (∀ i, y ≠ u i) →
      Fits u w y k C M → Region u w (closedBall y (reach u y k)) M

theorem constants : ∃ C, Constants C := by
  obtain ⟨B,one,cap⟩ := RayClusterHessian.uniform
  obtain ⟨D,control⟩ := RayExposeBall.uniform
  refine ⟨max B D,lt_of_lt_of_le (lt_of_lt_of_le one_pos one) (le_max_left ..),
    RayClusterHessian.mono cap (le_max_left ..),fun a o h => ?_⟩
  exact control a o (lower (le_max_right ..) h)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterModel
