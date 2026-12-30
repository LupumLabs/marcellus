import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBall
import Max.Hypotheses.PolyMax.Resolution.BranchShift

/-! # A physical ball selected by the unsigned inverse-cube slope

At level L use the nearest-pole distance divided by 2^(L+18).
Throughout this ball the field and scaled derivative have a
common affine approximation error ≤ gap · slope / 4^L at the
centre. No lower bound on the derivative at either point is used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTaylor

open Electrostatics Conditioned Resolution Resolution.SplitScale RayBall

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x c : Space} {t : ℝ}

def modelAt (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) (c : Space)
    (off : ∀ i, c ≠ p i) (tp : 0 < t) : Ball where
  c := c
  b := field p q c
  J := fderiv ℝ (field p q) c
  r := reach p c L
  h := t
  radius := reach_pos off L
  pos := tp

theorem slope_change (active : ∃ i, q i ≠ 0) (off : ∀ i, c ≠ p i)
    (near : dist c x ≤ reach p c L) :
    (2:ℝ)^L * ‖fderiv ℝ (field p q) x - fderiv ℝ (field p q) c‖ ≤ slope p q c / 4 := by
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  have := slope_pos active off
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v unit
  rw [_root_.sub_apply,norm_sub_rev,le_div_iff₀ (by positivity),mul_comm]
  simpa only [unit,mul_one] using BranchShift.change active off near v

theorem fits (active : ∃ i, q i ≠ 0) (off : ∀ i, c ≠ p i) (tp : 0 < t)
    (near : dist c x ≤ reach p c L)
    (controlled : gap p c * slope p q c ≤ (4:ℝ)^L * t) (live : t ≤ ‖field p q x‖) :
    Covers (modelAt p q L c off tp) p q x := by
  have rp := reach_pos off L
  have sp := slope_pos active off
  have le : slope p q c * reach p c L ≤ (2:ℝ)^L * t := by
    rw [reach,← mul_div_assoc,div_le_iff₀ (by positivity)]
    rw [show (4:ℝ)^L = (2^L)^2 by rw [← pow_mul,mul_comm L, pow_mul]; norm_num] at controlled
    linarith only [controlled,mul_nonneg (sq_nonneg ((2:ℝ)^L)) tp.le]
  refine ⟨?_,?_,?_,live⟩
  · rwa [← dist_eq_norm,dist_comm]
  · change ‖field p q x - (field p q c + fderiv ℝ (field p q) c (x-c))‖ ≤ t
    rw [← sub_sub]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^L)
    apply (error active off (centre off L) (show dist c x ≤ 2 * reach p c L by
      linarith only [near,rp])).trans
    linarith only [le,mul_le_mul_of_nonneg_left near sp.le,mul_nonneg sp.le rp.le]
  change reach p c L * ‖fderiv ℝ (field p q) x - fderiv ℝ (field p q) c‖ ≤ t
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^L)
  linarith only [le,mul_le_mul_of_nonneg_left (slope_change active off near) rp.le,
    mul_nonneg sp.le rp.le]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTaylor
