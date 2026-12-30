import Max.Hypotheses.PolyMax.Conditioned.Approximation.Series

/-! # A geometric inverse-cube error retaining the radial factor

One factor of the expansion argument is kept separately. It pays for
the ratio of a distant site radius to the nearest-site distance.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalTail

open Conditioned.InvCube
set_option autoImplicit false
noncomputable section

def steps (L : ℕ) := 64 * (L+15)
def eps (L : ℕ) := ((2:ℝ)^L)⁻¹ / 4

theorem eps_pos (L : ℕ) : 0 < eps L := by unfold eps; positivity

theorem decay (L : ℕ) : (63/64 : ℝ)^steps L ≤ ((2:ℝ)^L)⁻¹ / 32768 := by
  have half : (63/64 : ℝ)^64 ≤ 2⁻¹ := by norm_num
  rw [steps,pow_mul]
  refine (pow_le_pow_left₀ (by norm_num) half (L+15)).trans_eq ?_
  rw [pow_add,inv_pow,inv_pow]
  norm_num
  ring

theorem endpoint : value (63/64) = 512 := by
  have root : Real.sqrt (1 - 63/64) = 1/8 := by
    rw [show (1-63/64 : ℝ) = (1/8)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [value,root]
  norm_num

theorem error (L : ℕ) {u g d : ℝ} (gp : 0 < g) (dp : 0 < d)
    (lo : 0 ≤ u) (hi : u ≤ 24/25) (small : u ≤ 8*g/d) :
    |value u - truncation (steps L + 1) u| ≤ eps L * g / d := by
  let r := 64/63 * u
  have rp : 0 ≤ r := by unfold r; positivity
  have ru : r ≤ 63/64 := by unfold r; linarith
  have rs : r ≤ 16*g/d := by
    have h := div_pos gp dp
    rw [mul_div_assoc] at small ⊢
    unfold r
    linarith
  have h := tail_bound (steps L + 1) lo (y := 63/64) (by norm_num) (by norm_num)
    rp (ru.trans (by norm_num)) (by unfold r; linarith)
  rw [endpoint,pow_succ] at h
  refine h.trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    ((pow_le_pow_left₀ rp ru (steps L)).trans (decay L)) rs rp (by positivity))
      (by norm_num : (0 : ℝ) ≤ 512)).trans_eq ?_
  unfold eps
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalTail
