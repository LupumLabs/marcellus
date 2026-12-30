import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedError
import Max.Hypotheses.PolyMax.Resolution.BranchCuspKernel

/-! # Endpoint bounds for differences of homogeneous kernels

A fixed derivative order costs one extra power of the nearer radius
when two opposite charges are grouped. The estimate uses endpoint
distances only. It also covers pairs separated by more than either
endpoint distance to the observation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentRate

open Resolution.BranchCuspKernel Metric
set_option autoImplicit false
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K : Space → E} {d : ℕ} {r C : ℝ} {z : Space}

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem shrink (bound : ∀ z ≠ 0, ‖z‖^d * ‖K z‖ ≤ C) (rp : 0 < r) (hz : r ≤ ‖z‖) :
    ‖K z‖ ≤ C / r^d := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ rp.le hz d) (norm_nonneg _)).trans
    (bound _ (norm_pos_iff.mp (rp.trans_le hz)))

theorem pair (rad : Radial K d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℝ), 0 < r → ∀ x y : Space, r ≤ ‖x‖ → r ≤ ‖y‖ →
      ‖K x-K y‖ ≤ C * ‖x-y‖ / r^(d+1) := by
  obtain ⟨B,bp,cap⟩ := radial_bound rad
  obtain ⟨D,dp,rate⟩ := radial_bound (radial_deriv rad)
  let C := max (4*B) (2^(d+1)*D)
  refine ⟨C,le_max_of_le_left (by linarith only [bp]),?_⟩
  intro r rp x y hx hy
  by_cases short : ‖x-y‖ ≤ r/2
  · have away (z) (hz : z ∈ closedBall y (r/2)) : r/2 ≤ ‖z‖ := by
      have le := mem_closedBall.mp hz
      rw [dist_eq_norm] at le
      linarith only [le,hy,norm_sub_rev z y,norm_le_norm_sub_add y z]
    have half := half_pos rp
    have h := (convex_closedBall y (r/2)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (rad.smooth z (norm_pos_iff.mp
        (half.trans_le (away z hz)))).differentiableAt)
      (fun z hz => shrink rate half (away z hz)) (mem_closedBall_self half.le)
      (show x ∈ closedBall y (r/2) by rwa [mem_closedBall,dist_eq_norm])
    refine h.trans (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)) (by positivity)))
    rw [div_pow,div_div_eq_mul_div]
    ring
  have long : r ≤ 2 * ‖x-y‖ := by linarith only [not_le.mp short]
  apply (norm_sub_le ..).trans
  apply (add_le_add (shrink cap rp hx) (shrink cap rp hy)).trans
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)) (by positivity))
  rw [pow_succ]
  field_simp
  linarith only [long]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentRate
