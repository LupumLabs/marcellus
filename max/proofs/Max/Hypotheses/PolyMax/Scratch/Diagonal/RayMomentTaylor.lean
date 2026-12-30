import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentRate

/-! # Linearizing one transported pair at a common displacement

The price of the error is proportional to the separation of the two
endpoints, even if it is arbitrarily smaller than their displacements
from the expansion point. This distinction allows an unbounded number
of transfers with unbounded individual strengths.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentTaylor

open Resolution.BranchCuspKernel RayMomentRate Metric
set_option autoImplicit false
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K : Space → E} {d : ℕ} {r C ε : ℝ} {x y z : Space}

theorem uniform (rad : Radial K d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r ε : ℝ), 0 < r → 0 ≤ ε → 32*ε ≤ 1 →
      ∀ (z x y : Space), ‖z‖ = r → ‖x-z‖ ≤ 16*ε*r → ‖y-z‖ ≤ 16*ε*r →
      ‖K x-K y-fderiv ℝ K z (x-y)‖ ≤ C*ε*‖x-y‖ / r^(d+1) := by
  have deriv := radial_deriv rad
  obtain ⟨A,ap,h⟩ := pair deriv
  let C := A * 16 * 2^(d+2)
  have pos : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le ap (by norm_num)) (one_le_pow₀ (by norm_num))
  refine ⟨C,pos,?_⟩
  intro r ε rp ep small z x y eq hx hy
  let S := closedBall z (16*ε*r)
  have low (a) (ha : a ∈ S) : r/2 ≤ ‖a‖ := by
    have obs := mem_closedBall.mp ha
    rw [dist_eq_norm,norm_sub_rev] at obs
    linarith only [eq,obs,norm_le_norm_sub_add z a,mul_le_mul_of_nonneg_right small rp.le]
  let g : Space → E := fun a => K a - fderiv ℝ K z a
  have derivative (a) (ha : a ∈ S) : HasFDerivAt g (fderiv ℝ K a - fderiv ℝ K z) a :=
    ((rad.smooth a (norm_pos_iff.mp ((half_pos rp).trans_le (low a ha)))).differentiableAt
      |>.hasFDerivAt).sub (fderiv ℝ K z).hasFDerivAt
  have lp (a) (ha : a ∈ S) : ‖fderiv ℝ g a‖ ≤ C*ε / r^(d+1) := by
    rw [(derivative a ha).fderiv]
    have le := mem_closedBall.mp ha
    rw [dist_eq_norm] at le
    apply (h _ (half_pos rp) a z (low a ha) (by linarith)).trans
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left le (zero_le_one.trans ap)) (by positivity)).trans_eq ?_
    rw [div_pow,div_div_eq_mul_div,show d+1+1 = d+2 by omega,pow_succ r (d+1)]
    unfold C
    field_simp
  have endpt := (convex_closedBall z (16*ε*r)).norm_image_sub_le_of_norm_fderiv_le
    (fun a ha => (derivative a ha).differentiableAt) lp
    (show y ∈ S by simpa only [S,mem_closedBall,dist_eq_norm] using hy)
    (show x ∈ S by simpa only [S,mem_closedBall,dist_eq_norm] using hx)
  rw [map_sub,show K x-K y-(fderiv ℝ K z x-fderiv ℝ K z y) = g x-g y by unfold g; abel]
  exact endpt.trans_eq (div_mul_eq_mul_div ..)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentTaylor
