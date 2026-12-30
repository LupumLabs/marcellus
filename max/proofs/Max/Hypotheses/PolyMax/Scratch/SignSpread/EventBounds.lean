import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventModel

/-! # A uniform envelope for the spatial coefficients

The mass weight absorbs both mixed distances, so the constants below
require no separation ratios, lower singular values or common signs.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EventBounds

open EventModel

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

variable (x a b : Space) (u v : Axis)

theorem coord : |(x-a) u| ≤ dist x a := by
  simpa only [dist_eq_norm,Real.norm_eq_abs] using PiLp.norm_apply_le (x-a) u

theorem dot : |⟪x-a,x-b⟫| ≤ dist x a * dist x b := by
  simpa only [dist_eq_norm] using abs_real_inner_le_norm (x-a) (x-b)

theorem weight : 0 ≤ massTerm x a b := by unfold massTerm r2; positivity

theorem tide : |tidal x a u v| ≤ 4 * dist x a ^ 2 := by
  unfold tidal r2
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul,abs_pow,abs_of_nonneg dist_nonneg,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  have k : |(if u = v then 1 else 0 : ℝ)| ≤ 1 := by split <;> norm_num
  calc
    _ ≤ dist x a ^ 2 * 1 + 3 * dist x a * dist x a := by
      gcongr
      · exact coord x a u
      · exact coord x a v
    _ = _ := by ring

theorem force : |forceTerm x a b u| ≤ 2 * dist x a * massTerm x a b := by
  unfold forceTerm massTerm r2
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)).trans ?_
  simp only [abs_mul,abs_pow,abs_of_nonneg dist_nonneg]
  calc
    _ ≤ dist x b ^ 2 * (dist x a ^ 2 * dist x b + dist x a * dist x b * dist x a) := by
      gcongr
      · exact coord x b u
      · exact dot x a b
      · exact coord x a u
    _ ≤ _ := by
      have h : dist x a * dist x b ≤ dist x a^2 + dist x b^2 := by
        nlinarith [sq_nonneg (dist x a - dist x b)]
      have e := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*dist x a * dist x b^2 by positivity)
      linarith only [e]

theorem jac : |jacTerm x a b u v| ≤ 8 * dist x a ^ 2 * massTerm x a b := by
  unfold jacTerm massTerm r2
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul,abs_pow,abs_of_nonneg dist_nonneg]
  calc
    _ ≤ (dist x a ^ 2)^2 * (4*dist x b ^ 2) +
        dist x b ^ 2 * (dist x a * dist x b) * (4*dist x a ^ 2) := by
      gcongr
      · exact tide x b u v
      · exact dot x a b
      · exact tide x a u v
    _ ≤ _ := by
      have h : dist x a ^ 2 + dist x a * dist x b ≤ 2*(dist x a^2 + dist x b^2) := by
        nlinarith [sq_nonneg (dist x a - dist x b)]
      have e := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*dist x a^2 * dist x b^2 by positivity)
      linarith only [e]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EventBounds
