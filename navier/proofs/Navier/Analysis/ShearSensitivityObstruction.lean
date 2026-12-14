import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# What a frozen input or a small fixed-point residual can miss
-/

namespace Navier.Shear.Nonlinear.Retiming

open Set

set_option autoImplicit false
noncomputable section

/-- The maximizer moves on the unit circle. Freezing it at the anchor
preserves the slope but reverses the sign of the curvature. -/
def movingScore (t x y : ℝ) := 1 + t^2 - (x-1)^2 - (y-2*t)^2

private def winner (t : ℝ) := 1 + t^2 - (Real.sqrt (1+4*t^2) - 1)^2

private theorem score_max (t : ℝ) :
    IsGreatest {r | ∃ x y, x^2 + y^2 = 1 ∧ r = movingScore t x y} (winner t) := by
  let a := Real.sqrt (1+4*t^2)
  have ha : 0 < a := by unfold a; positivity
  have h : a^2 = 1 + 4*t^2 := Real.sq_sqrt (by positivity)
  constructor
  · refine ⟨1/a,2*t/a,?_,?_⟩
    · field_simp
      linarith
    · change 1 + t^2 - (a - 1)^2 = _
      unfold movingScore
      field_simp
      linear_combination (-a^2 + 2*a - 1) * h
  · rintro _ ⟨x,y,hxy,rfl⟩
    have b : x + 2*t*y ≤ a := by
      apply le_of_sq_le_sq _ ha.le
      nlinarith only [h, congrArg ((1+4*t^2) * ·) hxy, sq_nonneg (2*t*x-y)]
    change _ ≤ 1 + t^2 - (a-1)^2
    unfold movingScore
    linarith only [h, hxy, b]

theorem frozen_curvature :
    ∃ F : ℝ → ℝ, (∀ t, IsGreatest {r | ∃ x y, x^2 + y^2 = 1 ∧
      r = movingScore t x y} (F t)) ∧
      F 0 = movingScore 0 1 0 ∧ deriv F 0 = deriv (fun t => movingScore t 1 0) 0 ∧
      iteratedDeriv 2 F 0 = 2 ∧ iteratedDeriv 2 (fun t => movingScore t 1 0) 0 = -6 := by
  have h (t : ℝ) := (((hasDerivAt_id' t).pow 2).const_mul 4).const_add 1
  have p (t : ℝ) : (1:ℝ) + 4*t^2 ≠ 0 := by positivity
  have df : deriv winner = fun t => -6*t + (8*t)/Real.sqrt (1+4*t^2) := by
    funext t
    have eq : winner = fun t => -3*t^2 - 1 + 2 * Real.sqrt (1+4*t^2) := by
      funext s
      unfold winner
      linarith [Real.sq_sqrt (by positivity : 0 ≤ 1+4*s^2)]
    rw [eq]
    refine HasDerivAt.deriv ?_
    refine (((((hasDerivAt_id' t).pow 2).const_mul (-3)).sub_const 1).add
      (((h t).sqrt (p t)).const_mul 2)).congr_deriv ?_
    simp only [Pi.pow_apply]
    ring
  have dg : deriv (fun t => movingScore t 1 0) = fun t => -6*t := by
    rw [show (fun t => movingScore t 1 0) = fun t => 1 - 3*t^2 by
      funext t; unfold movingScore; ring]
    funext t
    exact (((((hasDerivAt_id' t).pow 2).const_mul 3).const_sub 1).congr_deriv (by ring)).deriv
  refine ⟨winner,score_max,by norm_num [winner,movingScore],by simp [df,dg],?_,?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, df]
    have u := hasDerivAt_id' (0:ℝ)
    have d := (u.const_mul (-6)).add ((u.const_mul 8).div ((h 0).sqrt (p 0)) (by norm_num))
    exact (d.congr_deriv (by norm_num)).deriv
  · rw [iteratedDeriv_succ, iteratedDeriv_one, dg]
    simp

/-- Even exact contraction and a uniformly tiny residual do not certify
the tangent. The update here is identically zero, with fixed point zero. -/
theorem residual_slope {δ M : ℝ} (hd : 0 < δ) :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ (∀ t, |f t| ≤ δ) ∧ HasDerivAt f M 0 := by
  refine ⟨fun t => M*t / (1 + (M*t/δ)^2), by simp, ?_, ?_⟩
  · intro t
    rw [abs_div, abs_of_pos (by positivity : 0 < (1:ℝ) + (M*t/δ)^2),
      div_le_iff₀ (by positivity : 0 < (1:ℝ) + (M*t/δ)^2), abs_le]
    constructor <;> field_simp <;> nlinarith [sq_nonneg (δ-M*t), sq_nonneg (δ+M*t)]
  · have a := (hasDerivAt_id' (0:ℝ)).const_mul M
    exact (a.div (((a.div_const δ).pow 2).const_add 1) (by norm_num)).congr_deriv (by norm_num)

end
end Navier.Shear.Nonlinear.Retiming

/-- info: 'Navier.Shear.Nonlinear.Retiming.frozen_curvature' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Retiming.frozen_curvature

/-- info: 'Navier.Shear.Nonlinear.Retiming.residual_slope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Retiming.residual_slope
