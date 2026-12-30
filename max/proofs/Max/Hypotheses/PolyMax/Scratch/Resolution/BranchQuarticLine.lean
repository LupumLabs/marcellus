import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticTensor

/-! # Plane restrictions and covariance of the quartic form -/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticLine

open Finset BranchQuarticTensor HeightMomentFrame
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} (u : Fin n → Space) (b : Fin n → ℝ)

theorem pair (a x v w : Space) (s t : ℝ) :
    form u b a x (s • v + t • w) (s • v + t • w) =
      s^2 * form u b a x v v + 2*s*t * form u b a x v w + t^2 * form u b a x w w := by
  simp only [mix₃,mix₄,swap₃ u b a x w v]
  ring

theorem triple (a v w : Space) (s t : ℝ) :
    form u b a (s • v + t • w) (s • v + t • w) (s • v + t • w) =
      s^3 * form u b a v v v + 3*s^2*t * form u b a v v w +
      3*s*t^2 * form u b a v w w + t^3 * form u b a w w w := by
  simp only [mix₂,pair,swap₂ u b a w v,swap₃ u b a v w v]
  ring

theorem line (v w : Space) (s t : ℝ) :
    quart u b (s • v + t • w) = s^4 * quart u b v + 4*s^3*t * form u b v v v w +
      6*s^2*t^2 * form u b v v w w + 4*s*t^3 * form u b v w w w + t^4 * quart u b w := by
  simp only [quart,mix₁,triple,swap₁ u b w v,swap₂ u b v w v,swap₃ u b v v w v]
  ring

theorem continuous_form (a : Space) : Continuous fun v => form u b a v v v := by
  unfold form piece
  fun_prop

theorem continuous_quart : Continuous (quart u b) := by
  unfold quart form piece
  fun_prop

theorem move (U : Frame) (x y z w : Space) :
    form (U ∘ u) b (U x) (U y) (U z) (U w) = form u b x y z w := by
  simp only [form,Function.comp_apply,piece,U.inner_map_map]

theorem rotate (U : Frame) (x : Space) : quart (U ∘ u) b (U x) = quart u b x :=
  move u b U x x x x

theorem adjust (r : ℝ) (x : Space) : quart u (r • b) x = r * quart u b x := by
  simp only [quart,form,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticLine
