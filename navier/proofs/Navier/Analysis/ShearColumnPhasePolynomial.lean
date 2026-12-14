import Navier.Analysis.ShearColumnPhaseTicks
import Navier.Analysis.ShearColumnBall

/-!
# The signed price as a polynomial in centered amplitudes
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

open Replay Replay.Ball

set_option autoImplicit false
noncomputable section

def weight (a b c d : ℝ) : Term → ℝ
  | .unit => 1
  | .a => a
  | .b => b
  | .aa => a^2
  | .bb => b^2
  | .ab => a*b
  | .dd => d^2
  | .cd => c*d
  | .cc => c^2
  | .add => a*d^2
  | .bdd => b*d^2
  | .acd => a*c*d
  | .bcd => b*c*d
  | .aadd => a^2*d^2
  | .bbdd => b^2*d^2
  | .abdd => a*b*d^2
  | .dddd => d^4
  | .cddd => c*d^3
  | .ccdd => c^2*d^2

def eval (f : Term → ℝ) (a b c d : ℝ) :=
  f .unit * weight a b c d .unit +
  f .a * weight a b c d .a +
  f .b * weight a b c d .b +
  f .aa * weight a b c d .aa +
  f .bb * weight a b c d .bb +
  f .ab * weight a b c d .ab +
  f .dd * weight a b c d .dd +
  f .cd * weight a b c d .cd +
  f .cc * weight a b c d .cc +
  f .add * weight a b c d .add +
  f .bdd * weight a b c d .bdd +
  f .acd * weight a b c d .acd +
  f .bcd * weight a b c d .bcd +
  f .aadd * weight a b c d .aadd +
  f .bbdd * weight a b c d .bbdd +
  f .abdd * weight a b c d .abdd +
  f .dddd * weight a b c d .dddd +
  f .cddd * weight a b c d .cddd +
  f .ccdd * weight a b c d .ccdd

theorem eval_eq (f : Term → ℝ) (a b c d : ℝ) :
    eval f a b c d =
      f .unit + f .a*a + f .b*b + f .aa*a^2 + f .bb*b^2 + f .ab*a*b +
      f .dd*d^2 + f .cd*c*d + f .cc*c^2 + f .add*a*d^2 + f .bdd*b*d^2 +
      f .acd*a*c*d + f .bcd*b*c*d + f .aadd*a^2*d^2 + f .bbdd*b^2*d^2 +
      f .abdd*a*b*d^2 + f .dddd*d^4 + f .cddd*c*d^3 + f .ccdd*c^2*d^2 := by
  simp only [eval, weight, mul_one, mul_assoc]

theorem eval_mono {f g : Term → ℝ} {a b c d : ℝ}
    (h : ∀ k, f k * weight a b c d k ≤ g k * weight a b c d k) :
    eval f a b c d ≤ eval g a b c d := by
  unfold eval
  repeat' first | exact h _ | apply add_le_add

theorem eval_sum (v : ℕ → Term → ℝ) (n : ℕ) (a b c d : ℝ) :
    eval (fun k => ∑ i ∈ Finset.range n, v i k) a b c d =
      ∑ i ∈ Finset.range n, eval (v i) a b c d := by
  simp only [eval, Finset.sum_mul, Finset.sum_add_distrib]

theorem eval_scale (f : Term → ℝ) (s a b c d : ℝ) :
    eval (fun k => s * f k) a b c d = s * eval f a b c d := by
  simp only [eval, mul_add, mul_assoc]

theorem eval_price (f g e : Term → ℝ) (a b c d : ℝ) :
    eval (fun k => f k + g k - e k) a b c d =
      eval f a b c d + eval g a b c d - eval e a b c d := by
  simp only [eval, sub_mul, add_mul]
  abel

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate
