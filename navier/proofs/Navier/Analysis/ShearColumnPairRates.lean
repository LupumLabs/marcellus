import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
#. Price of imbalance between the two diagonals

P,N are moduli of the two independent diagonal coefficients. D is the
remaining dissipation in the exponentially scaled adjoint. X,Y are the
norms of the first and higher roll modes. A scalar loss survives after
removing both roll amplitudes and replacing the dissipation by one rate.
-/

namespace Navier.Shear.Nonlinear.Column.Pair

open Real

set_option autoImplicit false
noncomputable section

theorem price {P N X Y D : ℝ} (hd : 0 ≤ D) :
    (X * (P + N) + Y * (√((P^2 + N^2) / 5) + √D))^2 ≤
      (X^2 + Y^2) * (2.35 * (P^2 + N^2 + D) - (P - N)^2) := by
  let u := √((P^2 + N^2) / 5)
  have hu : u^2 = (P^2 + N^2) / 5 := sq_sqrt (by positivity)
  have cap : (P + N)^2 + (u + √D)^2 ≤ 2.35 * (P^2 + N^2 + D) - (P - N)^2 := by
    linarith only [hu, sq_sqrt hd, hd, sq_nonneg (3 * u - 4 * √D)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cap (show 0 ≤ X^2 + Y^2 by positivity))
  change (X * (P + N) + Y * (u + √D))^2 ≤ _
  linarith only [sq_nonneg (X * (u + √D) - Y * (P + N))]

/-- Spend the transfer at the reduced constant √2.35. The extra loss is
zero only for balanced diagonals. No division by the roll is needed. -/
theorem rates {P N X Y l e T b t D : ℝ} (hb : 0 ≤ b)
    (roll : X^2 + Y^2 ≤ (exp (-T) * b * exp t)^2)
    (diss : e ≤ -2 * (P^2 + N^2 + D))
    (geom : l^2 ≤ (X^2 + Y^2) * (2.35 * (P^2 + N^2 + D) - (P - N)^2))
    (hd : 0 ≤ D) (hp : 0 ≤ P) (hn : 0 ≤ N) :
    ∃ r : ℝ, l ≤ 2 * exp (-T) * (√2.35 / 2 * b) * exp t * r ∧
      e ≤ -2 * r^2 - 0.85 * (P - N)^2 := by
  let C := 2.35 * (P^2 + N^2 + D) - (P - N)^2
  have hc : 0 ≤ C := by
    unfold C
    linarith only [sq_nonneg P, sq_nonneg N, mul_nonneg hp hn, hd]
  have hr : (√(C / 2.35))^2 = C / 2.35 := sq_sqrt (by positivity)
  refine ⟨√(C / 2.35), ?_, ?_⟩
  · refine (le_sqrt_of_sq_le (geom.trans (mul_le_mul_of_nonneg_right roll hc))).trans ?_
    apply (sqrt_le_left (by positivity)).mpr
    simp only [mul_pow, hr, div_pow, sq_sqrt (show (0:ℝ) ≤ 2.35 by norm_num)]
    unfold C
    exact le_of_eq (by ring)
  rw [hr]
  unfold C
  rw [show (2.35 : ℝ) = 47 / 20 by norm_num]
  linarith only [diss, sq_nonneg (P - N)]

end
end Navier.Shear.Nonlinear.Column.Pair

/-- info: 'Navier.Shear.Nonlinear.Column.Pair.price' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Pair.price

/-- info: 'Navier.Shear.Nonlinear.Column.Pair.rates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Pair.rates
