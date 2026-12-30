import Max.Hypotheses.PolyMax.Annulus.Lift
import Max.Hypotheses.PolyMax.Bidegree.Model
import Mathlib.Data.Nat.Choose.Bounds

/-! # Two-block degree budget for signed inverse distances

Three force rows have degree at most `(1,3)`. Each distance equation has
degree at most `(2,2)`. Only four terms of a binomial expansion contribute
to the cubic coefficient.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Lift

open Polynomial

set_option autoImplicit false

/-- Bidegrees in the position and inverse-distance blocks. -/
def degrees {n : ℕ} : Coord n → Bidegree.Degree
  | .inl _ => (1,3)
  | .inr _ => (2,2)

/-- Exact two-block budget. -/
theorem budget_eq (n : ℕ) :
    Bidegree.budget (degrees (n := n)) 3 =
      2^n * (1 + 9*n + 27*n.choose 2 + 27*n.choose 3) := by
  have factor : (C 2 * X + C 2 : ℕ[X]) = (X + 1) * C 2 := by ring
  rw [Bidegree.budget, Fintype.prod_sum_type]
  simp only [degrees, Bidegree.factor, map_one, one_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, factor, mul_pow, ← map_pow]
  rw [← mul_assoc, coeff_mul_C, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_X_add_C_pow,
    coeff_X_add_one_pow, Nat.cast_id]
  norm_num [Nat.choose]
  ring

theorem budget_le {n : ℕ} (hn : 0 < n) :
    2^n * (1 + 9*n + 27*n.choose 2 + 27*n.choose 3) ≤ 2^n * (64*n^3) := by
  apply Nat.mul_le_mul_left
  have h := Nat.pow_le_pow_right hn (show 2 ≤ 3 by decide)
  linarith only [hn, h, Nat.le_self_pow (by decide : 3 ≠ 0) n,
    Nat.choose_le_pow n 2, Nat.choose_le_pow n 3]

end Max.Hypotheses.PolyMax.Annulus.Lift
