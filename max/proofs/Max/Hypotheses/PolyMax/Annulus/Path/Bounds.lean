import Max.Hypotheses.PolyMax.Annulus.Path.Signs

/-! # Physical and sign-averaged path weights at bounded variation -/

namespace Max.Hypotheses.PolyMax.Annulus.Path

open Finset

set_option autoImplicit false

variable {n : ℕ}

private theorem edge_upper (z : ℂ) (nz : z ≠ 0) :
    1 + ‖z‖ ^ 2 ≤ 2 * Real.exp |Real.log (‖z‖ ^ 2)| := by
  have p : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr nz) _
  have le := Real.exp_le_exp.mpr (le_abs_self (Real.log (‖z‖ ^ 2)))
  rw [Real.exp_log p] at le
  rw [two_mul]
  exact add_le_add (Real.one_le_exp (abs_nonneg _)) le

/-- Sign averaging costs a factor of two per edge and an exponential in the variation. -/
theorem upper {r : Fin n → ℂ} (nz : ∀ i, r i ≠ 0) {E : ℝ} (bound : variation r ≤ E) :
    ∑ s, ‖weight (flip s r)‖ ^ 2 ≤
      (2 : ℝ) ^ n * 2 ^ (n-1) * Real.exp E := by
  rw [sum_weight, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∏ i, (2 * Real.exp |Real.log (‖r (src i) / r (dst i)‖ ^ 2)|) :=
      prod_le_prod (fun _ _ => by positivity)
        (fun i _ => edge_upper _ (div_ne_zero (nz (src i)) (nz (dst i))))
    _ = (2 : ℝ) ^ (n-1) * Real.exp (variation r) := by
      rw [variation, Real.exp_sum, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr bound) (by positivity)

private theorem edge_lower (x y : ℝ) (px : 0 < x) (py : 0 < y) :
    4 * Real.exp (-|Real.log (‖(x : ℂ) / (y : ℂ)‖ ^ 2)| / 2) ≤
      ‖1 + (x : ℂ) / (y : ℂ)‖ ^ 2 := by
  have p := div_pos px py
  have e : 1 + (x : ℂ) / (y : ℂ) = ((1 + x / y : ℝ) : ℂ) := by simp
  rw [e, ← Complex.ofReal_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos p, sq_abs]
  have le : -|Real.log ((x / y)^2)| / 2 ≤ Real.log (x / y) := by
    rw [Real.log_pow]
    push_cast
    linarith only [neg_abs_le (2 * Real.log (x / y))]
  have h := Real.exp_le_exp.mpr le
  rw [Real.exp_log p] at h
  nlinarith only [h, sq_nonneg (x/y - 1)]

/-- Positive distance lifts gain a factor of four per edge, up to the variation cost. -/
theorem lower {r : Fin n → ℝ} (pos : ∀ i, 0 < r i) {E : ℝ}
    (bound : variation (fun i => (r i : ℂ)) ≤ E) :
    (4 : ℝ) ^ (n-1) * Real.exp (-E / 2) ≤ ‖weight (fun i => (r i : ℂ))‖ ^ 2 := by
  let f := fun i => (r i : ℂ)
  calc
    _ ≤ (4 : ℝ) ^ (n-1) * Real.exp (-variation f / 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (neg_le_neg bound) (by norm_num))) (by positivity)
    _ = ∏ i, (4 * Real.exp (-|Real.log (‖f (src i) / f (dst i)‖ ^ 2)| / 2)) := by
      rw [variation, ← sum_neg_distrib, div_eq_mul_inv, sum_mul, Real.exp_sum,
        prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      simp only [div_eq_mul_inv]
    _ ≤ ‖weight f‖ ^ 2 := by
      rw [weight, norm_prod, ← prod_pow]
      exact prod_le_prod (fun _ _ => by positivity)
        (fun i _ => edge_lower _ _ (pos (src i)) (pos (dst i)))

end Max.Hypotheses.PolyMax.Annulus.Path
