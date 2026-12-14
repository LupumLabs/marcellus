import Max.Hypotheses.Electrostatics.HarmonicJet

/-! # Failures of weakened degree and nonzero hypotheses -/

namespace Max.Hypotheses.Electrostatics.HarmonicJet

set_option autoImplicit false
noncomputable section

open Complex Matrix

variable {p q : ℕ}

private theorem second_zero {n : ℕ} (hn : 3 ≤ n) : second n 0 = 0 := by
  simp [second, zero_pow (show n - 1 - 1 ≠ 0 by omega)]

/-- The origin cannot be included among the nonsingular points. -/
theorem origin_degenerate (hp : 2 ≤ p) (hq : 2 ≤ q) (hne : p ≠ q) :
    grad p q 0 = 0 ∧ (hessian p q 0).det = 0 := by
  constructor
  · apply grad_eq_zero (M := 0)
    · simp [first, zero_pow (show p - 1 ≠ 0 by omega)]
    · simp [first, zero_pow (show q - 1 ≠ 0 by omega)]
  · rw [hessian, det_block, map_zero, map_zero]
    rcases (show 3 ≤ p ∨ 3 ≤ q by omega) with h | h <;> simp [second_zero h]

/-- Equal degrees can give an entire line of singular points, including points
with nonzero shared coordinate. -/
theorem quadratic_line (y : ℝ) :
    grad 2 2 ![y, y, -y] = 0 ∧ (hessian 2 2 ![y, y, -y]).det = 0 := by
  have e : α.re = α.im := by
    rw [α, Complex.exp_mul_I, ← Complex.ofReal_ofNat (n := 4), ← Complex.ofReal_div,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp
  constructor
  · funext i
    fin_cases i <;> norm_num [grad, plane_apply, first, e, show (![y, y, -y] : V) 2 = -y by rfl]
  · norm_num [hessian, det_block, second]

private theorem gap_two_iff (i : Label 3 5) {y : ℝ} (hy : y ≠ 0) :
    grad 3 5 (ray 3 5 i y) = 0 ↔ coeff₁ 3 i.1 = coeff₂ 5 i.2 * y ^ 2 := by
  have e : coeff₁ 3 i.1 * y ^ (3 - 1) = coeff₂ 5 i.2 * y ^ (5 - 1) ↔
      coeff₁ 3 i.1 = coeff₂ 5 i.2 * y ^ 2 := by
    rw [show y ^ (5 - 1) = y ^ 2 * y ^ (3 - 1) by ring, ← mul_assoc,
      mul_left_inj' (pow_ne_zero _ hy)]
  rw [← e]
  constructor
  · intro h
    have h₁ := congrFun h 1
    symm
    simpa [grad, first_ray₁, first_ray₂, -Complex.ofReal_mul, -Complex.ofReal_pow, sub_eq_zero]
      using h₁
  · intro h
    exact grad_eq_zero (first_ray₁ _ _ _ _) (by rw [first_ray₂, h])

private theorem coeff₁_three_pos : 0 < coeff₁ 3 0 := by
  unfold coeff₁
  rw [Fin.val_zero, pow_zero]
  exact div_pos (by norm_num) (pow_pos (sin_left_pos _) _)

/-- With degree gap two, one label gives two distinct nonzero roots. -/
theorem gap_two_double :
    ∃ y : ℝ, 0 < y ∧ ray 3 5 (0, 0) y ≠ ray 3 5 (0, 0) (-y) ∧
      grad 3 5 (ray 3 5 (0, 0) y) = 0 ∧ grad 3 5 (ray 3 5 (0, 0) (-y)) = 0 := by
  have hb : 0 < coeff₂ 5 0 := by
    unfold coeff₂
    rw [Fin.val_zero, pow_zero]
    exact div_pos (by norm_num) (Even.pow_pos (by decide) (cos_right_ne_zero _))
  let y := Real.sqrt (coeff₁ 3 0 / coeff₂ 5 0)
  have h := div_pos coeff₁_three_pos hb
  have hy : 0 < y := Real.sqrt_pos.2 h
  have he : coeff₁ 3 0 = coeff₂ 5 0 * y ^ 2 := by
    rw [show y ^ 2 = _ from Real.sq_sqrt h.le, mul_div_cancel₀ _ hb.ne']
  refine ⟨y, hy, ?_, (gap_two_iff _ hy.ne').mpr he,
    (gap_two_iff _ (neg_ne_zero.mpr hy.ne')).mpr ?_⟩
  · intro h'
    have e : y = -y := congrFun h' 1
    linarith
  · rw [neg_sq]
    exact he

/-- In the same polynomial a different label gives no nonzero root. -/
theorem gap_two_empty {y : ℝ} (hy : y ≠ 0) : grad 3 5 (ray 3 5 (0, 1) y) ≠ 0 := by
  have hb : coeff₂ 5 1 < 0 := by
    unfold coeff₂
    rw [show (1 : Fin (5 - 1)).val = 1 by rfl, pow_one]
    exact div_neg_of_neg_of_pos (by norm_num) (Even.pow_pos (by decide) (cos_right_ne_zero _))
  exact fun h => (ne_of_gt (lt_trans (mul_neg_of_neg_of_pos hb (sq_pos_of_ne_zero hy))
    coeff₁_three_pos)) ((gap_two_iff _ hy).mp h)

end
end Max.Hypotheses.Electrostatics.HarmonicJet
