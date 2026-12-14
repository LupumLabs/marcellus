import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # Constants for rolling checkpoints -/

namespace Max.RollingBound

set_option autoImplicit false

noncomputable def gamma : ℝ := Real.sqrt (3 + Real.sqrt 5)

noncomputable def alpha : ℝ := Real.sqrt (3 - Real.sqrt 5)

theorem gamma_pos : 0 < gamma := by
  unfold gamma
  positivity

theorem alpha_pos : 0 < alpha :=
  Real.sqrt_pos.mpr (sub_pos.mpr ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)))

theorem gamma_sq : gamma ^ 2 = 3 + Real.sqrt 5 := Real.sq_sqrt (by positivity)

theorem alpha_sq : alpha ^ 2 = 3 - Real.sqrt 5 :=
  Real.sq_sqrt (Real.sqrt_pos.mp alpha_pos).le

theorem alpha_lt_one : alpha < 1 := by
  apply (Real.sqrt_lt' one_pos).mpr
  linarith [(Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).mpr (by norm_num : (2 : ℝ)^2 < 5)]

theorem gamma_mul_alpha : gamma * alpha = 2 := by
  apply (sq_eq_sq₀ (mul_pos gamma_pos alpha_pos).le (by norm_num : (0 : ℝ) ≤ 2)).mp
  rw [mul_pow, gamma_sq, alpha_sq]
  linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem gamma_eq : gamma = alpha + Real.sqrt 2 := by
  have h : alpha ≤ gamma := Real.sqrt_le_sqrt (by linarith [Real.sqrt_nonneg 5])
  rw [add_comm, ← sub_eq_iff_eq_add]
  apply (sq_eq_sq₀ (sub_nonneg.mpr h) (Real.sqrt_nonneg _)).mp
  linarith [gamma_sq, alpha_sq, gamma_mul_alpha, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end Max.RollingBound
