import Max.Arithmetic.SixRowInterpolation

/-! Sharpness on the six genuine grid columns. -/

namespace Max.Hypotheses.Diophantine.SixRowSharpness

open Max.Arithmetic.SixRowInterpolation

set_option autoImplicit false

/-- Projection by (1,-3,1) sends the last point (1,2,1) to (0,5).
Its ordinate is H = B^5 before perturbation and A B² C afterwards. -/
def grid (A B H : ℤ) : ℤ :=
  let x : Fin 6 → ℤ := ![0, 0, 0, 1, 1, 0]
  let y : Fin 6 → ℤ := ![0, 1, 2, 0, 1, 5]
  let Y : Fin 6 → ℤ := ![1, B, B^2, A, A * B, H]
  det x y Y (x * Y) (y * Y)

set_option maxHeartbeats 600000 in
theorem grid_factorization (A B H : ℤ) :
    grid A B H = A * (B - 1)^2 * (5 * B^2 - 3 * B + H * (3 * (B - 1) - 2)) := by
  unfold grid det
  rw [Matrix.det_succ_row _ 1]
  simp [Fin.sum_univ_succ]
  simp only [Matrix.det_succ_row (n := 4) _ 3]
  simp +decide [Fin.sum_univ_succ, Fin.succAbove]
  simp only [Matrix.det_succ_row_zero (n := 3), Matrix.det_fin_three]
  simp +decide [Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The relation unit is AC/B³. B is a unit at the test prime, so the
depth is measured on the cleared numerator without a modular inverse. -/
def ExactDepth (p n : ℕ) (z : ℤ) : Prop :=
  (p : ℤ)^n ∣ z ∧ ¬ (p : ℤ)^(n + 1) ∣ z

theorem odd_prime_loses_target_one_step_early :
    ExactDepth 3 2 (25 * 121 - 49^3) ∧
    ExactDepth 3 5 (grid 25 49 (49^5)) ∧
    ExactDepth 3 4 (grid 25 49 (25 * 49^2 * 121)) := by
  rw [grid_factorization, grid_factorization]
  unfold ExactDepth
  decide

theorem dyadic_seven_fails_eight_attains :
    ExactDepth 2 16 (grid 9 25 (25^5)) ∧
    ExactDepth 2 7 (9 * 191^2 - 25^3) ∧
    ExactDepth 2 14 (grid 9 25 (9 * 25^2 * 191^2)) ∧
    ExactDepth 2 8 (9 * 257^2 - 25^3) ∧
    ExactDepth 2 15 (grid 9 25 (9 * 25^2 * 257^2)) := by
  rw [grid_factorization, grid_factorization, grid_factorization]
  unfold ExactDepth
  decide

end Max.Hypotheses.Diophantine.SixRowSharpness
