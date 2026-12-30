import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowLocal

/-! # A strict nonsymmetric base pair

The two ratios are 1/2 and 3/2. Their angular coordinates are (0,1) and
(3/5,-4/5). After removing the three double contacts, the remaining degree
eight polynomial is positive throughout the closed interval.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowSample

open WindowBlock WindowTail WindowLocal Schur

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section

/-- First marked ray. -/
def first : Ray := (-1 / 3, 0, 1)

/-- Second marked ray. -/
def second : Ray := (1 / 5, 3 / 5, -4 / 5)

/-- Centre of the neighborhood in compact ray coordinates. -/
def pair : Pair := (first, second)

/-- Rational solution with the first two interpolation parameters -1 and -2. -/
def data : Data
  | 0 => -1
  | 1 => -2
  | 2 => 2485771 / 1078298
  | 3 => -3915825 / 4313192
  | 4 => 8955559 / 4313192
  | 5 => 131001392 / 27994275
  | 6 => -22629866 / 27994275
  | 7 => 62027468 / 27994275
  | 8 => -3687617 / 2986056
  | 9 => -15444245 / 995352

theorem hit₁ : Hit data first := by
  ext i
  fin_cases i <;> norm_num [rows, first, data, matrix, slope, height, form, offset]

theorem hit₂ : Hit data second := by
  ext i
  fin_cases i <;> norm_num [rows, second, data, matrix, slope, height, form, offset]

private theorem strict₀ : Strict data origin := by
  constructor
  · norm_num [origin]
  · norm_num [origin, data, Good, pivot, matrix, height, offset]
  norm_num [WindowTail.residual, origin, data, matrix, det, form, plus, slope, tail, height, offset]

private theorem strict₁ : Strict data first := by
  constructor
  · norm_num [first]
  · norm_num [first, data, Good, pivot, matrix, height, offset]
  norm_num [WindowTail.residual, first, data, matrix, det, form, plus, slope, tail, height, offset]

private theorem strict₂ : Strict data second := by
  constructor
  · norm_num [second]
  · norm_num [second, data, Good, pivot, matrix, height, offset]
  norm_num [WindowTail.residual, second, data, matrix, det, form, plus, slope, tail, height, offset]

/-- A positive remainder, grouped by powers of k². -/
def remainder (k : ℝ) : ℝ :=
  828616513797039006863777 + 641397430118834176967711 * k +
    k ^ 2 * (2718036305141278338831461 + 1756737223578642865787329 * k) +
    2000000000000000000000000 * k ^ 2 * (1 - k ^ 2) +
    k ^ 4 * (6161531132586188640094749 - 626056562158929783249143 * k -
      4615286302166755322587237 * k ^ 2 - 27919956730405477962697 * k ^ 3) +
    862017146934852403433250 * k ^ 8

theorem factorization (k : ℝ) :
    det (matrix data k) =
    k ^ 2 * (3 * k + 1) ^ 2 * (5 * k - 1) ^ 2 * remainder k / 51919255449789904051200 := by
  norm_num [det, matrix, data, height, offset, remainder]
  ring

theorem positive {k : ℝ} (hk : k ∈ interval) : 0 < remainder k := by
  have h₁ : -1 ≤ k := hk.1
  have h₂ : k ≤ 1 := hk.2
  have a : k ^ 2 ≤ 1 := by nlinarith
  have b : k ^ 3 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg k)]
  have e₀ : 0 < 828616513797039006863777 + 641397430118834176967711 * k := by linarith
  have e₁ : 0 < 2718036305141278338831461 + 1756737223578642865787329 * k := by linarith
  have e₂ : 0 < 6161531132586188640094749 - 626056562158929783249143 * k -
      4615286302166755322587237 * k ^ 2 - 27919956730405477962697 * k ^ 3 := by linarith
  have h := sub_nonneg.mpr a
  unfold remainder
  positivity

/-- All strict inequalities and the exact location of the determinant zeros. -/
theorem stable : Stable data pair := by
  refine ⟨by norm_num [data], strict₀, strict₁, strict₂, ?_⟩
  intro k hk n₀ n₁ n₂
  have h₁ : 3 * k + 1 ≠ 0 := by
    change k ≠ -1 / 3 at n₁
    exact fun e => n₁ (by linarith)
  have h₂ : 5 * k - 1 ≠ 0 := by
    change k ≠ 1 / 5 at n₂
    exact fun e => n₂ (by linarith)
  rw [factorization]
  have := positive hk
  positivity

theorem ready : Ready data pair := WindowLocal.ready stable hit₁ hit₂

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowSample
