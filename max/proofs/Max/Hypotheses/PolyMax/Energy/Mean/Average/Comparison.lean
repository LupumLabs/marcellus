import Max.Hypotheses.PolyMax.Energy.Mean.Average.Basic

/-! # Comparisons of the averaging weights for nearby centers -/

namespace Max.Hypotheses.PolyMax.Energy.Mean

open Electrostatics MeasureTheory Filter Metric Topology Laplacian
open scoped Real RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q m : Fin n → ℝ} {M : ℝ}
  {x y z : Space} {R s B : ℝ} {f g : Space → ℝ}

private theorem weight_lower {u : ℝ} (hr : 0 < R) (close : dist x z ≤ u * R) :
    15 / (2*R^3) * (1 - u^2) ≤ weight x R z := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 15/(2*R^3))
  apply le_max_of_le_left
  apply sub_le_sub_left
  rw [div_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ dist_nonneg close _

theorem weight_quarter (hr : 0 < R) (hy : dist x y ≤ R/2) (z : Space) :
    weight y (R/4) z ≤ 256 * weight x R z := by
  by_cases h : dist y z < R/4
  · calc
      _ ≤ 15 / (2*(R/4)^3) := weight_le y (by positivity) z
      _ ≤ 256 * (15 / (2*R^3) * (1 - (3/4:ℝ)^2)) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (weight_lower hr (by linarith [dist_triangle x y z])) (by norm_num)
  rw [weight_eq_zero y (by positivity) z (le_of_not_gt h)]
  exact mul_nonneg (by norm_num) (weight_nonneg x hr z)

theorem weight_shift_zero (hr : 0 < R) (hy : dist x y ≤ R/6) (hz : R/2 ≤ dist x z) :
    weight y (R/3) z - weight x (R/3) z = 0 := by
  rw [weight_eq_zero y (by positivity) z (by linarith [dist_triangle x y z]),
    weight_eq_zero x (by positivity) z (by linarith), sub_zero]

theorem weight_shift (hr : 0 < R) (hy : dist x y ≤ R/6) (z : Space) :
    |weight y (R/3) z - weight x (R/3) z| ≤
      256 * (dist x y/R) * weight x R z := by
  by_cases hz : R/2 ≤ dist x z
  · rw [weight_shift_zero hr hy hz, abs_zero]
    exact mul_nonneg (by positivity) (weight_nonneg x hr z)
  rw [abs_sub_comm]
  calc
    _ ≤ 15 / (R/3)^4 * dist x y := weight_lipschitz x y (by positivity) z
    _ ≤ 256 * (dist x y/R) * (15 / (2*R^3) * (1 - (1/2:ℝ)^2)) := by
      field_simp
      nlinarith [dist_nonneg (x := x) (y := y)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_lower hr (by linarith)) (by positivity)

theorem average_quarter (loc : LocallyIntegrable f) (nn : ∀ z, 0 ≤ f z)
    (hr : 0 < R) (hy : dist x y ≤ R/2) :
    average f y (R/4) ≤ 256 * average f x R := by
  unfold average
  rw [← mul_div_assoc, ← integral_const_mul]
  refine div_le_div_of_nonneg_right (integral_mono
    (average_integrable loc y (by positivity))
    ((average_integrable loc x hr).const_mul _) ?_) (by positivity)
  intro z
  exact (mul_le_mul_of_nonneg_left (weight_quarter hr hy z) (nn z)).trans_eq
    (mul_left_comm _ _ _)

end
end Max.Hypotheses.PolyMax.Energy.Mean
