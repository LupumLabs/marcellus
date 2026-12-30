import Max.Hypotheses.PolyMax.Packing.Incidence.Basic
import Max.Hypotheses.PolyMax.Energy.Mean.Harmonic.Field

/-! # Harnack comparison from the quadratic mean

At displacement at most (1−c)R, compare the averaging weight of radius
cR to that of radius R. The loss c⁻⁴ is less than two when c = 7/8.
-/

namespace Max.Hypotheses.PolyMax.Packing.Shells

open Electrostatics Energy MeasureTheory
open scoped Real RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {x y : Space} {c R : ℝ}

theorem weight_compare (hr : 0 < R) (hc : 0 < c) (one : c ≤ 1)
    (near : dist x y ≤ (1-c)*R) (z : Space) :
    Mean.weight y (c*R) z ≤ 1/c^4 * Mean.weight x R z := by
  by_cases close : dist y z < c*R
  · have low := pow_le_pow_left₀ dist_nonneg close.le 2
    have d : dist x z ≤ dist y z + (1-c)*R := by linarith [dist_triangle x y z]
    have bound : (c*R)^2 - dist y z ^ 2 ≤ c * (R^2 - dist x z ^ 2) := by
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg d 2) hc.le,
        mul_nonneg (sub_nonneg.mpr one) (sq_nonneg (dist y z - c*R))]
    rw [Mean.weight, Mean.weight,
      max_eq_left (sub_nonneg.mpr ((div_le_one (by positivity : 0 < (c*R)^2)).mpr low))]
    refine le_trans (b := 1/c^4 * (15 / (2*R^3) * (1 - dist x z ^ 2/R^2))) ?_
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left _ _)
        (by positivity)) (by positivity))
    field_simp
    linarith
  rw [Mean.weight_eq_zero y (by positivity) z (le_of_not_gt close)]
  exact mul_nonneg (by positivity) (Mean.weight_nonneg x hr z)

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v : Space} {M : ℝ}

abbrev component (p : Fin n → Space) (q : Fin n → ℝ) (v y : Space) : ℝ :=
  ⟪field p q y, v⟫

/-- Compare the deficits below any constant upper bound on the ball. -/
theorem harnack (hr : 0 < R) (far : ∀ i, R < dist x (p i))
    (upper : ∀ z, dist x z ≤ R → component p q v z ≤ M)
    (hc : 0 < c) (one : c ≤ 1) (near : dist x y ≤ (1-c)*R) :
    M - component p q v y ≤ 1/c^4 * (M - component p q v x) := by
  have small := mul_pos hc hr
  have fy (i) : c*R < dist y (p i) := by linarith [far i, dist_triangle x y (p i)]
  let f (z : Space) := M + (-1) * component p q v z
  have avg : Mean.average f y (c*R) ≤ 1/c^4 * Mean.average f x R := by
    unfold Mean.average
    rw [← mul_div_assoc, ← integral_const_mul]
    refine div_le_div_of_nonneg_right (integral_mono
      (Mean.affine_integrable q M (-1) v small fy)
      ((Mean.affine_integrable q M (-1) v hr far).const_mul _) ?_) (by positivity)
    intro z
    change f z * Mean.weight y (c*R) z ≤ (1/c^4) * (f z * Mean.weight x R z)
    by_cases hz : dist x z ≤ R
    · have nn : 0 ≤ f z := by unfold f; linarith [upper z hz]
      exact (mul_le_mul_of_nonneg_left (weight_compare hr hc one near z) nn).trans_eq
        (mul_left_comm _ _ _)
    have out : c*R ≤ dist y z := by linarith [dist_triangle x y z]
    rw [Mean.weight_eq_zero x hr z (le_of_not_ge hz), Mean.weight_eq_zero y small z out]
    simp
  unfold f component at avg
  rw [Mean.average_affine q M (-1) v small fy, Mean.average_affine q M (-1) v hr far] at avg
  simpa only [neg_one_mul, sub_eq_add_neg] using avg

end
end Max.Hypotheses.PolyMax.Packing.Shells
