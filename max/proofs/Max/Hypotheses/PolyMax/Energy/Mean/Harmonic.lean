import Max.Hypotheses.PolyMax.Energy.Mean.Harmonic.Field

/-! # Field variation controlled by a scalar average

Subtract two exact averages projected onto the direction of the field
difference. The difference of the weights vanishes outside the inner
half ball, where the scalar majorant is available.
-/

namespace Max.Hypotheses.PolyMax.Energy.Mean

open Electrostatics MeasureTheory Filter Metric Topology Laplacian
open scoped Real RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q m : Fin n → ℝ} {M : ℝ}
  {x y z : Space} {R s B : ℝ} {f g : Space → ℝ}

private theorem shift_identity (q : Fin n → ℝ) (v : Space) (hr : 0 < R)
    (far : ∀ i, R < dist x (p i)) (hy : dist x y ≤ R/6) :
    ⟪field p q y - field p q x, v⟫ =
      (∫ z, ⟪field p q z, v⟫ * (weight y (R/3) z - weight x (R/3) z)) / (4 * π) := by
  have pos : 0 < R/3 := by positivity
  have fx (i) : R/3 < dist x (p i) := by linarith [far i]
  have fy (i) : R/3 < dist y (p i) := by linarith [far i, dist_triangle x y (p i)]
  rw [inner_sub_left, ← average_component q v pos fy, ← average_component q v pos fx]
  simp_rw [mul_sub]
  rw [integral_sub (component_integrable q v pos fy) (component_integrable q v pos fx),
    sub_div]
  rfl

private theorem shift_bound (q : Fin n → ℝ) (v : Space) (nn : ∀ z, 0 ≤ f z)
    (hr : 0 < R) (hy : dist x y ≤ R/6) (hb : 0 ≤ B)
    (dom : ∀ z, dist x z ≤ R/2 → ‖field p q z‖ ≤ B * f z) (z : Space) :
    ‖⟪field p q z, v⟫ * (weight y (R/3) z - weight x (R/3) z)‖ ≤
      (256 * (dist x y/R) * (B * ‖v‖)) * (f z * weight x R z) := by
  by_cases hz : dist x z ≤ R/2
  · rw [norm_mul, Real.norm_eq_abs (weight y _ _ - _)]
    calc
      _ ≤ (B * f z * ‖v‖) * (256 * (dist x y/R) * weight x R z) :=
        mul_le_mul ((norm_inner_le_norm ..).trans
            (mul_le_mul_of_nonneg_right (dom z hz) (norm_nonneg _)))
          (weight_shift hr hy z) (abs_nonneg _) (mul_nonneg
            (mul_nonneg hb (nn z)) (norm_nonneg _))
      _ = _ := by ring
  rw [weight_shift_zero hr hy (le_of_not_ge hz), mul_zero, norm_zero]
  exact mul_nonneg (by positivity) (mul_nonneg (nn z) (weight_nonneg x hr z))

/-- A majorant on the half ball suffices. Its average is taken on the full ball. -/
theorem field_shift (loc : LocallyIntegrable f) (nn : ∀ z, 0 ≤ f z) (hr : 0 < R)
    (far : ∀ i, R < dist x (p i)) (hy : dist x y ≤ R/6) (hb : 0 ≤ B)
    (dom : ∀ z, dist x z ≤ R/2 → ‖field p q z‖ ≤ B * f z) :
    ‖field p q y - field p q x‖ ≤ 256 * (dist x y / R) * (B * average f x R) := by
  let v := field p q y - field p q x
  change ‖v‖ ≤ _
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    exact mul_nonneg (by positivity) (mul_nonneg hb (average_nonneg nn x hr))
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
  rw [← sq, ← real_inner_self_eq_norm_sq]
  have eq : ⟪v,v⟫ = _ := shift_identity q v hr far hy
  have cmp := norm_integral_le_of_norm_le
    ((average_integrable loc x hr).const_mul (256 * (dist x y/R) * (B * ‖v‖)))
    (Eventually.of_forall (shift_bound q v nn hr hy hb dom))
  rw [integral_const_mul, Real.norm_eq_abs] at cmp
  rw [eq]
  apply le_trans (div_le_div_of_nonneg_right ((le_abs_self _).trans cmp)
    (by positivity : 0 ≤ 4*π))
  unfold average
  exact le_of_eq (by ring)

/-- Uniform field variation on the inner sixth given a bound on the half ball. -/
theorem field_shift_sup (hr : 0 < R) (far : ∀ i, R < dist x (p i))
    (hy : dist x y ≤ R/6) (dom : ∀ z, dist x z ≤ R/2 → ‖field p q z‖ ≤ B) :
    ‖field p q y - field p q x‖ ≤ 256 * (dist x y / R) * B := by
  have hb := (norm_nonneg _).trans (dom x (by rw [dist_self]; positivity))
  have h := field_shift (f := fun _ => 1) (q := q) (continuous_const.locallyIntegrable)
    (fun _ => zero_le_one) hr far hy hb (fun z hz => by simpa using dom z hz)
  simpa only [average_const _ _ hr, mul_one] using h

end
end Max.Hypotheses.PolyMax.Energy.Mean
