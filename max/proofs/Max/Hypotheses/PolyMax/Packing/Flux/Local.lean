import Max.Hypotheses.PolyMax.Energy.Mean.Average
import Max.Hypotheses.PolyMax.Packing.Coulomb.Group

/-! # Local mass and packing by disjoint open balls -/

namespace Max.Hypotheses.PolyMax.Packing

open Electrostatics Energy Filter Topology Metric MeasureTheory
open scoped Real

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q m : Fin n → ℝ} {x : Space} {R C M : ℝ}
  {f g : Space → ℝ}

def ballFlux (g : Space → ℝ) (x : Space) (R : ℝ) : ℝ :=
  (∫ z in ball x R, g z) / (4*π)

theorem ballFlux_nonneg (nn : ∀ z, 0 ≤ g z) (x : Space) (R : ℝ) : 0 ≤ ballFlux g x R :=
  div_nonneg (integral_nonneg nn) (by positivity)

/-- Losing half the mean on the smaller ball localizes the cost. -/
theorem pay_mean (h : Flux.Law p m M f g) (hr : 0 < R) (far : ∀ i, R < dist x (p i))
    (hc : 1 ≤ C) (drop : ∀ y, dist x y ≤ R/C → f y ≤ Mean.average f x R / 2) :
    R * Mean.average f x R ≤ 4 * C * ballFlux g x R := by
  have pos := zero_lt_one.trans_le hc
  have small := Mean.average_le h (div_pos hr pos) drop
  have diff := Mean.mean_gap h (div_pos hr pos) (div_le_self hr.le hc) far
  change _ ≤ 15 / (8 * (R/C)) * ballFlux g x R at diff
  have bound : Mean.average f x R / 2 ≤ 15 / (8 * (R/C)) * ballFlux g x R :=
    le_trans (by linarith only [small]) diff
  field_simp at bound
  linarith only [bound, mul_nonneg pos.le (ballFlux_nonneg h.nonneg x R)]

theorem derivative_le {F : Space → Space} (hr : 0 < R) (hc : 0 ≤ C)
    (slope : ∀ y, dist x y ≤ R/6 → ‖F y - F x‖ ≤ 256 * (dist x y / R) * C) :
    R * ‖fderiv ℝ F x‖ ≤ 256 * C := by
  rw [mul_comm, ← le_div_iff₀ hr]
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [ball_mem_nhds x (by positivity : 0 < R/6)] with y hy
  have near : dist x y ≤ R/6 := (dist_comm _ _).trans_le (mem_ball.mp hy).le
  exact (slope y near).trans_eq (by rw [dist_comm, dist_eq_norm]; ring)

theorem Selection.sum_le_of_local {Z : Finset Space} {r w : Space → ℝ}
    (sel : Selection p q Z r) (ig : Integrable g) (nn : ∀ z, 0 ≤ g z) (hc : 0 ≤ C)
    (cost : ∀ x ∈ Z, w x ≤ C * ballFlux g x (r x)) :
    ∑ x ∈ Z, w x ≤ C * ((∫ z, g z) / (4*π)) := by
  refine (Finset.sum_le_sum cost).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hc
  simp only [ballFlux, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← integral_biUnion_finset Z (s := fun x => ball x (r x)) (fun _ _ => measurableSet_ball)
    sel.disjoint
    (fun _ _ => ig.integrableOn)]
  exact setIntegral_le_integral ig (Eventually.of_forall nn)

end
end Max.Hypotheses.PolyMax.Packing
