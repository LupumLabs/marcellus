import Mhd.Frontiers.RankOneKypGrowthMargins

/-! Exact failure tests for weaker formulations of the collision certificate. -/

namespace Mhd.RankOneKypGrowthObstructions

open Matrix RankOneKypGrowthData RankOneKypCollisionBase RankOneKypLowerCertificates
open RankOneKypJointDualData

noncomputable section

/-- The collision Hessian is indefinite in the ambient retained coordinates.
The augmented certificate uses the feasible residuals to control this direction. -/
theorem ambient_not_posSemidef (r : Root) : ¬ (halfHessian (weights r)).PosSemidef := by
  intro h
  have h0 := (abs_le.mp (physical_weights_bounds r 0)).1
  have h1 := (abs_le.mp (physical_weights_bounds r 1)).2
  change -(1/1000 : ℝ) ≤ weights r 0 - 341602/1000 at h0
  change weights r 1 - 330733/1000 ≤ (1/1000 : ℝ) at h1
  have hn : 0 < weights r 0 - weights r 1 := by linarith only [h0, h1]
  have hd := (h.submatrix (![0, 4] : Fin 2 → Fin 7)).det_nonneg
  rw [det_fin_two] at hd
  change 0 ≤ 0 * 0 - (2*(weights r 0-weights r 1)) * (2*(weights r 0-weights r 1)) at hd
  nlinarith only [hd, sq_pos_of_pos hn]

/-- Opening the ratio at the fixed collision lowers cost and leaves the first
pencil zero. The second pencil rejects the entire ray inside the ratio guard. -/
theorem ratio_ray (r : Root) {d : ℝ} (hd : 0 < d) (hd' : d < 2 / 5) :
    let p := { r.point with ρ := 1 + d }
    1 < p.ρ ∧ p.ρ < 7 / 5 ∧ endpoint p 1 = 0 ∧
      p.cost < r.point.cost ∧ ¬ (endpoint p p.ρ).PosSemidef := by
  let p := { r.point with ρ := 1 + d }
  obtain ⟨h1, h2, h3, h4, h14, h23⟩ := r.zero_entries
  have hz : endpoint p 1 = 0 := by
    change endpoint r.point 1 = 0
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [endpoint, cons_val_two, cons_val_three, h1, h2, h3, h4, h14, h23]
  have hcost : p.cost - r.point.cost = -(32 * r.W^2 * d * (3 + 5*d)) := by
    simp only [ReducedPoint.cost, p, Root.point]
    ring
  have hthird : p.p3 p.ρ = d * ((15/4) * r.y^2 - 7/5) := by
    simp only [ReducedPoint.p3, p, Root.point]
    simp only [ReducedPoint.p3, Root.point] at h3
    linear_combination (1+d) * h3
  have hy : r.y ^ 2 ≤ (1/4 : ℝ)^2 :=
    sq_le_sq' (by linarith only [r.y_bounds.1]) (by linarith only [r.y_bounds.2])
  refine ⟨by change 1 < 1+d; linarith, by change 1+d < 7/5; linarith, hz, ?_, ?_⟩
  · have hpos : 0 < 32 * r.W^2 * d * (3 + 5*d) := by
      have hw := r.W_pos
      positivity
    linarith only [hcost, hpos]
  · intro hu
    have hdiag := hu.diag_nonneg (i := 2)
    change 0 ≤ p.p3 p.ρ at hdiag
    rw [hthird] at hdiag
    exact (mul_neg_of_pos_of_neg hd (by linarith only [hy])).not_ge hdiag

end
end Mhd.RankOneKypGrowthObstructions
