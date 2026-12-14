import Mhd.Frontiers.RankOneKypGrowthData

/-! Positive endpoint and ratio margins for the finite-radius multiplier split. -/

namespace Mhd.RankOneKypGrowthMargins

open Matrix RankOneKypCollisionBase RankOneKypLowerCertificates RankOneKypRecoveryBounds
open RankOneKypGrowthData RankOneKypJointDual RankOneKypJointDualData

noncomputable section

theorem upper_margin : (upperWeight - (5 : ℝ) • 1).PosSemidef := by
  let l : Fin 6 → ℝ := ![1, 1, 178, 114, 14, 12]
  have heq : upperWeight - (5 : ℝ) • 1 = blockWeight l := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [upperWeight, blockWeight, l, Matrix.sub_apply, Matrix.smul_apply, one_apply,
        cons_val_two, cons_val_three, cons_val_four] <;>
      change (6 : ℝ) = 12 / 2 <;> norm_num
  rw [heq]
  exact (blockWeight_posDef l (by norm_num [l]) (by norm_num [l])
    (by change (0 : ℝ) < 1 * 114 - (14 / 2)^2; norm_num)
    (by change (0 : ℝ) < 1 * 178 - (12 / 2)^2; norm_num)).posSemidef

theorem lower_margin (r : Root) : (lowerWeight r - (3 : ℝ) • 1).PosSemidef := by
  let cuts : Fin 6 → ℝ := ![9, 9, 186, 122, 14, 12]
  let l := weights r - cuts
  have heq : lowerWeight r - (3 : ℝ) • 1 = blockWeight l := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [lowerWeight, upperWeight, blockWeight, l, cuts, Matrix.sub_apply, Matrix.smul_apply,
        Pi.sub_apply, one_apply, cons_val_two, cons_val_three, cons_val_four] <;>
      first | rfl | (ring_nf; rfl) | change weights r 5 / 2 - 6 = (weights r 5 - 12) / 2; ring
  have h0 := abs_le.mp (physical_weights_bounds r 0)
  have h1 := abs_le.mp (physical_weights_bounds r 1)
  have h2 := abs_le.mp (physical_weights_bounds r 2)
  have h3 := abs_le.mp (physical_weights_bounds r 3)
  have h4 := abs_le.mp (physical_weights_bounds r 4)
  have h5 := abs_le.mp (physical_weights_bounds r 5)
  change -(1/1000 : ℝ) ≤ weights r 0 - 341602/1000 ∧ _ at h0
  change -(1/1000 : ℝ) ≤ weights r 1 - 330733/1000 ∧ _ at h1
  change -(1/1000 : ℝ) ≤ weights r 2 - 186905/1000 ∧ _ at h2
  change -(1/1000 : ℝ) ≤ weights r 3 - 129570/1000 ∧ _ at h3
  change -(1/1000 : ℝ) ≤ weights r 4 - (-84681/1000) ∧
    weights r 4 - (-84681/1000) ≤ 1/1000 at h4
  change -(1/1000 : ℝ) ≤ weights r 5 - (-16230/1000) ∧
    weights r 5 - (-16230/1000) ≤ 1/1000 at h5
  have hl₀ : 332 ≤ l 0 := by change 332 ≤ weights r 0 - 9; linarith only [h0.1]
  have hl₁ : 321 ≤ l 1 := by change 321 ≤ weights r 1 - 9; linarith only [h1.1]
  have hl₂ : 4 / 5 ≤ l 2 := by change 4 / 5 ≤ weights r 2 - 186; linarith only [h2.1]
  have hl₃ : 15 / 2 ≤ l 3 := by change 15 / 2 ≤ weights r 3 - 122; linarith only [h3.1]
  have hl₄ : |l 4 / 2| ≤ 99 / 2 := by
    change |(weights r 4 - 14) / 2| ≤ 99 / 2
    exact abs_le.mpr ⟨by linarith only [h4.1], by linarith only [h4.2]⟩
  have hl₅ : |l 5 / 2| ≤ 29 / 2 := by
    change |(weights r 5 - 12) / 2| ≤ 29 / 2
    exact abs_le.mpr ⟨by linarith only [h5.1], by linarith only [h5.2]⟩
  have hp₁ := mul_le_mul hl₀ hl₃ (by norm_num) (by linarith only [hl₀] : 0 ≤ l 0)
  have hp₂ := mul_le_mul hl₁ hl₂ (by norm_num) (by linarith only [hl₁] : 0 ≤ l 1)
  have hs₁ : (l 4 / 2)^2 ≤ (99 / 2 : ℝ)^2 := sq_le_sq' (abs_le.mp hl₄).1 (abs_le.mp hl₄).2
  have hs₂ : (l 5 / 2)^2 ≤ (29 / 2 : ℝ)^2 := sq_le_sq' (abs_le.mp hl₅).1 (abs_le.mp hl₅).2
  rw [heq]
  exact (blockWeight_posDef l (by linarith only [hl₀]) (by linarith only [hl₁])
    (by linarith only [hp₁, hs₁]) (by linarith only [hp₂, hs₂])).posSemidef

theorem ratioPotential_ge (r : Root) : 13 ≤ ratioPotential r.point := by
  obtain ⟨_, _, _, _, h14, h23⟩ := r.zero_entries
  have heq : ratioPotential r.point =
      -96 * r.W ^ 2 + 58 * (7 - 4 * r.q) - (105 / 2) * r.z * r.y - 45 * r.w * r.y := by
    simp only [ratioPotential, Root.point]
    simp only [ReducedPoint.p14, ReducedPoint.p23, Root.point] at h14 h23
    linear_combination -14 * h14 - 12 * h23 + 708 * r.W_mul_z + 256 * r.B_mul_y
  rw [heq]
  have hW := (sq_le_sq₀ r.W_pos.le (by norm_num : 0 ≤ (1892704 / 10 ^ 6 : ℝ))).2 r.W_bounds.2.le
  have hy : 221727 / 10^6 ≤ -r.y := by linarith only [r.y_bounds.2]
  have hzy := mul_le_mul r.z_bounds.1.le hy (by norm_num) r.z_pos.le
  have hwy := mul_le_mul r.w_bounds.1.le hy (by norm_num) r.w_pos.le
  linarith only [hW, hzy, hwy, r.q_bounds.2]

theorem trace_pairings_ge (r : Root) (p : ReducedPoint)
    (hl : (endpoint p 1).PosSemidef) (hu : (endpoint p p.ρ).PosSemidef) :
    8 * trace (endpoint p 1) ≤
      trace (lowerWeight r * endpoint p 1) + trace (upperWeight * endpoint p p.ρ) := by
  have hw := trace_pairing_ge (lower_margin r) hl
  have hv := trace_pairing_ge upper_margin hu
  have htrace : trace (endpoint p p.ρ) = trace (endpoint p 1) := by
    rw [endpoint_trace, endpoint_trace]
  rw [htrace] at hv
  linarith only [hw, hv]

end
end Mhd.RankOneKypGrowthMargins
