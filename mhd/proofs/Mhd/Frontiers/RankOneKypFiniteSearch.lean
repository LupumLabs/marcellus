import Mhd.Frontiers.RankOneKypCostSaturation
import Mhd.Frontiers.RankOneKypFrequencyTail
import Mhd.Frontiers.RankOneKypOuterProjection
import Mhd.Frontiers.RankOneKypRotationTail

/-! A certified finite search box for the physical low-cost sublevel. -/

namespace Mhd.RankOneKypFiniteSearch

open RankOneKypLowerCertificates RankOneKypTailBounds RankOneKypOuterProjection
open RankOneKypRecoveryArcs RankOneKypWitness RankOneKypCostSaturation

noncomputable section

/-- The strengthened frequency estimate leaves positive slack at this radius. -/
def frequencyCap : ℝ := 11000

structure LowCostBox (p : ReducedPoint) : Prop where
  frequency_lower : 2 / 3 ≤ p.W
  frequency_upper : p.W < frequencyCap
  ratio_lower : 1 ≤ p.ρ
  ratio_upper : p.ρ ≤ 7 / 5 - 15 / (32 * frequencyCap ^ 2)
  rotation_bound : |p.A / p.W| < 11 * frequencyCap ∧ |p.B / p.W| < 11 * frequencyCap
  scaled_rotation_bound : |p.A| < 11 * frequencyCap ^ 2 ∧ |p.B| < 11 * frequencyCap ^ 2
  storage_entries : |p.x| ≤ 3 / 4 ∧ |p.z| ≤ 3 / 4 ∧ |p.w| ≤ 3 / 4 ∧ |p.y| ≤ 3 / 4

theorem frequency_lt_cap {p : ReducedPoint} (h : OuterFeasible p) (hJ : p.cost ≤ 231) :
    p.W < frequencyCap := by
  by_contra! hW
  have ht : t p ≤ 1 / frequencyCap :=
    (div_le_iff₀ h.W_pos).mpr (by norm_num [frequencyCap] at hW ⊢; linarith only [hW])
  have ht₀ : t p ≤ 1 / 10 := by norm_num [frequencyCap] at ht ⊢; linarith only [ht]
  have hcost := RankOneKypFrequencyTail.frequency_cost_lower h hJ ht₀
  have hsq := mul_self_le_mul_self h.t_pos.le ht
  norm_num [frequencyCap] at ht hsq
  linarith only [hcost, hJ, ht, hsq]

/-- Saturating at 231 lets the tail estimate constrain the entire scalar slice. -/
theorem coefficient_lower {p : ReducedPoint} (h : OuterFeasible p) (hJ : p.cost ≤ 231) :
    231 < coefficient p.ρ * frequencyCap ^ 2 := by
  have hl := RankOneKypSparseLift.lift_outer (a := a p) (b := b p) h
    (mul_div_cancel₀ _ h.W_pos.ne').symm (mul_div_cancel₀ _ h.W_pos.ne').symm
  have hc : coefficient p.ρ * p.W ^ 2 ≤ 231 := by rwa [← cost_eq]
  have hs := saturate hl hc
  have hk := coefficient_pos h.rho_one_le h.rho_lt
  have hcap := frequency_lt_cap (outer_of_terminal hs.reconstruct) (by
    change 32 * Real.sqrt (231 / coefficient p.ρ) ^ 2 * p.ρ * (7 - 5 * p.ρ) ≤ 231
    rw [cost_eq, Real.sq_sqrt hs.scale_pos.le, mul_div_cancel₀ _ hk.ne'])
  have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg _) (show 0 ≤ frequencyCap by norm_num [frequencyCap])).mpr
    (show Real.sqrt (231 / coefficient p.ρ) < frequencyCap from hcap)
  rw [Real.sq_sqrt hs.scale_pos.le, div_lt_iff₀ hk, mul_comm] at hsq
  exact hsq

def ratioCap : ℝ := 7 / 5 - 33 / (32 * frequencyCap ^ 2)

theorem ratio_lt_cap {p : ReducedPoint} (h : OuterFeasible p) (hJ : p.cost ≤ 231) :
    p.ρ < ratioCap := by
  have hc := coefficient_lower h hJ
  norm_num [coefficient, ratioCap, frequencyCap] at hc ⊢
  linarith only [hc, sq_nonneg (7 / 5 - p.ρ)]

theorem frequency_sq_bound {p : ReducedPoint} (h : OuterFeasible p) (hJ : p.cost ≤ 231) :
    231 * p.W ^ 2 < p.cost * frequencyCap ^ 2 := by
  have hc := mul_lt_mul_of_pos_right (coefficient_lower h hJ) (pow_pos h.W_pos 2)
  unfold ReducedPoint.cost
  rw [cost_eq]
  linarith only [hc]

/-- The closure of this box is a finite starting domain for interior exclusion. -/
theorem outer_low_cost_box {p : ReducedPoint} (h : OuterFeasible p) (hJ : p.cost ≤ 231) :
    LowCostBox p := by
  have hW := frequency_lt_cap h hJ
  have hR : 1 ≤ frequencyCap := by norm_num [frequencyCap]
  exact ⟨h.W_lower, hW, h.rho_one_le, (ratio_lt_cap h hJ).le.trans (by norm_num [ratioCap, frequencyCap]),
    RankOneKypRotationTail.rotation_cutoff h hR hW.le hJ,
    RankOneKypRotationTail.scaled_rotation_cutoff h hR hW.le hJ,
    ⟨h.x_bound, h.z_bound, h.w_bound, h.y_bound⟩⟩

theorem terminal_low_cost_box {U : Mat4 ℝ} {a b W ρ : ℝ}
    (h : TerminalFeasible U a b W ρ) (hJ : 32 * W ^ 2 * ρ * (7 - 5 * ρ) ≤ 231) :
    LowCostBox (ofStorage U a b W ρ) :=
  outer_low_cost_box (outer_of_terminal h) hJ

theorem strict_low_cost_box {U : Mat4 ℝ} {a b W ρ t m : ℝ}
    (h : StrictFeasible U a b W ρ t m) (hJ : 32 * W ^ 2 * ρ * (7 - 5 * ρ) ≤ 231) :
    LowCostBox (ofStorage U a b W ρ) :=
  outer_low_cost_box (outer_of_strict h) hJ

end
end Mhd.RankOneKypFiniteSearch
