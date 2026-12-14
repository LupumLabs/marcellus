import Mhd.Frontiers.RankOneKypSparseGrowth
import Mhd.Frontiers.RankOneKypStrictTangentData

/-! A uniform lower bound on moving sparse designs with a quadratic speed opening. -/

namespace Mhd.RankOneKypSparseMoving

open Matrix RankOneKypCollisionBase RankOneKypLowerCertificates RankOneKypGrowthData
open RankOneKypGrowthCertificate RankOneKypSparseGrowth
open RankOneKypStrictTangent (multiplier)
open Filter Set
open scoped Topology

noncomputable section

private theorem distSq_nonneg (r : Root) (p : ReducedPoint) : 0 ≤ distSq r p := by
  unfold distSq sqNorm
  exact Finset.sum_nonneg fun i _ => sq_nonneg (displacement r p i)

/-- At unit ratio, the full multiplier acts on the first endpoint. The Hessian
augmentation costs at most a quadratic error in its trace on the growth ball. -/
private theorem unit_cost_lower (r : Root) (p : ReducedPoint)
    (hball : distSq r p ≤ (1 / 1000 : ℝ) ^ 2)
    (hl : (endpoint p 1).PosSemidef) :
    trace (multiplier r * endpoint p 1) - 40 * trace (endpoint p 1) ^ 2 ≤
      ({p with ρ := 1} : ReducedPoint).cost - r.point.cost := by
  have hcost := cost_identity r {p with ρ := 1}
  simp only [lowerWeight, Matrix.sub_mul, trace_sub, sub_add_cancel, sub_self, zero_mul,
    zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero, add_zero] at hcost
  rw [hcost]
  change _ ≤ trace (multiplier r * endpoint p 1) +
    displacement r p ⬝ᵥ (halfHessian (weights r) *ᵥ displacement r p)
  have hcoercive := augmentedHessian_quadratic_ge r (displacement r p)
  change 4 * distSq r p ≤ _ at hcoercive
  have hsmall := mul_le_mul_of_nonneg_right hball (distSq_nonneg r p)
  nlinarith only [hcoercive, linear_residual_sqNorm_le r p hl, hsmall, distSq_nonneg r p]

private theorem speed_loss (r : Root) (p : ReducedPoint) {η : ℝ}
    (hρ : p.ρ = 1 + η ^ 2) (hη : η ^ 2 ≤ 1 / 1000)
    (hball : distSq r p ≤ (1 / 1000 : ℝ) ^ 2) :
    ({p with ρ := 1} : ReducedPoint).cost - p.cost ≤ 1024 * η ^ 2 := by
  calc
    _ = p.W ^ 2 * (96 + 160 * η ^ 2) * η ^ 2 := by
      simp only [ReducedPoint.cost, hρ]
      ring
    _ ≤ 4 * 256 * η ^ 2 := mul_le_mul_of_nonneg_right
      (mul_le_mul (W_sq_on_ball r p hball) (by linarith only [hη]) (by positivity)
        (by norm_num)) (sq_nonneg _)
    _ = _ := by ring

/-- A strict gap between two slopes absorbs the uniform quadratic losses. The
design may vary freely with the pencil gap inside the fixed growth ball. -/
theorem moving_cost_gt (r : Root) {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p : ReducedPoint, p.ρ = 1 + η ^ 2 →
      distSq r p ≤ (1 / 1000 : ℝ) ^ 2 →
      (endpoint p 1).PosSemidef → (endpoint p p.ρ).PosSemidef →
      d * η ≤ trace (multiplier r * endpoint p 1) → r.point.cost + c * η < p.cost := by
  have hden : 0 < 40 * c ^ 2 + 1024 := by positivity
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 1000 by norm_num),
    Ioo_mem_nhdsGT (div_pos (sub_pos.mpr hcd) hden)] with η hη hgap
  intro p hρ hball hl hu hpair
  have hη₂ : η ^ 2 ≤ 1 / 1000 := by
    nlinarith only [hη.1, hη.2]
  have hrlo : 0 ≤ p.ρ - 1 := by rw [hρ, add_sub_cancel_left]; exact sq_nonneg _
  have hrhi : p.ρ - 1 ≤ 1 / 1000 := by rwa [hρ, add_sub_cancel_left]
  by_contra! hcost
  have htr : trace (endpoint p 1) ≤ c * η := by
    linarith only [sparse_growth r p hball hrlo hrhi hl hu, hcost, hrlo, distSq_nonneg r p,
      mul_nonneg hc hη.1.le]
  have htr₂ := (sq_le_sq₀ hl.trace_nonneg (mul_nonneg hc hη.1.le)).mpr htr
  have hsmall := mul_lt_mul_of_pos_right ((lt_div_iff₀ hden).mp hgap.2) hη.1
  nlinarith only [unit_cost_lower r p hball hl, speed_loss r p hρ hη₂ hball,
    htr₂, hsmall, hpair, hcost]

end
end Mhd.RankOneKypSparseMoving
