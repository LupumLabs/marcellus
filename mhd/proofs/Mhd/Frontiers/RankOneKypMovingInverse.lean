import Mhd.Frontiers.RankOneKypInverseCoordinates
import Mhd.Frontiers.RankOneKypScalarInverse
import Mhd.Frontiers.RankOneKypSparseGrowth

/-! A quantitative inverse and a uniform trace gap with both rotations free. -/

namespace Mhd.RankOneKypMovingInverse

open RankOneKypLowerCertificates RankOneKypTailBounds RankOneKypCollisionBase RankOneKypZeroFace
open RankOneKypInverseCoordinates RankOneKypScalarInverse RankOneKypGrowthData
open RankOneKypSparseChart RankOneKypSparseGrowth RankOneKypRecoveryArcs

noncomputable section

variable {p : ReducedPoint}

/-- The inverse remains quantitative above the exact price. The excess enters
the squared radius, so the estimate includes the zero-trace endpoint. -/
theorem inverse_with_excess (r : Root) (h : OuterFeasible p) (ha : 0 < p.A) (hb : 0 < p.B)
    (hc : r.point.cost ≤ p.cost) (he : p.cost - r.point.cost ≤ 1 / 10 ^ 5)
    (ht : traceSlack p + (p.cost - r.point.cost) / 1000 ≤ 1 / 10 ^ 6) :
    distSq r p ≤ 49 * (traceSlack p + (p.cost - r.point.cost) / 1000) := by
  let u := Real.sqrt (traceSlack p + (p.cost - r.point.cost) / 1000)
  have hn := (triangle h).1
  have hd := sub_nonneg.mpr hc
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hs : u ^ 2 = traceSlack p + (p.cost - r.point.cost) / 1000 :=
    Real.sq_sqrt (by positivity)
  have hu' : u ≤ 1 / 1000 := le_of_sq_le_sq (by linarith only [hs, ht]) (by norm_num)
  have ho := ordinate_price_bound r h hc (by linarith only [r.cost_bounds.2, he])
    (by linarith only [ht, hd])
  rw [← hs]
  apply coordinate_bound h ha hb hu' _ hc
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left he hd, hs, hn]
  · apply le_of_sq_le_sq _ hu
    rw [sq_abs, hs]
    exact ho
  · linarith only [mul_le_mul_of_nonneg_left hu' hu, hs, hd]

/-- At the exact price the seven-coordinate distance is at most seven times
the square root of projected trace. No rank pattern or positive pivot is assumed. -/
theorem inverse (r : Root) (h : OuterFeasible p) (ha : 0 < p.A) (hb : 0 < p.B)
    (hc : p.cost = r.point.cost) (ht : traceSlack p ≤ 1 / 10 ^ 6) :
    distSq r p ≤ 49 * traceSlack p := by
  simpa only [hc, sub_self, zero_div, add_zero] using
    inverse_with_excess r h ha hb hc.ge (by rw [hc]; norm_num) (by simpa [hc] using ht)

private theorem endpoint_psd {s : ℝ} (hw : 0 < p.W) (h : Endpoint p s) :
    (endpoint p s).PosSemidef := by
  have hp := h.pencil_psd hw
  rw [terminal_pencil_eq_blocks p hw.ne'] at hp
  exact hp

/-- A closed cutoff leaves room for the rational price ceiling. -/
def cutoff : ℝ := 1 / 50000000

theorem cutoff_pos : 0 < cutoff := by unfold cutoff; norm_num

/-- In the entire thin price strip, small trace alone implies local growth. -/
theorem growth (r : Root) (h : OuterFeasible p) (ha : 0 < p.A) (hb : 0 < p.B)
    (hc : r.point.cost ≤ p.cost) (hu : p.cost ≤ 229268907503 / 10 ^ 9)
    (ht : traceSlack p ≤ cutoff) :
    7 * traceSlack p + 7 * (p.ρ - 1) + 3 * distSq r p ≤ p.cost - r.point.cost := by
  unfold cutoff at ht
  have hd : p.cost - r.point.cost ≤ 1 / 10 ^ 9 := by linarith only [r.cost_bounds.1, hu]
  have hi := inverse_with_excess r h ha hb hc (by linarith only [hd]) (by linarith only [ht, hd])
  have hs := sparse_growth r p (by linarith only [hi, ht, hd]) (sub_nonneg.mpr h.rho_one_le)
    (by linarith only [(le_abs_self _).trans (ratio_gap h.diag_one h.diag_rho), ht])
    (endpoint_psd h.W_pos ⟨h.diag_one, h.det14_one, h.det23_one⟩)
    (endpoint_psd h.W_pos ⟨h.diag_rho, h.det14_rho, h.det23_rho⟩)
  rw [endpoint_trace] at hs
  exact hs

/-- Every point in the strip lies either in a much thinner trace layer or
strictly beyond the cutoff. This also guards certificates at the rounded price. -/
theorem dichotomy (r : Root) (h : OuterFeasible p) (ha : 0 < p.A) (hb : 0 < p.B)
    (hc : r.point.cost ≤ p.cost) (hu : p.cost ≤ 229268907503 / 10 ^ 9) :
    7 * traceSlack p ≤ p.cost - r.point.cost ∨ cutoff < traceSlack p := by
  rcases lt_or_ge cutoff (traceSlack p) with ht | ht
  · exact Or.inr ht
  have hg := growth r h ha hb hc hu ht
  have hn : 0 ≤ distSq r p := by rw [distSq_eq]; positivity
  exact Or.inl (by linarith only [hg, hn, h.rho_one_le])

/-- At the collision price every noncentral point is remote. -/
theorem center_or_remote (r : Root) (h : OuterFeasible p) (ha : 0 < p.A) (hb : 0 < p.B)
    (hc : p.cost = r.point.cost) : p = r.point ∨ cutoff < traceSlack p := by
  rcases dichotomy r h ha hb hc.ge (by linarith only [hc, r.cost_bounds.2]) with ht | ht
  · have hz : traceSlack p = 0 := by linarith only [ht, hc, (triangle h).1]
    exact Or.inl ((sublevel_iff r ⟨h.diag_one, h.det14_one, h.det23_one⟩ h.diag_rho hz
      h.W_pos.le ha.le hb.le).mp hc.le)
  · exact Or.inr ht

end
end Mhd.RankOneKypMovingInverse
