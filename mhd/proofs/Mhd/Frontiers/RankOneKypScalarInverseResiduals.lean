import Mhd.Frontiers.RankOneKypZeroFace

/-! Endpoint residuals in the squared coordinates. -/

namespace Mhd.RankOneKypScalarInverse

open RankOneKypZeroFace RankOneKypCollisionBase RankOneKypLowerCertificates ReducedPoint
open RankOneKypSparseChart RankOneKypTailBounds

noncomputable section

variable {p : ReducedPoint}

/-- Mixed product in the first off-diagonal equation. -/
def mixed (p : ReducedPoint) : ℝ := 375 / 4 * p.A * p.w * p.y * p.z

def baseline (u t : ℝ) : ℝ := (4 * t + 7) * u + 24 * t - 7

private theorem block_bound {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ a * b - x ^ 2) : |x| ≤ (a + b) / 2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [hd, sq_nonneg (a - b)]

theorem entry_bounds (h : OuterFeasible p) :
    p.p3 1 + p.p4 1 ≤ traceSlack p ∧ p.p2 1 ≤ traceSlack p ∧
    |p.p14 1| ≤ traceSlack p / 2 ∧ |p.p23 1| ≤ traceSlack p / 2 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.diag_one
  have he : p.p1 1 + p.p2 1 + p.p3 1 + p.p4 1 = traceSlack p := OuterFeasible.trace_eq 1
  refine ⟨by linarith, by linarith, (block_bound h₁ h₄ h.det14_one).trans ?_,
    (block_bound h₂ h₃ h.det23_one).trans ?_⟩ <;> linarith

theorem triangle (h : OuterFeasible p) :
    0 ≤ traceSlack p ∧ transverse p + 2 * ordinate p ≤ 1 := by
  have hτ := (abs_nonneg _).trans (ratio_gap h.diag_one h.diag_rho)
  unfold traceSlack at hτ
  unfold traceSlack transverse ordinate
  constructor <;> linarith only [hτ, sq_nonneg p.z]

/-- First off-diagonal equation after multiplication by the two lower coordinates. -/
theorem mixed_eq (p : ReducedPoint) :
    mixed p - baseline (transverse p) (ordinate p) =
      (4 * ordinate p + 7) * (5 / 4 * traceSlack p) +
      5 * p.p4 1 * (75 * p.z ^ 2 / 16) -
      5 * (p.p3 1 + p.p4 1) * ordinate p -
      10 * (75 * p.y * p.z / 16) * p.p14 1 := by
  unfold mixed baseline transverse ordinate traceSlack p3 p4 p14
  ring

/-- The second off-diagonal equation needs no division by the transverse entry. -/
theorem curve_residual (p : ReducedPoint) :
    let u := transverse p
    let t := ordinate p
    let D := baseline u t
    let S := mixed p
    curve u t = (S - D) * (S + D - u * (12 * t - 7)) -
      5 * u * S * p.p4 1 - 10 * u * t * (7 - 4 * t) * p.p2 1 +
      5 * u * t * (p.p3 1 + p.p4 1) * (5 + 4 * u + 5 * p.p2 1) -
      10 * S * (75 * p.w * p.y / 16) * p.p23 1 := by
  dsimp only
  unfold curve baseline mixed transverse ordinate p2 p3 p4 p23
  ring

theorem product_bound {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

theorem mixed_bound (h : OuterFeasible p) :
    0 ≤ mixed p - baseline (transverse p) (ordinate p) ∧
    mixed p - baseline (transverse p) (ordinate p) ≤ 16 * traceSlack p := by
  have hτ := (triangle h).1
  obtain ⟨he, _, h₁₄, _⟩ := entry_bounds h
  obtain ⟨_, _, h₃, h₄⟩ := h.diag_one
  have ht : 0 ≤ ordinate p := by unfold ordinate; positivity
  have hz : 0 ≤ 75 * p.z ^ 2 / 16 := by positivity
  have ht' : 75 * p.z ^ 2 / 16 + 2 * ordinate p ≤ 1 := by
    unfold ordinate
    unfold traceSlack at hτ
    linarith only [hτ, sq_nonneg p.w]
  have hyz : |75 * p.y * p.z / 16| ≤ 3 / 8 := by
    unfold ordinate at ht'
    rw [abs_le]
    constructor <;> linarith only [ht', sq_nonneg (3 * p.z - 4 * p.y),
      sq_nonneg (3 * p.z + 4 * p.y), sq_nonneg p.y]
  obtain ⟨hl, hr⟩ := abs_le.mp (product_bound hyz h₁₄)
  rw [mixed_eq]
  constructor
  · linarith only [mul_nonneg h₄ hz, mul_le_mul_of_nonneg_right he ht, hr, hτ]
  · have hm : p.p4 1 ≤ traceSlack p := by linarith only [he, h₃]
    linarith only [mul_le_mul_of_nonneg_right hm hz, mul_nonneg (add_nonneg h₃ h₄) ht,
      mul_le_mul_of_nonneg_right ht' hτ, mul_nonneg ht hτ, hl, hτ]

theorem ratio_weight_bound (h : OuterFeasible p) (ht : traceSlack p ≤ 1 / 1000) :
    1 - traceSlack p ≤ p.ρ * (7 - 5 * p.ρ) / 2 ∧ p.ρ * (7 - 5 * p.ρ) / 2 ≤ 1 := by
  have hd : p.ρ - 1 ≤ traceSlack p / 2 :=
    (le_abs_self _).trans (ratio_gap h.diag_one h.diag_rho)
  have hl := sub_nonneg.mpr h.rho_one_le
  have hu : p.ρ - 1 ≤ 1 / 10 := by linarith only [hd, ht]
  constructor <;> linarith only [hd, hl, mul_le_mul_of_nonneg_right hu hl, sq_nonneg (p.ρ - 1)]

end
end Mhd.RankOneKypScalarInverse
