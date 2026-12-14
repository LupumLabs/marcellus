import Mhd.Frontiers.RankOneKypSparseChart

/-! A common dual on a closed rotation square. -/

namespace Mhd.RankOneKypInteriorExclusion

open RankOneKypLowerCertificates ReducedPoint RankOneKypSparseChart
open RankOneKypOuterProjection RankOneKypRecoveryArcs RankOneKypWitness

noncomputable section

def InRotationSquare (a b : ℝ) : Prop :=
  37 / 50 ≤ a ∧ a ≤ 19 / 25 ∧ 37 / 50 ≤ b ∧ b ≤ 19 / 25

private def hx (a : ℝ) := 2156 * a - 1560
private def hz (a b : ℝ) := 111 / 2 + 1560 * a - 1596 * b
private def hw (a b : ℝ) := 1596 * a - 1560 * b
private def hy (b : ℝ) := 1088 * b - 1617 / 2

private theorem secant {l u x : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    x ^ 2 ≤ (l + u) * x - l * u := by
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

/-- The four secants are simultaneously tight at (19/25, 37/50).
Taking independent absolute maxima loses this bound. -/
private theorem residual_bound {a b : ℝ} (h : InRotationSquare a b) :
    hx a ^ 2 + hz a b ^ 2 + hw a b ^ 2 + hy b ^ 2 ≤ 16524469 / 1250 := by
  obtain ⟨al, au, bl, bu⟩ := h
  unfold hx hz hw hy
  have x := secant (l := 886 / 25) (u := 1964 / 25) (x := 2156 * a - 1560)
    (by linarith) (by linarith)
  have z := secant (l := -153 / 50) (u := 3003 / 50) (x := 111 / 2 + 1560 * a - 1596 * b)
    (by linarith) (by linarith)
  have w := secant (l := -114 / 25) (u := 1464 / 25) (x := 1596 * a - 1560 * b)
    (by linarith) (by linarith)
  have y := secant (l := -169 / 50) (u := 919 / 50) (x := 1088 * b - 1617 / 2)
    (by linarith) (by linarith)
  linarith only [x, z, w, y, au, bl]

/-- The lifted weights (19, -21, -5) and (30, 13, 0) reduce to two
endpoint forms and two squares. No invertibility of either block is needed. -/
private theorem dual_bound {p : ReducedPoint} {a b : ℝ} (ha : p.A = p.W * a)
    (hb : p.B = p.W * b) (h : Endpoint p 1) :
    407 ≤ 375 / 4 * p.W ^ 2 +
      p.W * (hx a * p.x + hz a b * p.z + hw a b * p.w + hy b * p.y) := by
  have h₁ := h.form14 19 (-21)
  have h₂ := h.form23 30 13
  simp only [p1, p2, p3, p4, p14, p23, ha, hb] at h₁ h₂
  unfold hx hz hw hy
  linarith only [h₁, h₂, sq_nonneg (19 * p.z - 21 * p.y - 5 * p.W),
    sq_nonneg (30 * p.w + 13 * p.y)]

/-- A uniform frequency bound valid even at collision. The Young penalty
225 spends 48 of the constant 407 on the retained storage. -/
theorem frequency_bound {p : ReducedPoint} {a b : ℝ} (ha : p.A = p.W * a)
    (hb : p.B = p.W * b) (hs : InRotationSquare a b) (h : Endpoint p 1) :
    403875000 ≤ 121993219 * p.W ^ 2 := by
  have hf := h.norm_bound
  unfold normSq at hf
  have he := mul_le_mul_of_nonneg_right (residual_bound hs) (sq_nonneg p.W)
  linarith only [dual_bound ha hb h, hf, he, sq_nonneg (p.W * hx a - 450 * p.x),
    sq_nonneg (p.W * hz a b - 450 * p.z), sq_nonneg (p.W * hw a b - 450 * p.w),
    sq_nonneg (p.W * hy b - 450 * p.y)]

theorem cost_gt_of_endpoint {p : ReducedPoint} {a b R C : ℝ} (ha : p.A = p.W * a)
    (hb : p.B = p.W * b) (hs : InRotationSquare a b) (h : Endpoint p 1)
    (hl : 1 ≤ p.ρ) (hu : p.ρ ≤ R) (hr : R < 7 / 5)
    (hcap : 121993219 * C < 403875000 * 32 * R * (7 - 5 * R)) :
    C < p.cost := by
  have hm : R * (7 - 5 * R) ≤ p.ρ * (7 - 5 * p.ρ) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 5 * (R + p.ρ) - 7 by linarith)]
  have hk : 0 ≤ R * (7 - 5 * R) := mul_nonneg (by linarith) (by linarith)
  unfold cost
  linarith only [hcap, mul_le_mul_of_nonneg_right (frequency_bound ha hb hs h) hk,
    mul_le_mul_of_nonneg_left hm (sq_nonneg p.W)]

end
end Mhd.RankOneKypInteriorExclusion
