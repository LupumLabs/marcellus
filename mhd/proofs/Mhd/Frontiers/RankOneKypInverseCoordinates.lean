import Mhd.Frontiers.RankOneKypScalarInverseResiduals
import Mhd.Frontiers.RankOneKypOpening
import Mhd.Frontiers.RankOneKypGrowthData

/-! Quantitative reconstruction from the ordinate with both rotations free. -/

namespace Mhd.RankOneKypInverseCoordinates

open RankOneKypLowerCertificates ReducedPoint RankOneKypTailBounds
open RankOneKypScalarInverse RankOneKypCollisionBase RankOneKypZeroFace RankOneKypGrowthData

noncomputable section

variable {r : Root} {p : ReducedPoint} {u : ℝ}

private theorem product {a b m n : ℝ} (ha : |a| ≤ m) (hb : |b| ≤ n) :
    -(m * n) ≤ a * b ∧ a * b ≤ m * n :=
  abs_le.mp (product_bound ha hb)

private theorem cancel {a b m n : ℝ} (ha : m ≤ a) (hm : 0 < m)
    (hb : |a * b| ≤ m * n) : |b| ≤ n := by
  rw [abs_mul, abs_of_pos (hm.trans_le ha)] at hb
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans hb) hm

/-- The radius controls the ordinate linearly. Trace and price errors are smaller. -/
private structure Tube (r : Root) (p : ReducedPoint) (u : ℝ) : Prop where
  feasible : OuterFeasible p
  left : 0 < p.A
  right : 0 < p.B
  small : u ≤ 1 / 1000
  trace : traceSlack p ≤ u / 1000
  price : r.point.cost ≤ p.cost
  excess : p.cost - r.point.cost ≤ u / 10
  near : |ordinate p - r.q| ≤ u

namespace Tube

variable (h : Tube r p u)
include h

private theorem radius : 0 ≤ u := (abs_nonneg _).trans h.near

private theorem frequency : |p.W - r.W| ≤ u / 500 := by
  have hd := (le_abs_self _).trans (ratio_gap h.feasible.diag_one h.feasible.diag_rho)
  have hl := h.feasible.rho_one_le
  have hu : p.ρ ≤ 101 / 100 := by linarith only [hd, h.trace, h.small]
  have he : p.cost - r.point.cost =
      64 * (p.W ^ 2 - r.W ^ 2) - 32 * p.W ^ 2 * ((p.ρ - 1) * (5 * p.ρ - 2)) := by
    simp only [cost, Root.point]
    ring
  have hk : 0 ≤ (p.ρ - 1) * (5 * p.ρ - 2) :=
    mul_nonneg (sub_nonneg.mpr hl) (by linarith only [hl])
  have hk' : (p.ρ - 1) * (5 * p.ρ - 2) ≤ 2 * (u / 1000) := by
    linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hl), hd, h.trace, hl]
  have hn := mul_nonneg (sq_nonneg p.W) hk
  have hw : r.W ≤ p.W := (sq_le_sq₀ r.W_pos.le h.feasible.W_pos.le).mp
    (by linarith only [he, hn, h.price])
  have hw' : p.W ^ 2 ≤ 4 := by
    have hb : (p.ρ - 1) * (5 * p.ρ - 2) ≤ 1 / 100 := by linarith only [hk', h.small]
    have hr := mul_self_le_mul_self r.W_pos.le r.W_bounds.2.le
    linarith only [he, mul_le_mul_of_nonneg_left hb (sq_nonneg p.W), hr, h.excess, h.small]
  rw [abs_of_nonneg (sub_nonneg.mpr hw)]
  have hx : 37 / 10 ≤ p.W + r.W := by linarith only [hw, r.W_bounds.1]
  linarith only [he, h.excess, mul_le_mul hw' hk' hk (by norm_num),
    mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hw), h.radius]

private theorem z_near : |p.z - r.z| ≤ 22 / 100 * u := by
  obtain ⟨d₃, d₄⟩ := h.feasible.diag_one.2.2
  have ht := (entry_bounds h.feasible).1.trans h.trace
  obtain ⟨hl, hh⟩ := abs_le.mp h.near
  obtain ⟨hw, hw'⟩ := product h.frequency h.feasible.z_bound
  unfold p3 p4 at ht
  unfold p3 at d₃
  unfold p4 at d₄
  unfold ordinate at hl hh
  apply cancel (a := r.W) (m := 189 / 100) (by linarith only [r.W_bounds.1]) (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [hl, hh, hw, hw', d₃, d₄, ht, r.W_mul_z, h.radius]

private theorem y_near : |p.y - r.y| ≤ 49 / 100 * u := by
  have hy := h.feasible.y_neg h.right
  obtain ⟨hl, hh⟩ := abs_le.mp h.near
  unfold ordinate at hl hh
  have hy' : p.y ≤ -22 / 100 := by
    by_contra! hbad
    linarith only [mul_nonpos_of_nonneg_of_nonpos (by linarith only [hbad] : 0 ≤ p.y + 22 / 100)
      (by linarith only [hy] : p.y - 22 / 100 ≤ 0), hl, h.small, r.q_bounds.1]
  apply cancel (a := -(p.y + r.y)) (m := 44 / 100) (by linarith only [hy', r.y_bounds.2])
    (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [hl, hh, r.y_sq, h.radius]

private theorem right_near : |p.B - r.B| ≤ 4 * u := by
  obtain ⟨d₃, d₄⟩ := h.feasible.diag_one.2.2
  have ht : p.p4 1 ≤ u / 1000 := by
    linarith only [(entry_bounds h.feasible).1, d₃, h.trace]
  obtain ⟨hl, hh⟩ := abs_le.mp h.near
  obtain ⟨hb, hb'⟩ := product (show |r.B| ≤ 1371 / 1000 by
    rw [abs_of_pos r.B_pos]; linarith only [r.B_bounds.2]) h.y_near
  unfold ordinate at hl hh
  unfold p4 at ht d₄
  have hy : 22 / 100 ≤ -p.y := by
    linarith only [(abs_le.mp h.y_near).2, h.small, r.y_bounds.2]
  apply cancel hy (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [hl, hh, hb, hb', d₄, ht, r.B_mul_y, h.radius]

-- The top sum retains cancellation between the z and z² increments.
private theorem transverse_sq : |p.w ^ 2 - r.w ^ 2| ≤ 31 / 100 * u := by
  obtain ⟨d₁, d₂, d₃, d₄⟩ := h.feasible.diag_one
  have he : p.p1 1 + p.p2 1 + p.p3 1 + p.p4 1 = traceSlack p := OuterFeasible.trace_eq 1
  have ht : p.p1 1 + p.p2 1 ≤ u / 1000 := by linarith only [he, h.trace, d₃, d₄]
  have hz : |4 * r.W - 15 / 4 * (p.z + r.z)| ≤ 52 / 10 := by
    rw [abs_le]
    obtain ⟨hl, hh⟩ := abs_le.mp h.z_near
    constructor <;> linarith only [hl, hh, h.small, r.z_bounds.1, r.z_bounds.2,
      r.W_bounds.1, r.W_bounds.2]
  obtain ⟨hl, hh⟩ := product hz h.z_near
  obtain ⟨hw, hw'⟩ := product h.frequency h.feasible.z_bound
  obtain ⟨h₁, h₂, _⟩ := r.zero_entries
  dsimp only [p1, p2, Root.point] at h₁ h₂ ht d₁ d₂
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, ht, d₁, d₂, hl, hh, hw, hw', h.radius]

private theorem transverse_near : |p.w - r.w| ≤ 3 / 2 * u := by
  have hc : p.cost ≤ 2293 / 10 := by linarith only [h.excess, h.small, r.cost_bounds.2]
  have hl := (RankOneKypOpening.ratio_bounds_of_cost_le_229_3 h.feasible h.left h.right hc).1
  have hm := (lt_div_iff₀ (show 0 < Z p by linarith only [h.feasible.Z_lower])).mp hl
  have hw : 0 < p.w := pos_of_mul_pos_right
    (show 0 < P p by linarith only [h.feasible.Z_lower, hm]) h.feasible.W_pos.le
  have hw' : 1 / 10 ≤ p.w := by
    apply (sq_le_sq₀ (by norm_num) hw.le).mp
    linarith only [(abs_le.mp h.transverse_sq).1, h.small,
      mul_self_le_mul_self (by norm_num) r.w_bounds.1.le]
  apply cancel (a := p.w + r.w) (m := 208 / 1000) (by linarith only [hw', r.w_bounds.1])
    (by norm_num)
  rw [abs_le]
  obtain ⟨hl', hh⟩ := abs_le.mp h.transverse_sq
  constructor <;> linarith only [hl', hh, h.radius]

private theorem left_product : |p.A * p.x - r.A * r.x| ≤ 3 / 10 * u := by
  have d₂ := h.feasible.diag_one.2.1
  have ht := (entry_bounds h.feasible).2.1.trans h.trace
  obtain ⟨hl, hh⟩ := abs_le.mp h.transverse_sq
  have h₂ := r.zero_entries.2.1
  dsimp only [p2, Root.point] at h₂ ht d₂
  rw [abs_le]
  constructor <;> linarith only [h₂, ht, d₂, hl, hh, h.radius]

private theorem left_difference :
    |p.z * (p.A - r.A) - r.W * (p.x - r.x)| ≤ 12 / 5 * u := by
  have ht : |p.p23 1| ≤ u / 2000 := by
    linarith only [(entry_bounds h.feasible).2.2.2, h.trace]
  have hb : |p.B + 15 / 8 * p.y| ≤ 1 := by
    obtain ⟨hl, hh⟩ := abs_le.mp h.right_near
    obtain ⟨hy, hy'⟩ := abs_le.mp h.y_near
    rw [abs_le]
    constructor <;> linarith only [hl, hh, hy, hy', h.small, r.B_bounds.1, r.B_bounds.2,
      r.y_bounds.1, r.y_bounds.2]
  have hb' : |p.B - r.B + 15 / 8 * (p.y - r.y)| ≤ 5 * u := by
    obtain ⟨hl, hh⟩ := abs_le.mp h.right_near
    obtain ⟨hy, hy'⟩ := abs_le.mp h.y_near
    rw [abs_le]
    constructor <;> linarith only [hl, hh, hy, hy', h.radius]
  obtain ⟨h₁, h₁'⟩ := product hb h.transverse_near
  obtain ⟨h₂, h₂'⟩ := product (show |r.w| ≤ 11 / 100 by
    rw [abs_of_pos r.w_pos]; linarith only [r.w_bounds.2]) hb'
  obtain ⟨h₃, h₃'⟩ := product (show |r.A| ≤ 142 / 100 by
    rw [abs_of_pos r.A_pos]; linarith only [r.A_bounds.2]) h.z_near
  obtain ⟨h₄, h₄'⟩ := product h.frequency h.feasible.x_bound
  obtain ⟨hl, hh⟩ := abs_le.mp ht
  have hz := r.zero_entries.2.2.2.2.2
  dsimp only [p23, Root.point] at hz hl hh
  rw [abs_le]
  constructor <;> linarith only [hl, hh, hz, h₁, h₁', h₂, h₂', h₃, h₃', h₄, h₄', h.radius]

-- The two equations have opposite x coefficients. Their determinant is a sum
-- of positive products, so no division by a small transverse entry is needed.
private theorem left_near : |p.A - r.A| ≤ 54 / 10 * u := by
  have hz : 32 / 100 ≤ p.z := by
    linarith only [(abs_le.mp h.z_near).1, h.small, r.z_bounds.1]
  have ha : p.A ≤ 3 / 2 := by
    by_contra! hg
    have hx : p.x ≤ r.x := by
      by_contra! hh
      linarith only [(abs_le.mp h.left_product).2, h.small,
        mul_lt_mul_of_pos_left hh h.left,
        mul_le_mul (show 8 / 100 ≤ p.A - r.A by linarith only [hg, r.A_bounds.2])
          r.x_bounds.1.le (by norm_num) (by linarith only [hg, r.A_bounds.2])]
    linarith only [(abs_le.mp h.left_difference).2, h.small, mul_le_mul hz
      (show 8 / 100 ≤ p.A - r.A by linarith only [hg, r.A_bounds.2]) (by norm_num) h.feasible.z_pos.le,
      mul_le_mul_of_nonneg_left hx r.W_pos.le]
  have hd : 32 / 100 * p.A + 34 / 100 ≤ p.A * p.z + r.W * r.x := by
    linarith only [mul_le_mul_of_nonneg_left hz h.left.le, mul_le_mul r.W_bounds.1.le
      r.x_bounds.1.le (by norm_num) r.W_pos.le]
  obtain ⟨hl, hh⟩ := product (le_of_eq (abs_of_pos h.left)) h.left_difference
  obtain ⟨hk, hk'⟩ := product (show |r.W| ≤ 19 / 10 by
    rw [abs_of_pos r.W_pos]; linarith only [r.W_bounds.2]) h.left_product
  apply cancel hd (by have := h.left; positivity)
  rw [abs_le]
  constructor <;> linarith only [hl, hh, hk, hk', mul_le_mul_of_nonneg_right ha h.radius, h.radius]

private theorem x_near : |p.x - r.x| ≤ u := by
  have ha : 14 / 10 ≤ p.A := by linarith only [r.A_bounds.1, (abs_le.mp h.left_near).1, h.small]
  obtain ⟨hl, hh⟩ := abs_le.mp h.left_product
  obtain ⟨hx, hx'⟩ := product (show |r.x| ≤ 19 / 100 by
    rw [abs_of_pos r.x_pos]; linarith only [r.x_bounds.2]) h.left_near
  apply cancel ha (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [hl, hh, hx, hx', h.radius]

end Tube

/-- A finite-difference inverse for all seven retained coordinates. -/
theorem coordinate_bound (h : OuterFeasible p) (ha : 0 < p.A) (hb : 0 < p.B)
    (hu : u ≤ 1 / 1000) (ht : traceSlack p ≤ u / 1000)
    (hc : r.point.cost ≤ p.cost) (he : p.cost - r.point.cost ≤ u / 10)
    (ho : |ordinate p - r.q| ≤ u) : distSq r p ≤ 49 * u ^ 2 := by
  have H : Tube r p u := ⟨h, ha, hb, hu, ht, hc, he, ho⟩
  have sq {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
    exact sq_le_sq.mpr (h.trans (le_abs_self _))
  rw [distSq_eq]
  linarith only [sq H.x_near, sq H.z_near, sq H.transverse_near, sq H.y_near,
    sq H.left_near, sq H.right_near, sq H.frequency, sq_nonneg u]

end
end Mhd.RankOneKypInverseCoordinates
