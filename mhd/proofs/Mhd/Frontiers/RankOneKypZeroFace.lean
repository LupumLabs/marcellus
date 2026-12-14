import Mhd.Frontiers.RankOneKypStorageRigidity
import Mhd.Frontiers.RankOneKypTransverse

/-! Global minimization on the zero-trace face of the four-entry chart. -/

namespace Mhd.RankOneKypZeroFace

open RankOneKypLowerCertificates ReducedPoint RankOneKypCollisionBase
open RankOneKypSparseChart RankOneKypTailBounds RankOneKypOuterProjection
open RankOneKypRecoveryArcs RankOneKypStorageRigidity RankOneKypTraceGap

noncomputable section

/-- The common trace of the two projected pencils. -/
def traceSlack (p : ReducedPoint) : ℝ :=
  4 / 5 - 15 / 4 * (p.z ^ 2 + p.w ^ 2 + 2 * p.y ^ 2)

/-- The two coordinates of the collision curve, retaining the branch with zero transverse entry. -/
def transverse (p : ReducedPoint) : ℝ := 75 * p.w ^ 2 / 16
def ordinate (p : ReducedPoint) : ℝ := 75 * p.y ^ 2 / 16

variable {p : ReducedPoint}

/-- The diagonals alone bound the separation, even without ordering the endpoints. -/
theorem ratio_gap (h : p.DiagonalFeasible 1) (hd : p.DiagonalFeasible p.ρ) :
    |p.ρ - 1| ≤ traceSlack p / 2 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨d₁, d₂, d₃, d₄⟩ := hd
  dsimp only [p1, p2, p3, p4] at h₁ h₂ h₃ h₄ d₁ d₂ d₃ d₄
  have hz : 2 ≤ 4 * (p.W * p.z) := by linarith only [h₁, h₂, sq_nonneg p.z, sq_nonneg p.w]
  have hm : |4 * (p.W * p.z) * (p.ρ - 1)| ≤ traceSlack p := by
    rw [abs_le, traceSlack]
    exact ⟨by linarith only [d₁, d₂, h₃, h₄], by linarith only [h₁, h₂, d₃, d₄]⟩
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 4 * (p.W * p.z) by linarith only [hz])] at hm
  linarith only [hm, mul_le_mul_of_nonneg_right hz (abs_nonneg (p.ρ - 1))]

private theorem diagonals_zero {s : ℝ} (hd : p.DiagonalFeasible s) (ht : traceSlack p = 0) :
    p.p1 s = 0 ∧ p.p2 s = 0 ∧ p.p3 s = 0 ∧ p.p4 s = 0 := by
  have h := (OuterFeasible.trace_eq (p := p) s).trans ht
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hd
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- No ratio bound is needed. At the first endpoint both determinant tests are
retained to force the off-diagonals to vanish. -/
theorem trace_zero_iff (h : Endpoint p 1) (hd : p.DiagonalFeasible p.ρ) :
    traceSlack p = 0 ↔ p.ρ = 1 ∧ p.p1 1 = 0 ∧ p.p2 1 = 0 ∧ p.p3 1 = 0 ∧
      p.p4 1 = 0 ∧ p.p14 1 = 0 ∧ p.p23 1 = 0 := by
  constructor
  · intro ht
    obtain ⟨e₁, e₂, e₃, e₄⟩ := diagonals_zero h.diagonal ht
    refine ⟨?_, e₁, e₂, e₃, e₄, ?_, ?_⟩
    · simpa only [ht, zero_div, abs_nonpos_iff, sub_eq_zero] using ratio_gap h.diagonal hd
    · have hm := h.block14
      rw [det14, e₁, zero_mul] at hm
      nlinarith
    · have hm := h.block23
      rw [det23, e₂, zero_mul] at hm
      nlinarith
  · rintro ⟨_, e₁, e₂, e₃, e₄, _, _⟩
    unfold traceSlack
    rw [← OuterFeasible.trace_eq (p := p) 1, e₁, e₂, e₃, e₄]
    ring

/-- The two off-diagonal equations eliminate the rotations by polynomial
multiplication alone. In particular, the implication holds even when w = 0. -/
private theorem eliminate (e₁₄ : p.p14 1 = 0) (e₂₃ : p.p23 1 = 0)
    (hz : p.z ^ 2 = 16 / 75 * (1 - transverse p - 2 * ordinate p))
    (hg : p.W * p.z = (7 - 4 * ordinate p) / 10)
    (hb : p.B * p.y = (4 * ordinate p - 7) / 20)
    (ha : p.A * p.x = (5 + 4 * transverse p) / 20) :
    curve (transverse p) (ordinate p) = 0 := by
  let D := p.A * p.w * p.y * p.z
  have hd : D = (4 * ordinate p - 7) / 20 * p.z ^ 2 +
      (7 - 4 * ordinate p) / 10 * p.y ^ 2 - 15 / 8 * p.y ^ 2 * p.z ^ 2 := by
    rw [← hb, ← hg]
    unfold D
    unfold p14 at e₁₄
    linear_combination -p.y * p.z / 2 * e₁₄
  have he : D ^ 2 - D * ((4 * ordinate p - 7) / 20) * p.w ^ 2 -
      ((7 - 4 * ordinate p) / 10) * ((5 + 4 * transverse p) / 20) * p.w ^ 2 * p.y ^ 2 -
      (15 / 8) * D * p.w ^ 2 * p.y ^ 2 = 0 := by
    rw [← hb, ← hg, ← ha]
    unfold D
    unfold p23 at e₂₃
    linear_combination p.A * p.w ^ 2 * p.z * p.y ^ 2 / 2 * e₂₃
  rw [hd, hz] at he
  unfold curve transverse ordinate at *
  linear_combination -140625 / 16 * he

/-- Every zero trace gives a point on the exact curve at the stated price.
These are necessary conditions. No converse for arbitrary roots is used. -/
theorem curve_and_price (h : Endpoint p 1) (hd : p.DiagonalFeasible p.ρ)
    (ht : traceSlack p = 0) :
    curve (transverse p) (ordinate p) = 0 ∧
      p.cost * (1 - transverse p - 2 * ordinate p) = 3 * (4 * ordinate p - 7) ^ 2 := by
  obtain ⟨hρ, _, e₂, e₃, e₄, e₁₄, e₂₃⟩ := (trace_zero_iff h hd).mp ht
  unfold traceSlack at ht
  unfold p2 at e₂
  unfold p3 at e₃
  unfold p4 at e₄
  have hz : p.z ^ 2 = 16 / 75 * (1 - transverse p - 2 * ordinate p) := by
    unfold transverse ordinate
    linarith only [ht]
  have hg : p.W * p.z = (7 - 4 * ordinate p) / 10 := by
    unfold ordinate
    linarith only [e₃, e₄]
  refine ⟨eliminate e₁₄ e₂₃ hz hg ?_ ?_, ?_⟩
  · unfold ordinate
    linarith only [e₄]
  · unfold transverse
    linarith only [e₂]
  · have hw : p.W ^ 2 * p.z ^ 2 = ((7 - 4 * ordinate p) / 10) ^ 2 := by
      rw [← mul_pow, hg]
    rw [hz] at hw
    rw [cost, hρ]
    linear_combination 300 * hw

/-- Price quartic obtained by eliminating the transverse square. -/
def quartic (C t : ℝ) : ℝ :=
  4 * t * (7 * t - 1) * C ^ 2 - 21 * (7 - 4 * t) * (24 * t ^ 2 - 6 * t + 7) * C +
    126 * (7 - 4 * t) ^ 4

/-- The price substitution clears the transverse square without a sign choice. -/
theorem quartic_identity {u t C : ℝ}
    (hc : C * (1 - u - 2 * t) = 3 * (4 * t - 7) ^ 2) :
    (4 * t - 7) * quartic C t = C ^ 2 * curve u t := by
  have hu : C * (1 - 2 * t) - 3 * (4 * t - 7) ^ 2 = C * u := by linarith only [hc]
  calc
    _ = (56 * t - 98) * (C * (1 - 2 * t) - 3 * (4 * t - 7) ^ 2) ^ 2 +
        (56 * t ^ 2 - 462 * t + 147) * C * (C * (1 - 2 * t) - 3 * (4 * t - 7) ^ 2) -
        (24 * t - 7) ^ 2 * C ^ 2 := by unfold quartic; ring
    _ = C ^ 2 * curve u t := by rw [hu]; unfold curve; ring

theorem quartic_zero {u t C : ℝ} (ht : t ≤ 1 / 2) (hf : curve u t = 0)
    (hc : C * (1 - u - 2 * t) = 3 * (4 * t - 7) ^ 2) : quartic C t = 0 := by
  apply mul_left_cancel₀ (show 4 * t - 7 ≠ 0 by linarith only [ht])
  rw [quartic_identity hc, hf, mul_zero, mul_zero]

private def slope (C t : ℝ) : ℝ :=
  (56 * t - 4) * C ^ 2 + (6048 * t ^ 2 - 8064 * t + 1470) * C - 2016 * (7 - 4 * t) ^ 3

private theorem double_root (r : Root) :
    quartic r.point.cost r.q = 0 ∧ slope r.point.cost r.q = 0 := by
  have hc := (eq_div_iff r.radicand_pos.ne').mp r.cost_eq
  have hu : r.point.cost * (1 - 2 * r.q) - 3 * (4 * r.q - 7) ^ 2 =
      r.point.cost * r.p := by linarith only [hc]
  have ht : r.q ≤ 1 / 2 := by linarith only [r.q_bounds.2]
  have hq := quartic_zero ht r.curve_eq hc
  refine ⟨hq, ?_⟩
  -- The linear relation for the collision root cancels the residual derivative.
  have hid (C t : ℝ) :
      (4 * t - 7) ^ 2 * slope C t = 16 * (4 * t - 7) * quartic C t +
        2 * C * ((336 * t ^ 2 + 1008 * t + 147) * (C * (1 - 2 * t) - 3 * (4 * t - 7) ^ 2) -
          C * (245 - 546 * t - 1776 * t ^ 2 - 224 * t ^ 3)) := by
    unfold quartic slope
    ring
  have he := hid r.point.cost r.q
  rw [hq, hu, ← r.p_relation] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 (show 4 * r.q - 7 ≠ 0 by linarith only [ht]))
  linear_combination he

/-- Exact double-root factorization at the isolated collision root. -/
theorem factorization (r : Root) (t : ℝ) :
    let C := r.point.cost
    quartic C t = 32256 * (t - r.q) ^ 2 * (t ^ 2 + (C / 16 - 7 + 2 * r.q) * t +
      (C ^ 2 / 1152 - C / 8 + 147 / 8 + (C / 8 - 14) * r.q + 3 * r.q ^ 2)) := by
  obtain ⟨hq, hs⟩ := double_root r
  dsimp only
  unfold quartic at hq ⊢
  unfold slope at hs
  linear_combination hq + (t - r.q) * hs

private theorem price_bounds (r : Root) : 229 < r.point.cost ∧ r.point.cost < 230 :=
  ⟨by linarith only [r.cost_bounds.1], by linarith only [r.cost_bounds.2]⟩

/-- Keeping the positive price-dependent terms in the last factor gives a
uniform bound of 36, sufficient for a quantitative price gap. -/
theorem quartic_growth (r : Root) {t : ℝ} (ht : 0 ≤ t) :
    32256 * (t - r.q) ^ 2 * 36 ≤ quartic r.point.cost t := by
  have hc := (price_bounds r).1
  have hb : 0 ≤ r.point.cost / 16 - 7 + 2 * r.q := by linarith only [hc, r.q_pos]
  rw [factorization]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [sq_nonneg t, mul_nonneg hb ht, sq_nonneg (r.point.cost - 229), hc,
    mul_le_mul_of_nonneg_right hc.le r.q_pos.le, r.q_bounds.1, sq_nonneg r.q]

-- The negative secant slope with respect to price, also defined on the diagonal.
private def secant (c d t : ℝ) : ℝ :=
  21 * (7 - 4 * t) * (24 * t ^ 2 - 6 * t + 7) - 4 * t * (7 * t - 1) * (c + d)

private theorem secant_bounds {c d t : ℝ} (hl : 0 ≤ c + d) (hu : c + d ≤ 530)
    (ht : 0 ≤ t) (ht' : t ≤ 3 / 10) : 0 < secant c d t ∧ secant c d t ≤ 1110 := by
  have hk : 29 / 5 ≤ 7 - 4 * t := by linarith only [ht']
  have hr : 53 / 8 ≤ 24 * t ^ 2 - 6 * t + 7 := by linarith only [sq_nonneg (t - 1 / 8)]
  have hp : (7 - 4 * t) * (24 * t ^ 2 - 6 * t + 7) ≤ 49 := by
    linarith only [mul_le_mul_of_nonneg_left ht' ht, pow_nonneg ht 3, ht]
  have hm : 4 * t * (7 * t - 1) ≤ 33 / 25 := by
    linarith only [mul_le_mul_of_nonneg_left ht' ht, ht']
  have hn : -(1 / 7) ≤ 4 * t * (7 * t - 1) := by linarith only [sq_nonneg (14 * t - 1)]
  unfold secant
  constructor
  · linarith only [mul_le_mul hk hr (by norm_num) (by linarith only [hk]),
      mul_le_mul_of_nonneg_right hm hl, hu]
  · linarith only [hp, mul_le_mul_of_nonneg_right hn hl, hu]

/-- One-sided transport of the quartic to a lower price. -/
theorem quartic_price {c C t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 3 / 10)
    (hl : 0 ≤ c) (hc : c ≤ C) (hh : C ≤ 230) :
    quartic c t ≤ quartic C t + 1110 * (C - c) := by
  have hs := (secant_bounds (c := c) (d := C) (add_nonneg hl (hl.trans hc))
    (by linarith only [hc, hh]) ht ht').2
  unfold secant at hs
  unfold quartic
  linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hc)]

private theorem gap_in_box (r : Root) {t C : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 3 / 10)
    (hc : 0 ≤ C) (hc' : C ≤ 300) (hq : quartic C t = 0) :
    r.point.cost + 1024 * (t - r.q) ^ 2 ≤ C := by
  obtain ⟨h₁, h₂⟩ := price_bounds r
  obtain ⟨hs, hs'⟩ := secant_bounds (c := C) (d := r.point.cost)
    (by linarith only [h₁, hc]) (by linarith only [h₂, hc']) ht ht'
  have he : secant C r.point.cost t * (C - r.point.cost) = quartic r.point.cost t := by
    unfold secant
    unfold quartic at hq ⊢
    linear_combination -hq
  have hg := quartic_growth r ht
  rw [← he] at hg
  have hd : 0 ≤ C - r.point.cost := nonneg_of_mul_nonneg_right
    ((show 0 ≤ 32256 * (t - r.q) ^ 2 * 36 by positivity).trans hg) hs
  linarith only [hg, mul_le_mul_of_nonneg_right hs' hd, sq_nonneg (t - r.q)]

/-- The price gap holds on every component of the nonnegative collision curve
in the trace simplex. For large ordinates the diagonal price alone suffices. -/
theorem curve_price_growth (r : Root) {u t C : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    (ht' : t ≤ 1 / 2) (hc : 0 ≤ C) (hf : curve u t = 0)
    (he : C * (1 - u - 2 * t) = 3 * (4 * t - 7) ^ 2) :
    r.point.cost + 1024 * (t - r.q) ^ 2 ≤ C := by
  have hprice := (price_bounds r).2
  rcases le_total t (3 / 10) with h | h
  · rcases le_total C 300 with hC | hC
    · exact gap_in_box r ht h hc hC (quartic_zero ht' hf he)
    · have hl : 0 ≤ 1 / 4 + (t - r.q) := by linarith only [ht, r.q_bounds.2]
      have hh : 0 ≤ 1 / 4 - (t - r.q) := by linarith only [h, r.q_bounds.1]
      linarith only [mul_nonneg hl hh, hprice, hC]
  have hp : 3 * (4 * t - 7) ^ 2 ≤ C * (1 - 2 * t) := by
    linarith only [he, mul_nonneg hu hc]
  have hs : 0 < 1 - 2 * t := by
    have hne : 4 * t - 7 ≠ 0 := by linarith only [ht']
    exact pos_of_mul_pos_right ((mul_pos (by norm_num) (sq_pos_of_ne_zero hne)).trans_le hp) hc
  have hg : (t - r.q) ^ 2 ≤ 27 / 100 * (t - 23 / 100) := by
    have h₁ : 0 ≤ t - r.q := by linarith only [h, r.q_bounds.2]
    have h₂ : t - r.q ≤ 27 / 100 := by linarith only [ht', r.q_bounds.1]
    linarith only [mul_le_mul_of_nonneg_left h₂ h₁, r.q_bounds.1]
  apply le_of_mul_le_mul_right _ hs
  linarith only [hp, h, hg, mul_le_mul_of_nonneg_right hprice.le hs.le,
    mul_le_mul_of_nonneg_left (show 1 - 2 * t ≤ 2 / 5 by linarith only [h])
      (sq_nonneg (t - r.q)), sq_nonneg (t - 3 / 10)]

/-- Global quantitative lower bound on the zero-trace face. Neither a price cap
nor sign assumptions on the rotations or the transverse entry are needed. -/
theorem cost_growth (r : Root) (h : Endpoint p 1) (hd : p.DiagonalFeasible p.ρ)
    (ht : traceSlack p = 0) :
    r.point.cost + 1024 * (ordinate p - r.q) ^ 2 ≤ p.cost := by
  obtain ⟨hf, he⟩ := curve_and_price h hd ht
  have hρ := ((trace_zero_iff h hd).mp ht).1
  refine curve_price_growth r (by unfold transverse; positivity) (by unfold ordinate; positivity)
    ?_ ?_ hf he
  · unfold ordinate
    unfold traceSlack at ht
    linarith only [ht, sq_nonneg p.z, sq_nonneg p.w]
  · rw [cost, hρ]
    norm_num
    positivity

/-- On the exceptional branch the price is forced, without claiming that
every root of the eliminant reconstructs to a feasible point. -/
theorem cost_of_w_zero (h : Endpoint p 1) (hd : p.DiagonalFeasible p.ρ)
    (ht : traceSlack p = 0) (hw : p.w = 0) :
    ordinate p = 7 / 24 ∧ p.cost = 245 := by
  obtain ⟨hf, he⟩ := curve_and_price h hd ht
  have hu : transverse p = 0 := by simp [transverse, hw]
  rw [hu] at hf he
  unfold curve at hf
  have ht' : (24 * ordinate p - 7) ^ 2 = 0 := by linear_combination -hf
  have hq : ordinate p = 7 / 24 := by linarith only [sq_eq_zero_iff.mp ht']
  rw [hq] at he
  exact ⟨hq, by linarith only [he]⟩

/-- Matching the exceptional branch with the signed boundary also supplies
a feasible point there. No extra price bound is imposed on this branch. -/
theorem boundary_iff :
    (OuterFeasible p ∧ 0 < p.A ∧ 0 < p.B ∧ traceSlack p = 0 ∧ p.w = 0) ↔
      p = RankOneKypTransverse.boundary := by
  constructor
  · rintro ⟨h, ha, hb, ht, hw⟩
    have hc := (cost_of_w_zero ⟨h.diag_one, h.det14_one, h.det23_one⟩ h.diag_rho ht hw).2
    exact RankOneKypTransverse.eq_boundary h ha hb hc.le (by simp [P, hw])
  · rintro rfl
    obtain ⟨h, ha, hb, _, _⟩ := RankOneKypTransverse.boundary_attains
    refine ⟨h, ha, hb, ?_, rfl⟩
    dsimp only [traceSlack, RankOneKypTransverse.boundary]
    rw [neg_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num

/-- The cost sublevel consists of the collision point in the nonnegative
rotation chart. The first off-diagonal restores the sign of the transverse
entry, using the known positive product A⋆w⋆ at the collision. -/
theorem sublevel_iff (r : Root) (h : Endpoint p 1) (hd : p.DiagonalFeasible p.ρ)
    (ht : traceSlack p = 0) (hW : 0 ≤ p.W) (hA : 0 ≤ p.A) (hB : 0 ≤ p.B) :
    p.cost ≤ r.point.cost ↔ p = r.point := by
  refine ⟨fun hc => ?_, by rintro rfl; exact le_rfl⟩
  have hg := cost_growth r h hd ht
  have he : p.cost = r.point.cost := by linarith only [hc, hg, sq_nonneg (ordinate p - r.q)]
  have hq : ordinate p = r.q := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith only [hc, hg, sq_nonneg (ordinate p - r.q)]))
  have hf := (curve_and_price h hd ht).2
  rw [he, hq] at hf
  have hp : transverse p = r.p := by
    apply mul_left_cancel₀ (show r.point.cost ≠ 0 by linarith only [(price_bounds r).1])
    linarith only [hf, (eq_div_iff r.radicand_pos.ne').mp r.cost_eq]
  obtain ⟨hρ, _, e₂, e₃, e₄, e₁₄, _⟩ := (trace_zero_iff h hd).mp ht
  have hW' : p.W = r.W := by
    apply (sq_eq_sq₀ hW r.W_pos.le).mp
    change 32 * p.W ^ 2 * p.ρ * (7 - 5 * p.ρ) = 32 * r.W ^ 2 * 1 * (7 - 5 * 1) at he
    rw [hρ] at he
    linarith only [he]
  unfold ordinate at hq
  unfold transverse at hp
  unfold p2 at e₂
  unfold p3 at e₃
  unfold p4 at e₄
  unfold p14 at e₁₄
  have hz : p.z = r.z := by
    rw [hW'] at e₃
    apply mul_left_cancel₀ r.W_pos.ne'
    linarith only [e₃, e₄, hq, r.W_mul_z]
  have hBy : p.B * p.y = r.B * r.y := by linarith only [e₄, hq, r.B_mul_y]
  have hy : p.y = r.y := by
    have hneg := neg_of_mul_neg_right (hBy.trans_lt (mul_neg_of_pos_of_neg r.B_pos r.y_neg)) hB
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show p.y ^ 2 = r.y ^ 2 by
      linarith only [hq, r.y_sq]) with h' | h'
    · exact h'
    · linarith only [h', hneg, r.y_neg]
  rw [hy] at hBy
  have hB' := mul_right_cancel₀ r.y_neg.ne hBy
  rw [hB', hz, hW', hy] at e₁₄
  have hAw : p.A * p.w = r.A * r.w := by linarith only [e₁₄, r.A_mul_w]
  have hw : p.w = r.w := by
    have hpos := pos_of_mul_pos_right ((mul_pos r.A_pos r.w_pos).trans_eq hAw.symm) hA
    apply (sq_eq_sq₀ hpos.le r.w_pos.le).mp
    linarith only [hp, r.w_sq]
  rw [hw] at hAw
  have hA' := mul_right_cancel₀ r.w_pos.ne' hAw
  rw [hA'] at e₂
  have hx : p.x = r.x := by
    apply mul_left_cancel₀ r.A_pos.ne'
    linarith only [e₂, hp, r.A_mul_x]
  change ReducedPoint.mk p.x p.z p.w p.y p.A p.B p.W p.ρ = _
  rw [hx, hz, hw, hy, hA', hB', hW', hρ]
  rfl

/-- Attainment as well as uniqueness, with no presumed neighborhood or price cap. -/
theorem unique_minimum (r : Root) :
    ∃! p : ReducedPoint, Endpoint p 1 ∧ Endpoint p p.ρ ∧ 0 < p.W ∧ 0 < p.A ∧
      0 < p.B ∧ traceSlack p = 0 ∧ p.cost ≤ r.point.cost := by
  obtain ⟨h₁, h₂, h₃, h₄, h₁₄, h₂₃⟩ := r.zero_entries
  have h : Endpoint r.point 1 := by
    constructor <;> simp [DiagonalFeasible, det14, det23, h₁, h₂, h₃, h₄, h₁₄, h₂₃]
  refine ⟨r.point, ⟨h, h, r.W_pos, r.A_pos, r.B_pos, ?_, le_rfl⟩, ?_⟩
  · exact (trace_zero_iff h h.diagonal).mpr ⟨rfl, r.zero_entries⟩
  · rintro q ⟨h₁, hd, hw, ha, hb, ht, hc⟩
    exact (sublevel_iff r h₁ hd.diagonal ht hw.le ha.le hb.le).mp hc

/-- Arbitrary rotation signs give exactly the same minimizer after conjugation. -/
theorem folded_sublevel_iff (r : Root) (h : OuterFeasible p) (ht : traceSlack p = 0) :
    p.cost ≤ r.point.cost ↔ signFold p = r.point := by
  have hf := h.fold_feasible
  have ht' : traceSlack (signFold p) = 0 := by
    have sign_sq {a c : ℝ} (he : c * a = |a|) (hp : 0 < c * a) : c ^ 2 = 1 := by
      have hn : a ≠ 0 := abs_pos.mp (he ▸ hp)
      apply mul_right_cancel₀ (pow_ne_zero 2 hn)
      rw [← mul_pow, he, sq_abs, one_mul]
    have hA := signFold_A p
    have hB := signFold_B p
    dsimp only [signFold] at hA hB
    simpa only [traceSlack, signFold, mul_pow, sign_sq hA h.fold_A_pos, sign_sq hB h.fold_B_pos,
      one_mul] using ht
  exact sublevel_iff r ⟨hf.diag_one, hf.det14_one, hf.det23_one⟩ hf.diag_rho ht'
    h.W_pos.le h.fold_A_pos.le h.fold_B_pos.le

open Matrix RankOneKypRecoveryBounds RankOneKypPerspective

variable {U V : Mat4} {a b W ρ : ℝ}

/-- It is the trace after parity projection that enters the scalar theorem. -/
theorem projected_trace (U : Mat4) (a b ρ : ℝ) (hW : 0 < W) :
    (pencil (storage (ofStorage U a b W ρ)) a b W (4 / 3)).trace =
      traceSlack (ofStorage U a b W ρ) := by
  let p := ofStorage U a b W ρ
  have h := terminal_pencil_eq_blocks p (show p.W ≠ 0 from hW.ne') 1
  have ha : p.A / p.W = a := by change W * a / W = a; field_simp
  have hb : p.B / p.W = b := by change W * b / W = b; field_simp
  rw [ha, hb, one_mul] at h
  change (pencil (storage p) a b p.W (4 / 3)).trace = traceSlack p
  rw [h]
  simpa [Matrix.trace, Fin.sum_univ_four, cons_val_two, cons_val_three, traceSlack]
    using OuterFeasible.trace_eq (p := p) 1

-- A commuting matrix which kills the two lower columns also kills their images
-- under the skew matrix. The fixed coupling recovers column zero, then a recovers one.
private theorem commuting_zero {E : Mat4} (ha : a ≠ 0) (hg : E * lowerProjector = 0)
    (hc : E * skew a b = skew a b * E) : E = 0 := by
  have h₂ (i : Fin 4) : E i 2 = 0 := by
    simpa [lowerProjector, mul_diagonal, cons_val_two] using congrFun (congrFun hg i) 2
  have h₃ (i : Fin 4) : E i 3 = 0 := by
    simpa [lowerProjector, mul_diagonal, cons_val_three] using congrFun (congrFun hg i) 3
  have h₀ (i : Fin 4) : E i 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four, skew, cons_val_two, cons_val_three, h₂, h₃]
      using congrFun (congrFun hc i) 2
  have h₁ (i : Fin 4) : E i 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four, skew, cons_val_two, cons_val_three, h₂, h₀, ha]
      using congrFun (congrFun hc i) 0
  ext i j
  fin_cases j
  exact h₀ i
  exact h₁ i
  exact h₂ i
  exact h₃ i

private theorem storage_injective (ha : a ≠ 0) (hW : 0 < W)
    (hg : (U - V) * lowerProjector = 0)
    (he : pencil U a b W (4 / 3) = pencil V a b W (4 / 3)) : U = V := by
  have hq : (U - (6 / 5 : ℝ) • 1) * lowerProjector =
      (V - (6 / 5 : ℝ) • 1) * lowerProjector := by
    rw [Matrix.sub_mul, Matrix.sub_mul, sub_left_inj]
    rwa [← sub_eq_zero, ← Matrix.sub_mul]
  have hq' := congrArg Matrix.transpose hq
  rw [transpose_mul, transpose_mul, (isHermitian_iff_isSymm.mp
      lowerProjector_posSemidef.isHermitian).eq] at hq'
  have hp : terminalPenalty U = terminalPenalty V := by
    dsimp only [terminalPenalty]
    rw [hq, Matrix.mul_assoc, hq', ← Matrix.mul_assoc]
  rw [pencil_terminal_eq, pencil_terminal_eq, hp, sub_left_inj, add_right_inj, drift, drift,
    smul_right_inj (show 2 * W ≠ 0 by positivity)] at he
  apply sub_eq_zero.mp
  apply commuting_zero (b := b) ha hg
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_eq_sub_iff_add_eq_add]
  rw [sub_eq_sub_iff_add_eq_add] at he
  simpa only [add_comm] using he

/-- Everywhere on the projected zero face the full storage is already sparse.
The trace decomposition first forces equality of the two penalized columns. -/
theorem storage_eq_of_trace_zero (h : TerminalFeasible U a b W ρ)
    (ht : traceSlack (ofStorage U a b W ρ) = 0) :
    U = storage (ofStorage U a b W ρ) := by
  have htrace := (projected_trace U a b ρ h.w_pos).trans ht
  have hp := projected_pencil_posSemidef (W := W) (ρ := ρ) h.symmetric h.pencil_w
  have hp0 := hp.trace_eq_zero_iff.mp htrace
  rw [trace_decomp h.symmetric] at htrace
  have hg : forgotten U * lowerProjector = 0 := by
    apply entrySq_eq_zero.mp
    linarith only [htrace, h.pencil_w.trace_nonneg, entrySq_nonneg (forgotten U * lowerProjector)]
  have hf : pencil U a b W (4 / 3) = 0 := by
    apply h.pencil_w.trace_eq_zero_iff.mp
    simpa [entrySq_eq_zero.mpr hg] using htrace
  have ha : a ≠ 0 := by
    intro he
    have hlo := (outer_of_terminal h).α_lower
    norm_num [α, ofStorage, he] at hlo
  exact storage_injective ha h.w_pos hg (hf.trans hp0.symm)

/-- Complete full-storage classification in the nonnegative rotation chart.
The hypothesis on the trace refers to the projected pencil. -/
theorem terminal_sublevel_iff (r : Root) :
    (TerminalFeasible U a b W ρ ∧ 0 ≤ a ∧ 0 ≤ b ∧ traceSlack (ofStorage U a b W ρ) = 0 ∧
      (ofStorage U a b W ρ).cost ≤ r.point.cost) ↔
    U = storage r.point ∧ a = r.A / r.W ∧ b = r.B / r.W ∧ W = r.W ∧ ρ = 1 := by
  constructor
  · rintro ⟨h, ha, hb, ht, hc⟩
    have ho := outer_of_terminal h
    have he := (sublevel_iff r ⟨ho.diag_one, ho.det14_one, ho.det23_one⟩ ho.diag_rho ht
      h.w_pos.le (mul_nonneg h.w_pos.le ha) (mul_nonneg h.w_pos.le hb)).mp hc
    have hw : W = r.W := congrArg ReducedPoint.W he
    have hA : W * a = r.A := congrArg ReducedPoint.A he
    have hB : W * b = r.B := congrArg ReducedPoint.B he
    refine ⟨(storage_eq_of_trace_zero h ht).trans (congrArg storage he), ?_, ?_, hw,
      congrArg ReducedPoint.ρ he⟩
    · rw [eq_div_iff r.W_pos.ne', ← hw, mul_comm, hA]
    · rw [eq_div_iff r.W_pos.ne', ← hw, mul_comm, hB]
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    have he : ofStorage (storage r.point) (r.A / r.W) (r.B / r.W) r.W 1 = r.point := by
      simp [ofStorage, storage, Root.point, cons_val_two, cons_val_three,
        mul_div_cancel₀ _ r.W_pos.ne']
    rw [he]
    refine ⟨r.terminal_feasible, (div_pos r.A_pos r.W_pos).le,
      (div_pos r.B_pos r.W_pos).le, ?_, le_rfl⟩
    change 4 / 5 - 15 / 4 * (r.z ^ 2 + r.w ^ 2 + 2 * r.y ^ 2) = 0
    rw [r.trace_sq]
    norm_num

end
end Mhd.RankOneKypZeroFace
