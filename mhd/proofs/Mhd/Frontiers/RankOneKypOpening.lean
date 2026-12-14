import Mhd.Frontiers.RankOneKypGlobal
import Mhd.Frontiers.RankOneKypTransverse

/-! A global lower bound and ratio exclusions from the lower off-diagonals.

In the positive chart put Y = -T, v = P/Z, y = Y/Z and d = 15 Z/(4 W²).
Write u for the lower top sum and l for the upper bottom sum. In the scalar
compatibility lemma, E = y² Z, L = l/(4ρ) and e,f are the lower off-diagonals
multiplied by y. Retaining both products aX and bY controls aY even when
the two rotations differ. Completing the resulting square in v recovers
the large-frequency quadratic with an error proportional to dE.

The existing cost certificate enters only to bound d. All further comparisons
are algebraic and allow vanishing diagonal pivots.
-/

namespace Mhd.RankOneKypOpening

open RankOneKypLowerCertificates ReducedPoint RankOneKypTailBounds RankOneKypSparseChart
open RankOneKypTransverse

noncomputable section

private theorem weight {v : ℝ} (hv' : v ≤ 1) :
    v * (1 - v) * (7 / 10 - 3 / 10 * v) ≤ 21 / 200 * (1 + v) := by
  rcases le_total v (1 / 2) with h | h
  · linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg v), sq_nonneg (v - 7 / 20)]
  · linarith only [h, mul_nonneg (sq_nonneg (v - 1 / 2))
      (show 0 ≤ 7 / 10 - 3 / 10 * v by linarith only [hv'])]

/-- Write c = aY and B = bY. If c > B, the difference of the two
off-diagonals controls this excess. The weights 1 and v then cancel it. -/
private theorem compatibility {v c B A E z d u l L e f : ℝ}
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hc : 0 < c) (hcz : 6 / 5 * c ≤ z)
    (hE : 0 ≤ E) (hEc : E ≤ 12 / 5 * B) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hl : 0 ≤ l) (hL : 0 ≤ L)
    (hB : z ≤ 2 * B + L)
    (hAB : d * z * (1 - v ^ 2) - u - l ≤ 8 * (B - A))
    (he : e = 2 * B - 2 * c * v - (2 - d) * E)
    (hf : c * f = 2 * c * (c - B * v) - 2 * A * E + d * v * E * c) :
    z * (1 - v) ≤ (2 - 179 / 200 * d) * E + max e f + 3 / 10 * (u + l) + L := by
  have h₁ := mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hv')
  have h₂ := mul_nonneg hL hv
  have hdE := mul_nonneg hd hE
  rcases le_total c B with h | h
  · linarith only [h₁, h₂, he, le_max_left e f, hdE, hu, hl,
      mul_le_mul_of_nonneg_right h hv]
  have hv₂ : 0 ≤ 1 - v ^ 2 := by
    linarith only [mul_self_le_mul_self hv hv']
  have hcf : 2 * (c - B) * (1 + v) ≤
      f - e + d * E * (1 - v) * (7 / 10 - 3 / 10 * v) + 3 / 5 * (u + l) := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [hf, congrArg (fun w => c * w) he, mul_le_mul_of_nonneg_right hAB hE,
      mul_le_mul_of_nonneg_right hcz (mul_nonneg hdE hv₂),
      mul_le_mul_of_nonneg_right (show E ≤ 12 / 5 * c by linarith only [hEc, h])
        (add_nonneg hu hl), mul_le_mul_of_nonneg_right h hE]
  apply le_of_mul_le_mul_left _ (show 0 < 1 + v by positivity)
  linarith only [mul_le_mul_of_nonneg_left hcf hv,
    mul_le_mul_of_nonneg_left (weight hv') hdE, le_max_left e f,
    mul_le_mul_of_nonneg_left (le_max_right e f) hv,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + v by positivity),
    mul_nonneg (show 0 ≤ 1 + v by positivity) h₂,
    congrArg (fun w => (1 + v) * w) he,
    mul_nonneg (add_nonneg hu hl) (sub_nonneg.mpr hv')]

private theorem budget {r z d y v J u l e : ℝ}
    (hr : 1 ≤ r) (hd : 0 < d) (hd' : d ≤ 4 / 5)
    (hdy : d * y ^ 2 ≤ 1 / 2)
    (hu : 0 ≤ u) (hl : 0 ≤ l)
    (hl' : l = 14 / 5 - 4 * r * z - 2 * d * y ^ 2 * z)
    (hJ : J * d = 150 * r * (7 / 5 * u + l + d * z * (7 / 5 * (1 + v ^ 2) + 2 * y ^ 2)))
    (hcompat : z * (1 - v) ≤
      (2 - 179 / 200 * d) * (y ^ 2 * z) + e + 3 / 10 * (u + l) + l / (4 * r))
    (he : d * e ≤ 57 / 50 * u + 25 / 114 * (d * y) ^ 2 * (l + 2 * z * (r - 1))) :
    933 / 4 + 210 * r * z * (v - 5 / 14) ^ 2 ≤
      J + 150 * (311 / 280 - 179 / 200 * r + 25 / 57 * r * (r - 1)) * d * y ^ 2 * z := by
  have hr₀ : 0 < r := by linarith only [hr]
  have hu' : 0 ≤ 13 / 50 - 3 / 10 * d := by linarith only [hd']
  have hl₀ : 0 ≤ r * (1 - 3 / 10 * d - 25 / 114 * (d * y) ^ 2) - 451 / 560 * d := by
    have hm : 1 / 2 ≤ 1 - 3 / 10 * d - 25 / 114 * (d * y) ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_left hdy hd.le, hd']
    linarith only [mul_le_mul_of_nonneg_left hdy hd.le, hd',
      mul_le_mul_of_nonneg_right hr (show 0 ≤ 1 - 3 / 10 * d - 25 / 114 * (d * y) ^ 2 by
        linarith only [hm])]
  have hL : r * (l / (4 * r)) = l / 4 := by field_simp
  apply le_of_mul_le_mul_right _ hd
  linarith only [hJ, mul_le_mul_of_nonneg_left hcompat (mul_nonneg hr₀.le hd.le),
    mul_le_mul_of_nonneg_left he hr₀.le, congrArg (fun w => d * w) hL,
    congrArg (fun w => d * w) hl', mul_nonneg (mul_nonneg hr₀.le hu') hu,
    mul_nonneg hl₀ hl]

variable {p : ReducedPoint}

/-- A tangent to the top-diagonal quadratic bounds the physical bottom
penalty without solving a quadratic or deciding which root to take. -/
private theorem tangent (h : OuterFeasible p) (hc : p.cost ≤ 231)
    {s : ℝ} (hs : s ≤ 7 / 10)
    (ht : 0 ≤ 77 * (p.ρ / 2 - s) + 50 * (7 / 5 - p.ρ) * s ^ 2) :
    s ≤ p.ρ * Z p := by
  have hδ := sub_nonneg.mpr h.rho_lt.le
  have hr := h.rho_pos
  have he : 77 * (p.ρ * Z p - p.ρ / 2) ≥
      50 * (7 / 5 - p.ρ) * (p.ρ * Z p) ^ 2 := by
    have htop := mul_le_mul_of_nonneg_left h.top_diagonal_sum hr.le
    have hcost := mul_le_mul_of_nonneg_right hc (mul_nonneg hr.le (sq_nonneg p.z))
    dsimp [cost, Z] at htop hcost ⊢
    linarith only [htop, hcost, mul_nonneg hr.le (sq_nonneg p.w)]
  have hpos : 0 < 77 - 100 * (7 / 5 - p.ρ) * s := by
    linarith only [h.rho_one_le, mul_le_mul_of_nonneg_left hs hδ]
  apply le_of_mul_le_mul_left _ hpos
  linarith only [he, ht, mul_nonneg hδ (sq_nonneg (p.ρ * Z p - s))]

private theorem bottom (h : OuterFeasible p) (hc : p.cost ≤ 231)
    {s : ℝ} (hs : s ≤ 7 / 10)
    (ht : 0 ≤ 77 * (p.ρ / 2 - s) + 50 * (7 / 5 - p.ρ) * s ^ 2) :
    15 / 4 * p.y ^ 2 ≤ 7 / 5 - 2 * s := by
  linarith only [h.bottom_diagonal_sum, tangent h hc hs ht]

private theorem products (h : OuterFeasible p) (hc : p.cost ≤ 231) :
    (-p.y / p.z) ^ 2 * Z p ≤ 12 / 5 * β p := by
  have hz := tangent h hc (s := 59 / 100) (by norm_num) (by linarith only [h.rho_one_le])
  have hb : 6 / 25 ≤ p.ρ * β p := by
    have h₃ := h.diag_rho.2.2.1
    dsimp [β, p3, Z] at h₃ hz ⊢
    linarith only [h₃, hz, sq_nonneg p.y]
  have ht : p.ρ * T p ^ 2 ≤ 11 / 50 := by
    linarith only [h.cost_lower, hc, hz, sq_nonneg (p.ρ * Z p - 59 / 100),
      sq_nonneg (p.ρ * P p)]
  have hs : (-p.y / p.z) ^ 2 * Z p * Z p = T p ^ 2 := by
    dsimp [Z, T]
    field_simp [h.z_pos.ne']
  apply le_of_mul_le_mul_right _ (show 0 < Z p from mul_pos h.W_pos h.z_pos)
  apply le_of_mul_le_mul_left _ h.rho_pos
  linarith only [congrArg (fun w => p.ρ * w) hs, ht,
    mul_le_mul hb h.Z_lower (by norm_num) (by linarith only [hb])]

/-- The lower PSD tests spend only the lower top budget and a controlled
part of the upper bottom budget. The opening enters through the difference
of the two bottom diagonals at the two endpoints. -/
private theorem test (h : OuterFeasible p) (d y : ℝ) :
    d * max (y * p.p14 1) (y * p.p23 1) ≤ 57 / 50 * (p.p1 1 + p.p2 1) +
      25 / 114 * (d * y) ^ 2 * (p.p3 p.ρ + p.p4 p.ρ + 2 * Z p * (p.ρ - 1)) := by
  have h₁ : Endpoint p 1 := ⟨h.diag_one, h.det14_one, h.det23_one⟩
  have h₃ : p.p3 1 ≤ p.p3 p.ρ + p.p4 p.ρ + 2 * Z p * (p.ρ - 1) := by
    apply le_of_mul_le_mul_left _ h.rho_pos
    have hl := mul_le_mul_of_nonneg_right h.rho_one_le
      (add_nonneg h.diag_rho.2.2.1 h.diag_rho.2.2.2)
    have h₄ := h.diag_rho.2.2.2
    dsimp [p3, p4, Z] at hl h₄ ⊢
    linarith only [hl, h₄]
  have h₄ : p.p4 1 ≤ p.p3 p.ρ + p.p4 p.ρ + 2 * Z p * (p.ρ - 1) := by
    apply le_of_mul_le_mul_left _ h.rho_pos
    have hl := mul_le_mul_of_nonneg_right h.rho_one_le
      (add_nonneg h.diag_rho.2.2.1 h.diag_rho.2.2.2)
    have h₃ := h.diag_rho.2.2.1
    dsimp [p3, p4, Z] at hl h₃ ⊢
    linarith only [hl, h₃]
  rcases le_total (y * p.p14 1) (y * p.p23 1) with ht | ht
  · rw [max_eq_right ht]
    linarith only [h₁.form23 (57 / 25) (-(d * y)), h.diag_one.1,
      mul_le_mul_of_nonneg_right h₃ (sq_nonneg (d * y))]
  rw [max_eq_left ht]
  linarith only [h₁.form14 (57 / 25) (-(d * y)), h.diag_one.2.1,
    mul_le_mul_of_nonneg_right h₄ (sq_nonneg (d * y))]

/-- The cost of the limiting parabola with an explicit finite-opening error.
The error is proportional to the physical bottom penalty, with no square root. -/
theorem opening_envelope (h : OuterFeasible p) (ha : 0 < p.A) (hb : 0 < p.B)
    (hc : p.cost ≤ 231) :
    933 / 4 + 210 * p.ρ * Z p * (P p / Z p - 5 / 14) ^ 2 ≤
      p.cost + 150 * (311 / 280 - 179 / 200 * p.ρ + 25 / 57 * p.ρ * (p.ρ - 1)) *
        (15 / 4 * p.y ^ 2) := by
  let d := 15 / 4 * p.z / p.W
  let y := -p.y / p.z
  let v := P p / Z p
  let u := p.p1 1 + p.p2 1
  let l := p.p3 p.ρ + p.p4 p.ρ
  let c := a p * (-T p)
  have hz := h.z_pos
  have hw := h.W_pos
  have hZ : 0 < Z p := mul_pos hw hz
  have hd : 0 < d := by dsimp [d]; positivity
  have hv : 0 ≤ v := (ratio_pos h ha hb (by linarith only [hc])).le
  have hv' : v ≤ 1 := by
    apply (div_le_iff₀ hZ).mpr
    have ht := cost_directional_bound p h.rho_one_le h.diag_one h.diag_rho
    have hs : p.w ^ 2 ≤ p.z ^ 2 := by
      linarith only [ht, mul_le_mul_of_nonneg_right hc (sq_nonneg p.z), sq_nonneg p.z]
    have hh : p.w ≤ p.z := by
      simpa only [abs_of_pos hz] using (le_abs_self p.w).trans (sq_le_sq.mp hs)
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left hh hw.le
  have hu : 0 ≤ u := add_nonneg h.diag_one.1 h.diag_one.2.1
  have hl : 0 ≤ l := add_nonneg h.diag_rho.2.2.1 h.diag_rho.2.2.2
  have hw₂ : d * Z p * v ^ 2 = 15 / 4 * p.w ^ 2 := by
    dsimp [d, Z, v, P]
    field_simp
  have hy₂ : d * y ^ 2 * Z p = 15 / 4 * p.y ^ 2 := by
    dsimp [d, Z, y]
    field_simp
  have hu' : u = 4 * Z p - 2 - d * Z p * (1 + v ^ 2) := by
    rw [mul_add, hw₂]
    dsimp [u, p1, p2, Z, d]
    field_simp
    ring
  have hl' : l = 14 / 5 - 4 * p.ρ * Z p - 2 * d * y ^ 2 * Z p := by
    dsimp [l, p3, p4, Z] at hy₂ ⊢
    linarith only [hy₂]
  have hd' : d ≤ 4 / 5 := by
    have hJ : p.cost * d = 600 * (p.ρ * Z p) * (7 / 5 - p.ρ) := by
      dsimp [cost, d, Z]
      field_simp
      ring
    linarith only [hJ, mul_le_mul_of_nonneg_right
      (RankOneKypGlobal.cost_gt_220_of_outer h).le hd.le, h.rho_one_le,
      mul_le_mul_of_nonneg_right h.Z_upper_scaled (sub_nonneg.mpr h.rho_lt.le)]
  have hdy : d * y ^ 2 ≤ 1 / 2 := by
    apply le_of_mul_le_mul_right _ hZ
    linarith only [hy₂, h.Z_lower,
      bottom h hc (s := 59 / 100) (by norm_num) (by linarith only [h.rho_one_le])]
  have hc₀ : 0 < c := mul_pos (h.a_pos ha)
    (neg_pos.mpr (mul_neg_of_pos_of_neg hw (h.y_neg hb)))
  have hcz : 6 / 5 * c ≤ Z p := by
    have hrot : c < 5 / 12 := rotation_product_lt h ha hb hc
    linarith only [hrot, h.Z_lower]
  have hB : Z p ≤ 2 * β p + l / (4 * p.ρ) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (mul_pos (by norm_num) h.rho_pos)]
    have h₃ := h.diag_rho.2.2.1
    dsimp [Z, β, l, p3, p4] at h₃ ⊢
    linarith only [h₃]
  have hAB : d * Z p * (1 - v ^ 2) - u - l ≤ 8 * (β p - α p) := by
    have hB' : Z p ≤ 2 * β p + l / 4 := by
      linarith only [hB, div_le_div_of_nonneg_left hl (show (0 : ℝ) < 4 by norm_num)
        (show 4 ≤ 4 * p.ρ by linarith only [h.rho_one_le])]
    have hA : 4 * α p ≤ u + 1 + d * Z p * v ^ 2 := by
      rw [hw₂]
      have hh := h.diag_one.1
      dsimp [α, u, p2]
      linarith only [hh]
    linarith only [hB', hA, hu']
  have he : y * p.p14 1 = 2 * β p - 2 * c * v - (2 - d) * (y ^ 2 * Z p) := by
    dsimp [p14, β, c, v, d, y, a, Z, T, P]
    field_simp
    ring
  have hf : c * (y * p.p23 1) =
      2 * c * (c - β p * v) - 2 * α p * (y ^ 2 * Z p) + d * v * (y ^ 2 * Z p) * c := by
    dsimp [p23, α, β, c, v, d, y, a, Z, T, P]
    field_simp
    ring
  have hcompat := compatibility hv hv' hc₀ hcz (mul_nonneg (sq_nonneg y) hZ.le)
    (products h hc) hd.le hu hl (div_nonneg hl (mul_nonneg (by norm_num) h.rho_pos.le))
    hB hAB he hf
  have hJ : p.cost * d = 150 * p.ρ *
      (7 / 5 * u + l + d * Z p * (7 / 5 * (1 + v ^ 2) + 2 * y ^ 2)) := by
    rw [hu', hl']
    dsimp [cost, d, Z, v, y, P]
    field_simp
    ring
  have hh := budget h.rho_one_le hd hd' hdy hu hl hl' hJ hcompat (test h d y)
  rw [← hy₂]
  linarith only [hh]

private theorem lower (h : OuterFeasible p)
    (hc : p.cost ≤ 231) {s k : ℝ} (hk : 0 ≤ k)
    (hbot : 15 / 4 * p.y ^ 2 ≤ 7 / 5 - 2 * s)
    (hcoef : 311 / 280 - 179 / 200 * p.ρ + 25 / 57 * p.ρ * (p.ρ - 1) ≤ k) :
    933 / 4 - 150 * k * (7 / 5 - 2 * s) ≤ p.cost := by
  have hen := opening_envelope h.fold_feasible h.fold_A_pos h.fold_B_pos hc
  have hy : (signFold p).y ^ 2 = p.y ^ 2 := by
    change ((if p.B < 0 then (-1 : ℝ) else 1) * p.y) ^ 2 = _
    split <;> norm_num
  have hZ : 0 < Z (signFold p) := mul_pos h.W_pos h.z_pos
  have hsq := mul_nonneg (mul_nonneg h.rho_pos.le hZ.le)
    (sq_nonneg (P (signFold p) / Z (signFold p) - 5 / 14))
  rw [hy, signFold_cost, signFold_rho] at hen
  linarith only [hen, hsq, mul_le_mul hcoef hbot (by positivity) hk]

/-- The transverse displacement also costs top-diagonal slack. A tangent
at 59/100 retains a quadratic correction uniformly in the opening. -/
theorem transverse_tangent (h : OuterFeasible p) (hc : p.cost ≤ 231) :
    59 / 100 + 13 / 100 * (P p / Z p) ^ 2 ≤ p.ρ * Z p := by
  let v := P p / Z p
  have hr := h.rho_pos
  have hδ := sub_nonneg.mpr h.rho_lt.le
  have hz := tangent h hc (s := 59 / 100) (by norm_num) (by linarith only [h.rho_one_le])
  have hv : v ^ 2 ≤ 3 / 5 := by
    have hzz := h.z_pos
    have hw := h.W_pos
    have he : v ^ 2 * p.z ^ 2 = p.w ^ 2 := by
      dsimp [v, P, Z]
      field_simp
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hzz)
    linarith only [he, cost_directional_bound p h.rho_one_le h.diag_one h.diag_rho,
      mul_le_mul_of_nonneg_right hc (sq_nonneg p.z), sq_nonneg p.z]
  have he : 77 * (p.ρ * Z p - p.ρ / 2) ≥
      50 * (7 / 5 - p.ρ) * ((p.ρ * Z p) ^ 2 + (p.ρ * P p) ^ 2) := by
    have htop := mul_le_mul_of_nonneg_left h.top_diagonal_sum hr.le
    have hcost := mul_le_mul_of_nonneg_right hc
      (mul_nonneg hr.le (add_nonneg (sq_nonneg p.z) (sq_nonneg p.w)))
    dsimp [cost, Z, P] at htop hcost ⊢
    linarith only [htop, hcost]
  have hp : (59 / 100) ^ 2 * v ^ 2 ≤ (p.ρ * P p) ^ 2 := by
    have hZ : 0 < Z p := mul_pos h.W_pos h.z_pos
    have hh : (p.ρ * Z p) ^ 2 * v ^ 2 = (p.ρ * P p) ^ 2 := by
      dsimp [v]
      field_simp
    rw [← hh]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hz]) (sq_nonneg _)
  have hpos : 0 < 77 - 59 * (7 / 5 - p.ρ) := by linarith only [h.rho_one_le]
  change 59 / 100 + 13 / 100 * v ^ 2 ≤ _
  apply le_of_mul_le_mul_left _ hpos
  linarith only [he, mul_le_mul_of_nonneg_left hp hδ,
    mul_nonneg hδ (sq_nonneg (p.ρ * Z p - 59 / 100)),
    mul_nonneg (sub_nonneg.mpr h.rho_one_le) (sub_nonneg.mpr hv), h.rho_one_le, sq_nonneg v]

/-- Eliminating the bottom penalty gives a quadratic in the signed ratio alone. -/
theorem transverse_quadratic (h : OuterFeasible p) (ha : 0 < p.A) (hb : 0 < p.B)
    (hc : p.cost ≤ 231) :
    113061 / 500 + 1239 / 10 * (P p / Z p - 5 / 14) ^ 2 +
      1053 / 125 * (P p / Z p) ^ 2 ≤ p.cost := by
  have hcoef : 311 / 280 - 179 / 200 * p.ρ + 25 / 57 * p.ρ * (p.ρ - 1) ≤ 27 / 125 := by
    linarith only [h.rho_one_le,
      mul_nonneg (sub_nonneg.mpr h.rho_one_le) (sub_nonneg.mpr h.rho_lt.le)]
  have ht := transverse_tangent h hc
  have hz : 59 / 100 ≤ p.ρ * Z p := by linarith only [ht, sq_nonneg (P p / Z p)]
  linarith only [opening_envelope h ha hb hc, ht, h.bottom_diagonal_sum,
    mul_le_mul_of_nonneg_right hcoef (sq_nonneg p.y),
    mul_le_mul_of_nonneg_right hz (sq_nonneg (P p / Z p - 5 / 14))]

/-- Both endpoints of this transverse interval already exceed the benchmark cost. -/
theorem ratio_bounds_of_cost_le_229_3 (h : OuterFeasible p) (ha : 0 < p.A) (hb : 0 < p.B)
    (hc : p.cost ≤ 2293 / 10) :
    1 / 5 < P p / Z p ∧ P p / Z p < 7 / 15 := by
  have hq := transverse_quadratic h ha hb (by linarith only [hc])
  constructor
  · linarith only [hq, hc, sq_nonneg (P p / Z p - 1 / 5)]
  · linarith only [hq, hc, sq_nonneg (P p / Z p - 7 / 15)]

private theorem cost_gt_227_folded (h : OuterFeasible p) (ha : 0 < p.A) (hb : 0 < p.B) :
    227 < p.cost := by
  by_contra! hc
  have hq := transverse_quadratic h ha hb (by linarith only [hc])
  linarith only [hq, hc, sq_nonneg (P p / Z p - 1 / 3), sq_nonneg (P p / Z p - 67 / 200)]

/-- Bootstrapping the certified lower bound 220 gives a strict improvement
on the entire chart. No further finite cover is used. -/
theorem cost_gt_227_of_outer (h : OuterFeasible p) : 227 < p.cost :=
  cost_gt_227_folded (p := signFold p) h.fold_feasible h.fold_A_pos h.fold_B_pos

/-- The two rotations need no sign restrictions in the exclusion.
This applies to every point below the benchmark cost, including equality. -/
theorem rho_lt_of_cost_le_229_3 (h : OuterFeasible p) (hc : p.cost ≤ 2293 / 10) :
    p.ρ < 11 / 10 := by
  by_contra! hr
  have hc' : p.cost ≤ 231 := by linarith only [hc]
  have hbot := bottom h hc' (s := 5 / 8) (by norm_num) (by linarith only [hr])
  have hh := lower h hc' (k := 7 / 40) (by norm_num) hbot (by
    linarith only [hr, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h.rho_lt.le)])
  linarith only [hh, hc]

theorem rho_lt_of_cost_le_231 (h : OuterFeasible p) (hc : p.cost ≤ 231) :
    p.ρ < 59 / 50 := by
  by_contra! hr
  have hbot := bottom h hc (s := 13 / 20) (by norm_num) (by linarith only [hr])
  have hh := lower h hc (k := 37 / 250) (by norm_num) hbot (by
    linarith only [hr, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h.rho_lt.le)])
  linarith only [hh, hc]

theorem frequency_lt_of_cost_le_231 (h : OuterFeasible p) (hc : p.cost ≤ 231) :
    p.W < 12 / 5 := by
  have hr := rho_lt_of_cost_le_231 h hc
  have hk : 41 ≤ 32 * p.ρ * (7 - 5 * p.ρ) := by
    linarith only [hr, mul_nonneg (sub_nonneg.mpr h.rho_one_le) (sub_nonneg.mpr hr.le)]
  dsimp [cost] at hc
  linarith only [hc, mul_le_mul_of_nonneg_right hk (sq_nonneg p.W), sq_nonneg (p.W - 12 / 5)]

open RankOneKypRecoveryArcs RankOneKypOuterProjection RankOneKypTraceGap

variable {U : Matrix (Fin 4) (Fin 4) ℝ} {a b W ρ t m : ℝ}

theorem cost_gt_227_of_terminal (h : TerminalFeasible U a b W ρ) :
    227 < 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  cost_gt_227_of_outer (outer_of_terminal h)

theorem cost_gt_227_of_strict (h : RankOneKypWitness.StrictFeasible U a b W ρ t m) :
    227 < 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  cost_gt_227_of_outer (outer_of_strict h)

open RankOneKypRecoveryBounds in
/-- The global improvement for arbitrary symmetric storage and both PSD endpoints. -/
theorem cost_gt_227_of_pencils (hU : U.IsSymm) (hW : 0 < W) (hl : 1 ≤ ρ)
    (ht : 1 < t) (hu : t ≤ 4 / 3)
    (h₁ : (pencil U a b W t).PosSemidef) (hρ : (pencil U a b (ρ * W) t).PosSemidef) :
    227 < 32 * W ^ 2 * ρ * (7 - 5 * ρ) := by
  have hr : ρ < 7 / 5 := by
    have hc := cost_gt_147_of_pencils hU ht hu hl h₁ hρ
    by_contra! h
    have hpos : 0 < ρ := by linarith only [hl]
    linarith only [hc, mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 32 * W ^ 2 * ρ by positivity) (show 7 - 5 * ρ ≤ 0 by linarith only [h])]
  obtain ⟨d, f, g⟩ := projected_blocks (ρ := ρ) (r := 1) hU hW
    (by simpa using pencil_terminal_of_posSemidef ht hu h₁)
  obtain ⟨d', f', g'⟩ := projected_blocks (ρ := ρ) hU hW
    (pencil_terminal_of_posSemidef ht hu hρ)
  exact cost_gt_227_of_terminal (terminal_of_endpoints (p := ofStorage U a b W ρ)
    hW hl hr ⟨d, f, g⟩ ⟨d', f', g'⟩)

end

end Mhd.RankOneKypOpening
