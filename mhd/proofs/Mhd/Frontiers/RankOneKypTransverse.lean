import Mhd.Frontiers.RankOneKypSparseLift

/-! A sharp signed transverse bound from one off-diagonal and the opposite endpoint. -/

namespace Mhd.RankOneKypTransverse

open RankOneKypLowerCertificates ReducedPoint RankOneKypTailBounds RankOneKypSparseChart

noncomputable section

/-- The chord joining the two limiting diagonal roots at cost 245. -/
private theorem chord {r J z d u : ℝ} (hr : 1 ≤ r) (hr' : r < 7 / 5)
    (hd : 0 < d) (hd' : d ≤ 8 / 7) (hu : u = 4 * z - 2 - d * z) (hu' : 0 ≤ u)
    (hp : J * d = 600 * r * (7 / 5 - r) * z) (hc : J ≤ 245) :
    5 / 7 * (r - 1) * (7 / 5 - r) ≤ d - (2 - 10 * r / 7) := by
  let c := 2 - 10 * r / 7
  have hgap : 0 ≤ (r - 1) * (7 / 5 - r) :=
    mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr'.le)
  have hδ : 0 ≤ 600 * r * (7 / 5 - r) :=
    mul_nonneg (by linarith only [hr]) (sub_nonneg.mpr hr'.le)
  have hm : 0 ≤ 245 * d - 600 * r * (7 / 5 - r) * z := by
    linarith only [hp, mul_le_mul_of_nonneg_right hc hd.le]
  have he : 20 / 7 * (r - 1) * (7 / 5 - r) ≤ (d - c) * (4 - d - c) := by
    dsimp [c]
    rw [hu] at hu'
    linarith only [mul_nonneg hm (show 0 ≤ 4 - d by linarith only [hd']),
      mul_nonneg hδ hu']
  have hdc : 0 ≤ d - c := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < 4 - d - c by dsimp [c]; linarith only [hd', hr])
    linarith only [he, hgap]
  change _ ≤ d - c
  linarith only [he, mul_nonneg hdc (show 0 ≤ d + c by dsimp [c]; linarith only [hd, hr'])]

/-- Spend the upper bottom slack and the lower top slack in a single price identity. -/
private theorem price {r J z d y u l v : ℝ} (hr : 1 ≤ r) (hr' : r < 7 / 5)
    (hz : 0 < z) (hd : 0 < d) (hu : u = 4 * z - 2 - d * z) (hv : d * z * v ^ 2 ≤ u)
    (hl : l = 14 / 5 - 4 * r * z - 2 * d * y ^ 2 * z) (hl' : 0 ≤ l)
    (hp : J * d = 600 * r * (7 / 5 - r) * z) (hc : J ≤ 245) :
    (245 - J) / 210 + 5 / 12 * (r - 1) * (7 / 5 - r) * z +
        7 / 30 * (u - d * z * v ^ 2) + 7 / 24 * l + 7 / 10 * v ^ 2 ≤
      z - (2 - d) * y ^ 2 * z - (r - 1) * z / 6 - 3 * y ^ 2 * (u - d * z * v ^ 2) - l / 3 := by
  have hu' : 0 ≤ u := (show 0 ≤ d * z * v ^ 2 by positivity).trans hv
  have hr₀ : 0 < r := by linarith only [hr]
  have hdy : 2 * d * y ^ 2 + 7 / 5 * d ≤ 8 / 5 := by
    apply le_of_mul_le_mul_right _ hz
    linarith only [hl, hl', hu, hu', mul_le_mul_of_nonneg_right hr hz.le]
  have hd' : d ≤ 8 / 7 := by linarith only [hdy, mul_nonneg hd.le (sq_nonneg y)]
  have hch := chord hr hr' hd hd' hu hu' hp hc
  have hgap := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr'.le)
  have hcz : 0 ≤ (d - (2 - 10 * r / 7)) * z :=
    mul_nonneg (by linarith only [hch, hgap]) hz.le
  have hrz : 7 / 12 ≤ r * z := by
    linarith only [hcz, hu, hu', mul_le_mul_of_nonneg_right hr hz.le]
  have hweight : 7 / 10 ≤ (r + 7 / 12 * d) * z := by
    linarith only [hcz, hu, hu', mul_le_mul_of_nonneg_right hr'.le hz.le]
  have he : J * d = 150 * r * (7 / 5 * u + l + d * z * (7 / 5 + 2 * y ^ 2)) := by
    rw [hu, hl]
    linarith only [hp]
  have hs : 150 * (r * z) * (7 / 5 + 2 * y ^ 2) ≤ 245 := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [he, mul_le_mul_of_nonneg_right hc hd.le,
      mul_nonneg hr₀.le hu', mul_nonneg hr₀.le hl']
  have hy : y ^ 2 ≤ 7 / 10 := by
    linarith only [hs, mul_le_mul_of_nonneg_right hrz
      (show 0 ≤ 7 / 5 + 2 * y ^ 2 by positivity)]
  have ha : 0 ≤ r + 7 / 20 * d - 3 * d * y ^ 2 := by
    linarith only [hdy, hr, mul_le_mul_of_nonneg_left hy hd.le]
  have hb : 0 ≤ 5 / 7 * r - 5 / 8 * d := by linarith only [hr, hd']
  apply le_of_mul_le_mul_left _ hd
  linarith only [he, congrArg (fun v => d * v) hu, mul_nonneg ha (sub_nonneg.mpr hv),
    mul_le_mul_of_nonneg_right hweight (mul_nonneg hd.le (sq_nonneg v)), mul_nonneg hb hl',
    mul_nonneg (mul_nonneg hd.le hcz) (sq_nonneg y),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hch hz.le) hd.le]

variable {p : ReducedPoint}

/-- Test the lower 14 block at (-6y/z,-1). The upper 23 bottom entry controls
the allocation of the lower 14 bottom entry. Neither test divides by a pivot. -/
theorem transverse_slack (h : OuterFeasible p) (hc : p.cost ≤ 245) :
    245 - p.cost + 175 / 2 * (p.ρ - 1) * (7 / 5 - p.ρ) * Z p +
      49 * (p.p1 1 + p.p2 1) +
      245 / 4 * (p.p3 p.ρ + p.p4 p.ρ) +
      630 * (-p.y / p.z) ^ 2 * p.p2 1 + 147 * (P p / Z p) ^ 2 ≤
        420 * (a p * (-T p)) * (P p / Z p) := by
  let d := 15 / 4 * p.z / p.W
  let y := -p.y / p.z
  let u := p.p1 1 + p.p2 1 + 15 / 4 * p.w ^ 2
  let l := p.p3 p.ρ + p.p4 p.ρ
  have hz := h.z_pos
  have hw := h.W_pos
  have hZ : 0 < Z p := mul_pos hw hz
  have hd : 0 < d := by dsimp [d]; positivity
  have hu : u = 4 * Z p - 2 - d * Z p := by
    dsimp [u, d, Z, p1, p2]
    field_simp
    ring
  have hv : d * Z p * (P p / Z p) ^ 2 = 15 / 4 * p.w ^ 2 := by
    dsimp [d, Z, P]
    field_simp
  have hu' : d * Z p * (P p / Z p) ^ 2 ≤ u := by
    rw [hv]
    dsimp [u]
    linarith only [h.diag_one.1, h.diag_one.2.1]
  have hl : l = 14 / 5 - 4 * p.ρ * Z p - 2 * d * y ^ 2 * Z p := by
    dsimp [l, d, y, Z, p3, p4]
    field_simp
    ring
  have hl' : 0 ≤ l := add_nonneg h.diag_rho.2.2.1 h.diag_rho.2.2.2
  have hp : p.cost * d = 600 * p.ρ * (7 / 5 - p.ρ) * Z p := by
    dsimp [cost, d, Z]
    field_simp
    ring
  have hprice := price h.rho_one_le h.rho_lt hZ hd hu hu' hl hl' hp hc
  rw [hv] at hprice
  have hb : 2 * Z p - l / 2 ≤ 4 * β p := by
    apply le_of_mul_le_mul_left _ h.rho_pos
    have hrl := mul_le_mul_of_nonneg_right h.rho_one_le hl'
    have h₃ := h.diag_rho.2.2.1
    dsimp [l, p3, p4, β, Z] at hrl h₃ ⊢
    linarith only [hrl, h₃]
  have h₄ : p.p4 1 = l / 2 + 2 * p.ρ * Z p - 4 * β p := by
    dsimp [l, p3, p4, β, Z]
    ring
  have he : y * p.p14 1 = 2 * β p - 2 * (a p * (-T p)) * (P p / Z p) -
      (2 - d) * y ^ 2 * Z p := by
    dsimp [y, d, a, T, Z, P, β, p14]
    field_simp
    ring
  have h₁ : Endpoint p 1 := ⟨h.diag_one, h.det14_one, h.det23_one⟩
  have htest := h₁.form14 (6 * y) (-1)
  dsimp [u, l] at hprice
  change 245 - p.cost + _ + _ + _ + 630 * y ^ 2 * p.p2 1 + _ ≤ _
  linarith only [hprice, hb, h₄, he, htest]

theorem transverse_price (h : OuterFeasible p) (hc : p.cost ≤ 245) :
    245 - p.cost + 147 * (P p / Z p) ^ 2 ≤ 420 * (a p * (-T p)) * (P p / Z p) := by
  have hZ : 0 < Z p := mul_pos h.W_pos h.z_pos
  have hg := mul_nonneg (mul_nonneg (sub_nonneg.mpr h.rho_one_le)
    (sub_nonneg.mpr h.rho_lt.le)) hZ.le
  have h₂ := h.diag_one.2.1
  have h₁₄ := mul_nonneg (sq_nonneg (-p.y / p.z)) h₂
  linarith only [transverse_slack h hc, hg, h₁₄, h.diag_one.1, h₂,
    h.diag_rho.2.2.1, h.diag_rho.2.2.2]

/-- In the positive chart, a cheaper point has strictly positive signed ratio. -/
theorem ratio_pos (h : OuterFeasible p) (ha : 0 < p.A) (hb : 0 < p.B)
    (hc : p.cost < 245) : 0 < P p / Z p := by
  have ht : 0 < -T p := neg_pos.mpr (mul_neg_of_pos_of_neg h.W_pos (h.y_neg hb))
  have hp := add_pos_of_pos_of_nonneg (sub_pos.mpr hc)
    (show 0 ≤ 147 * (P p / Z p) ^ 2 by positivity)
  exact pos_of_mul_pos_right (hp.trans_le (transverse_price h hc.le))
    (mul_nonneg (by norm_num) (mul_pos (h.a_pos ha) ht).le)

theorem cost_of_nonpos (h : OuterFeasible p) (ha : 0 < p.A) (hb : 0 < p.B)
    (hv : P p ≤ 0) : 245 ≤ p.cost := by
  by_contra! hc
  exact (ratio_pos h ha hb hc).not_ge (div_nonpos_of_nonpos_of_nonneg hv
    (mul_pos h.W_pos h.z_pos).le)

/-- Complete the square in the upper 14 bottom penalty before bounding a-b. -/
theorem rotation_product_lt (h : OuterFeasible p) (ha : 0 < p.A) (hb : 0 < p.B)
    (hc : p.cost ≤ 231) : a p * (-T p) < 5 / 12 := by
  have ht := neg_pos.mpr (mul_neg_of_pos_of_neg h.W_pos (h.y_neg hb))
  change 0 < -T p at ht
  have ht₂ : T p ^ 2 ≤ 13 / 50 := by
    linarith only [h.transverse_sq_bound hc, sq_nonneg (P p)]
  have ht' : -T p < 11 / 20 := by
    linarith only [ht₂, sq_nonneg (T p + 11 / 20)]
  rcases le_total (a p + b p) 1 with hs | hs
  · linarith only [h.β_lower, h.β_eq_neg_bT, ht', mul_le_mul_of_nonneg_right hs ht.le]
  have hg : 600 * p.ρ * (7 / 5 - p.ρ) * T p ^ 2 ≤ 231 * (15 / 4 * p.y ^ 2) := by
    have he := mul_le_mul_of_nonneg_right hc (sq_nonneg p.y)
    dsimp [cost, T] at he ⊢
    linarith only [he]
  have hδ : 2 / 5 - (p.ρ - 1) ≤ p.ρ * (7 / 5 - p.ρ) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h.rho_one_le) (sub_nonneg.mpr h.rho_lt.le)]
  have h₄ : 4 * p.ρ * β p ≤ 7 / 5 - 15 / 4 * p.y ^ 2 := by
    have hh := h.diag_rho.2.2.2
    dsimp [p4, β] at hh ⊢
    linarith only [hh]
  have he : 4 * p.ρ * β p + p.ρ * (-T p) ≤ 5 / 3 * p.ρ := by
    have hr := sub_nonneg.mpr h.rho_one_le
    linarith only [h₄, hg, h.rho_one_le, sq_nonneg (T p + 77 / 160),
      mul_le_mul_of_nonneg_right hδ (sq_nonneg (T p)),
      mul_le_mul_of_nonneg_left ht'.le hr, mul_le_mul_of_nonneg_left ht₂ hr]
  have hb' : 4 * β p + (-T p) ≤ 5 / 3 := by
    apply le_of_mul_le_mul_left _ h.rho_pos
    linarith only [he]
  have hd := (abs_lt.mp (h.rotation_diff_of_sum ha hb hs)).2
  linarith only [hb', h.β_eq_neg_bT, mul_lt_mul_of_pos_right hd ht]

/-- Uniform lower cutoff for the signed transverse ratio throughout the 231 sublevel. -/
theorem ratio_lower (h : OuterFeasible p) (ha : 0 < p.A) (hb : 0 < p.B)
    (hc : p.cost ≤ 231) : 1 / 12 < P p / Z p := by
  have hv := ratio_pos h ha hb (by linarith only [hc])
  have hm := mul_lt_mul_of_pos_right (rotation_product_lt h ha hb hc) hv
  have hp := transverse_price h (by linarith only [hc])
  linarith only [hm, hp, hc, sq_nonneg (P p / Z p - 1 / 12)]

/-- The signed boundary saturates all four diagonal tests. -/
private theorem boundary_entries (h : OuterFeasible p) (ha : 0 < p.A) (hb : 0 < p.B)
    (hc : p.cost ≤ 245) (hv : P p ≤ 0) :
    p.cost = 245 ∧ p.ρ = 1 ∧ p.w = 0 ∧ p.p1 1 = 0 ∧ p.p2 1 = 0 ∧
      p.p3 1 = 0 ∧ p.p4 1 = 0 ∧ p.p23 1 = 0 := by
  have hZ := mul_pos h.W_pos h.z_pos
  change 0 < Z p at hZ
  have ht : 0 < -T p := neg_pos.mpr (mul_neg_of_pos_of_neg h.W_pos (h.y_neg hb))
  have hm := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 420 * (a p * (-T p)) from mul_nonneg (by norm_num) (mul_pos (h.a_pos ha) ht).le)
    (div_nonpos_of_nonpos_of_nonneg hv hZ.le)
  have hv₀ : P p / Z p = 0 := by nlinarith only [transverse_price h hc, hc, hm]
  have hw : p.w = 0 :=
    (mul_eq_zero.mp ((div_eq_zero_iff.mp hv₀).resolve_right hZ.ne')).resolve_left h.W_pos.ne'
  have hs := transverse_slack h hc
  rw [hv₀] at hs
  have h₁ := h.diag_one.1
  have h₂ := h.diag_one.2.1
  have h₃ := h.diag_rho.2.2.1
  have h₄ := h.diag_rho.2.2.2
  have h₅ := mul_nonneg (sq_nonneg (-p.y / p.z)) h₂
  have hr : p.ρ = 1 := by
    apply le_antisymm _ h.rho_one_le
    by_contra! hne
    have hg := mul_pos (mul_pos (sub_pos.mpr hne) (sub_pos.mpr h.rho_lt)) hZ
    linarith only [hs, hc, hg, h₁, h₂, h₃, h₄, h₅]
  rw [hr] at hs h₃ h₄
  have ht₀ : p.p2 1 = 0 := by linarith only [hs, hc, h₁, h₂, h₃, h₄, h₅]
  have hdet := h.det23_one
  rw [det23, ht₀] at hdet
  refine ⟨le_antisymm hc (cost_of_nonpos h ha hb hv), hr, hw, ?_, ht₀, ?_, ?_,
    by nlinarith only [hdet]⟩ <;>
    linarith only [hs, hc, h₁, h₂, h₃, h₄, h₅]

/-- The zero-pivot control on the face V = 0 in the positive chart. -/
def boundary : ReducedPoint :=
  let x := Real.sqrt (4 / 105)
  let z := Real.sqrt (4 / 45)
  let y := -Real.sqrt (14 / 225)
  ⟨x, z, 0, y, 105 / 16 * x, -75 / 16 * y, 105 / 16 * z, 1⟩

theorem boundary_attains :
    OuterFeasible boundary ∧ 0 < boundary.A ∧ 0 < boundary.B ∧
    P boundary = 0 ∧ boundary.cost = 245 := by
  let x := Real.sqrt (4 / 105)
  let z := Real.sqrt (4 / 45)
  let y := -Real.sqrt (14 / 225)
  let p : ReducedPoint := ⟨x, z, 0, y, 105 / 16 * x, -75 / 16 * y, 105 / 16 * z, 1⟩
  have hx : x ^ 2 = 4 / 105 := Real.sq_sqrt (by norm_num)
  have hz : z ^ 2 = 4 / 45 := Real.sq_sqrt (by norm_num)
  have hy : y ^ 2 = 14 / 225 := by dsimp [y]; rw [neg_sq, Real.sq_sqrt (by norm_num)]
  have hw : 0 < p.W := by dsimp [p, z]; positivity
  have h₁ : Endpoint p 1 := by
    have he : p.p1 1 = 0 ∧ p.p2 1 = 0 ∧ p.p3 1 = 0 ∧ p.p4 1 = 0 ∧
        p.p14 1 = 0 ∧ p.p23 1 = 0 := by
      dsimp [p, p1, p2, p3, p4, p14, p23]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hx, hz, hy]
    obtain ⟨e₁, e₂, e₃, e₄, e₁₄, e₂₃⟩ := he
    constructor <;> simp [DiagonalFeasible, det14, det23, e₁, e₂, e₃, e₄, e₁₄, e₂₃]
  have ho := RankOneKypOuterProjection.outer_of_terminal
    (terminal_of_endpoints hw le_rfl (by norm_num [p]) h₁ h₁)
  have he : ofStorage (storage p) (p.A / p.W) (p.B / p.W) p.W p.ρ = p := by
    have hA : p.W * (p.A / p.W) = p.A := by field_simp
    have hB : p.W * (p.B / p.W) = p.B := by field_simp
    simp [ofStorage, storage, hA, hB]
  rw [he] at ho
  refine ⟨ho, ?_, ?_, ?_, ?_⟩
  · dsimp [boundary]; positivity
  · dsimp [boundary]; ring_nf; positivity
  · simp [P, boundary]
  · change p.cost = 245
    norm_num [cost, p, mul_pow, hz]

/-- At or below 245 the entire nonpositive branch is a singleton. -/
theorem eq_boundary (h : OuterFeasible p) (ha : 0 < p.A) (hb : 0 < p.B)
    (hc : p.cost ≤ 245) (hv : P p ≤ 0) : p = boundary := by
  obtain ⟨hJ, hr, hw, h₁, h₂, h₃, h₄, h₂₃⟩ := boundary_entries h ha hb hc hv
  rw [cost, hr] at hJ
  have hW : p.W ^ 2 = 245 / 64 := by linarith only [hJ]
  have hsq : Z p ^ 2 = 245 / 64 * p.z ^ 2 := by rw [Z, mul_pow, hW]
  simp only [p1, p2, p3, p4, p23, hw] at h₁ h₂ h₃ h₄ h₂₃
  have ht : 4 * Z p = 2 + 15 / 4 * p.z ^ 2 := by
    dsimp [Z]
    linarith only [h₁, h₂]
  have hf : (Z p - 7 / 12) * (Z p - 7 / 2) = 0 := by linarith only [hsq, ht]
  have hZ : Z p = 7 / 12 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (by linarith only [h.Z_upper]))
  have hz : p.z ^ 2 = 4 / 45 := by linarith only [ht, hZ]
  dsimp [Z] at hZ
  have hy : p.y ^ 2 = 14 / 225 := by linarith only [h₃, h₄, hZ]
  have hB : p.B = -75 / 16 * p.y := by
    apply mul_right_cancel₀ (h.y_neg hb).ne
    linarith only [h₄, hy]
  have hW' : p.W = 105 / 16 * p.z := by
    apply mul_right_cancel₀ h.z_pos.ne'
    linarith only [hZ, hz]
  have hA : p.A = 105 / 16 * p.x := by
    apply mul_right_cancel₀ h.z_pos.ne'
    rw [hW'] at h₂₃
    linarith only [h₂₃]
  rw [hA] at h₂
  have hx : p.x ^ 2 = 4 / 105 := by linarith only [h₂]
  have ex : p.x = Real.sqrt (4 / 105) := by rw [← hx, Real.sqrt_sq (h.x_pos ha).le]
  have ez : p.z = Real.sqrt (4 / 45) := by rw [← hz, Real.sqrt_sq h.z_pos.le]
  have ey : p.y = -Real.sqrt (14 / 225) := by
    rw [← hy, Real.sqrt_sq_eq_abs, abs_of_neg (h.y_neg hb), neg_neg]
  conv_lhs => change (⟨p.x, p.z, p.w, p.y, p.A, p.B, p.W, p.ρ⟩ : ReducedPoint)
  rw [hA, hB, hW', ex, ez, hw, ey, hr]
  rfl

open RankOneKypSparseLift

/-- The cutoff 1/12 fails at cost 243, strictly below the signed boundary. -/
theorem ratio_lower_fails_at_243 :
    let s : ScaledStorage := ⟨377 / 1000, 587 / 1000, 587 / 16000, -119 / 250⟩
    let a : ℝ := 333 / 500
    let b : ℝ := 617 / 1000
    let q : ℝ := 243 / 64
    Feasible s a b 1 q ∧ 0 < a ∧ 0 < b ∧ 64 * q = 243 ∧
      s.V / s.Z = 1 / 16 ∧ s.V / s.Z < 1 / 12 := by
  intro s a b q
  have h : s.lifted a b 1 q := by
    rw [ScaledStorage.lifted_iff_tests (by norm_num [q])]
    norm_num [ScaledStorage.tests, ScaledStorage.block14, ScaledStorage.block23,
      Block.passes, s, a, b, q]
  exact ⟨⟨le_rfl, by norm_num, h, h⟩, by norm_num [s, a, b, q]⟩

end

end Mhd.RankOneKypTransverse
