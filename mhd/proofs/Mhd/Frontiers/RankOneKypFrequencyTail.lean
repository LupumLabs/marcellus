import Mhd.Frontiers.RankOneKypTailBounds

/-! Effective exclusion of the large-frequency tail of the rank-one pencil. -/

namespace Mhd.RankOneKypFrequencyTail

open RankOneKypLowerCertificates RankOneKypTailBounds

noncomputable section

private theorem rotation_lower {a b Z P T X t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht₀ : 0 ≤ t) (ht : t ≤ 1 / 10) (hd : |a - b| < 1 / 2)
    (hZ : Z ≤ 7 / 10) (hP : |P| ≤ 3 / 4) (hT : |T| ≤ 3 / 4)
    (hα : 1 / 4 ≤ a * X) (hβ : |-(b * T) - 1 / 4| ≤ t ^ 2)
    (hR : |a * Z - b * P - X| ≤ t) : 1 / 4 < a ∧ 1 / 4 < b := by
  have ht₂ : t ^ 2 ≤ 1 / 100 := by nlinarith only [mul_self_le_mul_self ht₀ ht]
  have hb' : 1 / 4 < b := by
    linarith only [(abs_le.mp hβ).1, ht₂,
      mul_le_mul_of_nonneg_left (abs_le.mp hT).1 hb.le]
  refine ⟨?_, hb'⟩
  by_contra! ha'
  have hX : X ≤ 67 / 80 := by
    linarith only [(abs_le.mp hR).1, mul_le_mul_of_nonneg_left hZ ha.le,
      mul_le_mul_of_nonneg_left (abs_le.mp hP).1 hb.le, (abs_lt.mp hd).1, ha', ht]
  linarith only [mul_le_mul_of_nonneg_left hX ha.le, ha', hα]

private theorem rotation_upper {a b Z P T t ρ J : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht₀ : 0 ≤ t) (ht : t ≤ 1 / 10) (hd : |a - b| < 1 / 2) (hZ : 1 / 2 ≤ Z)
    (hβ : |-(b * T) - 1 / 4| ≤ t ^ 2) (hR : |b * Z - a * P + T| ≤ t)
    (hδ : 7 / 5 - ρ ≤ 231 / 160 * t ^ 2)
    (hcost : 300 * ρ * (ρ * (Z ^ 2 + P ^ 2) + 2 * T ^ 2) ≤ J) (hJ : J ≤ 231) :
    a < 10 ∧ b < 21 / 2 := by
  have ht₂ : t ^ 2 ≤ 1 / 100 := by nlinarith only [mul_self_le_mul_self ht₀ ht]
  have hρ : 27 / 20 ≤ ρ := by linarith only [hδ, ht₂]
  suffices ha' : a < 10 by exact ⟨ha', by linarith only [ha', (abs_lt.mp hd).1]⟩
  by_contra! ha₁₀
  have hb₉ : 9 ≤ b := by linarith only [ha₁₀, (abs_lt.mp hd).2]
  have hT : -(1 / 25 : ℝ) ≤ T := by
    by_contra! hbad
    linarith only [mul_lt_mul_of_pos_left hbad hb, hb₉, ht₂, (abs_le.mp hβ).2]
  have hP : 9 / 20 < P := by
    by_contra! hbad
    linarith only [(abs_le.mp hR).2, hT, ht, (abs_lt.mp hd).2, ha₁₀,
      mul_le_mul_of_nonneg_left hZ hb.le, mul_le_mul_of_nonneg_left hbad ha.le]
  have hρ₀ : 0 ≤ ρ := by linarith only [hρ]
  have hρ₂ := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 27 / 20) hρ₀).mpr hρ
  have hZ₂ := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by linarith only [hZ])).mpr hZ
  have hP₂ := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 9 / 20)
    (by linarith only [hP])).mpr hP.le
  have hprod := mul_le_mul hρ₂ (add_le_add hZ₂ hP₂) (by norm_num) (sq_nonneg _)
  linarith only [hprod, hcost, hJ, mul_nonneg hρ₀ (sq_nonneg T)]

private theorem abs_four (x y z w : ℝ) :
    |x + y - z - w| ≤ |x| + |y| + |z| + |w| := by
  linarith only [abs_sub (x + y - z) w, abs_sub (x + y) z, abs_add_le x y]

/-- The residual contribution has the common factor `a+b`. Dividing it out
before bounding the rotations keeps the error uniform in their size. -/
private theorem rotation_difference {a b Z P T X t : ℝ} (ha : 1 / 4 < a) (hb : 1 / 4 < b)
    (ht₀ : 0 ≤ t) (ht : t ≤ 1 / 10) (hZ : 1 / 2 ≤ Z)
    (hα : |a * X - 1 / 4| ≤ t ^ 2) (hβ : |-(b * T) - 1 / 4| ≤ t ^ 2)
    (hR₁ : |b * Z - a * P + T| ≤ t) (hR₂ : |a * Z - b * P - X| ≤ t) :
    |a - b| ≤ 3 * t := by
  let R := b * Z - a * P + T
  let S := a * Z - b * P - X
  have ha₀ : 0 ≤ a := by linarith only [ha]
  have hb₀ : 0 ≤ b := by linarith only [hb]
  have hs : 0 < a + b := by linarith only [ha, hb]
  have hZ₀ : 0 ≤ Z := by linarith only [hZ]
  have hid : (a - b) * (a + b) * Z = (a * X - 1 / 4) + a * S - (-(b * T) - 1 / 4) - b * R := by
    dsimp [R, S]
    ring
  have hcancel : |a - b| * (a + b) * Z ≤ 2 * t ^ 2 + (a + b) * t := by
    have h := abs_four (a * X - 1 / 4) (a * S) (-(b * T) - 1 / 4) (b * R)
    rw [← hid, abs_mul, abs_mul, abs_of_nonneg hZ₀, abs_of_nonneg hs.le] at h
    simp only [abs_mul, abs_of_nonneg ha₀, abs_of_nonneg hb₀] at h
    change |R| ≤ t at hR₁
    change |S| ≤ t at hR₂
    linarith only [h, hα, hβ, mul_le_mul_of_nonneg_left hR₁ hb₀,
      mul_le_mul_of_nonneg_left hR₂ ha₀]
  have ht₂ := mul_le_mul_of_nonneg_right ht ht₀
  have hst := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ a + b by linarith only [ha, hb]) ht₀
  apply le_of_mul_le_mul_right _ hs
  linarith only [hcancel, ht₂, hst, ht₀,
    mul_le_mul_of_nonneg_left hZ (mul_nonneg (abs_nonneg (a - b)) hs.le)]

/-- Using `4T²` as the parameter in the limiting quadratic avoids divisions
by either rotation and an independent approximation of `T`. -/
private theorem parabola_error {a b Z P T t : ℝ} (ha : 1 / 4 < a)
    (ht₀ : 0 ≤ t) (ht : t ≤ 1 / 10) (hZ₀ : 1 / 2 ≤ Z) (hZ₁ : Z ≤ 7 / 10)
    (hZ : |Z - 1 / 2| ≤ t ^ 2) (hT : |T| ≤ 3 / 4)
    (hβ : |-(b * T) - 1 / 4| ≤ t ^ 2) (hd : |a - b| ≤ 3 * t)
    (hR : |b * Z - a * P + T| ≤ t) : |P - (1 / 2 - 4 * T ^ 2)| ≤ 30 * t := by
  have ha₀ : 0 < a := by linarith only [ha]
  have hT₂ : T ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := sq_le_sq' (abs_le.mp hT).1 (abs_le.mp hT).2
  have hZT : |Z - 4 * T ^ 2| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [hZ₀, hZ₁, hT₂, sq_nonneg T]
  have h₁ := mul_le_mul_of_nonneg_left hZ ha₀.le
  have h₂ := mul_le_mul (show |b - a| ≤ 3 * t by rwa [abs_sub_comm]) hZT
    (abs_nonneg _) (by linarith only [ht₀])
  have h₃ := mul_le_mul hT hβ (abs_nonneg _) (by norm_num)
  let R := b * Z - a * P + T
  let e := -(b * T) - 1 / 4
  change |R| ≤ t at hR
  change |T| * |e| ≤ _ at h₃
  have hid : a * (P - (1 / 2 - 4 * T ^ 2)) =
      a * (Z - 1 / 2) + (b - a) * (Z - 4 * T ^ 2) - 4 * (T * e) - R := by
    dsimp [e, R]
    ring
  have htriangle := abs_four (a * (Z - 1 / 2)) ((b - a) * (Z - 4 * T ^ 2)) (4 * (T * e)) R
  rw [← hid] at htriangle
  simp only [abs_mul, abs_of_pos ha₀, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htriangle
  apply le_of_mul_le_mul_left _ ha₀
  have ht₂ := mul_le_mul_of_nonneg_right ht ht₀
  have hat := mul_le_mul_of_nonneg_right ha.le ht₀
  have hat₂ := mul_le_mul_of_nonneg_left ht₂ ha₀.le
  linarith only [htriangle, hR, h₁, h₂, h₃, ht₂, hat, hat₂, ht₀]

private theorem square_error {x y L U : ℝ} (hL : |x - y| ≤ L) (hU : |x + y| ≤ U) :
    y ^ 2 - L * U ≤ x ^ 2 := by
  have h := mul_le_mul hL hU (abs_nonneg _) ((abs_nonneg _).trans hL)
  rw [← abs_mul] at h
  linarith only [neg_abs_le ((x - y) * (x + y)), h]

private theorem cost_at_limiting_ratio {J ρ t E S : ℝ} (hr₀ : 0 ≤ ρ) (hr : ρ ≤ 7 / 5)
    (hδ : 7 / 5 - ρ ≤ 231 / 160 * t ^ 2) (hE : E ≤ 1) (hS : S ≤ 1)
    (hcost : 300 * ρ * (ρ * E + 2 * S) ≤ J) :
    588 * E + 840 * S - 2100 * t ^ 2 ≤ J := by
  have h₁ : (7 / 5 + ρ) * E ≤ 14 / 5 := by
    linarith only [mul_le_mul_of_nonneg_left hE (show 0 ≤ 7 / 5 + ρ by linarith only [hr₀]), hr]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr)
  have h₃ := mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr hr)
  linarith only [h₂, h₃, hδ, hcost, sq_nonneg t]

/-- Positive rotations cannot grow together when `W ≥ 10` on the low-cost sublevel. -/
theorem folded_rotation_bounds {p : ReducedPoint} (h : OuterFeasible p) (hJ : p.cost ≤ 231)
    (hA : 0 < p.A) (hB : 0 < p.B) (ht : t p ≤ 1 / 10) :
    1 / 4 < a p ∧ a p < 10 ∧ 1 / 4 < b p ∧ b p < 21 / 2 := by
  have hα := h.α_lower
  rw [h.α_eq_aX] at hα
  have hβ := h.β_error hJ
  rw [h.β_eq_neg_bT] at hβ
  have hd := h.rotation_diff hA hB
  obtain ⟨ha, hb⟩ := rotation_lower (h.a_pos hA) (h.b_pos hB) h.t_pos.le ht hd
    h.Z_upper (h.P_bound hJ) (h.T_bound hJ) hα hβ (h.R₂_bound hJ ht)
  obtain ⟨ha', hb'⟩ := rotation_upper (h.a_pos hA) (h.b_pos hB) h.t_pos.le ht hd
    h.Z_lower hβ (h.R₁_bound hJ ht) (h.δ_upper hJ) h.cost_lower hJ
  exact ⟨ha, ha', hb, hb'⟩

/-- The coercive limiting quadratic and a uniform finite-frequency error.
The parameter `4T²` is the squared scaled lower storage entry times four. -/
theorem folded_frequency_quadratic {p : ReducedPoint} (h : OuterFeasible p) (hJ : p.cost ≤ 231)
    (hA : 0 < p.A) (hB : 0 < p.B) (ht : t p ≤ 1 / 10) :
    933 / 4 + 588 * (4 * T p ^ 2 - 9 / 28) ^ 2 - 23814 * t p - 2100 * t p ^ 2 ≤ p.cost := by
  obtain ⟨ha, _, hb, _⟩ := folded_rotation_bounds h hJ hA hB ht
  have hα : |a p * X p - 1 / 4| ≤ t p ^ 2 := by
    rw [← h.α_eq_aX, abs_of_nonneg (sub_nonneg.mpr h.α_lower)]
    linarith only [h.α_error hJ]
  have hβ := h.β_error hJ
  rw [h.β_eq_neg_bT] at hβ
  have hd := rotation_difference ha hb h.t_pos.le ht h.Z_lower hα hβ
    (h.R₁_bound hJ ht) (h.R₂_bound hJ ht)
  have hZ : |Z p - 1 / 2| ≤ t p ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr h.Z_lower)]
    linarith only [h.Z_error hJ, sq_nonneg (t p)]
  have hP := parabola_error ha h.t_pos.le ht h.Z_lower h.Z_upper hZ (h.T_bound hJ)
    hβ hd (h.R₁_bound hJ ht)
  have hT₂ : T p ^ 2 ≤ 13 / 50 := by
    linarith only [h.transverse_sq_bound hJ, sq_nonneg (P p)]
  have hP₀ : |1 / 2 - 4 * T p ^ 2| ≤ 3 / 5 := by
    rw [abs_le]
    constructor <;> linarith only [hT₂, sq_nonneg (T p)]
  have hsum : |P p + (1 / 2 - 4 * T p ^ 2)| ≤ 27 / 20 := by
    linarith only [abs_add_le (P p) (1 / 2 - 4 * T p ^ 2), h.P_bound hJ, hP₀]
  have hZ₂ := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by linarith only [h.Z_lower])).mpr h.Z_lower
  have hcost := cost_at_limiting_ratio h.rho_pos.le h.rho_lt.le (h.δ_upper hJ)
    (show Z p ^ 2 + P p ^ 2 ≤ 1 by linarith only [h.scaled_sq_bound hJ, sq_nonneg (T p)])
    (show T p ^ 2 ≤ 1 by linarith only [hT₂]) h.cost_lower
  linarith only [hcost, hZ₂, square_error hP hsum]

/-- All signs of the rotations obey the same finite-frequency lower bound. -/
theorem frequency_cost_lower {p : ReducedPoint} (h : OuterFeasible p) (hJ : p.cost ≤ 231)
    (ht : t p ≤ 1 / 10) : 933 / 4 - 23814 * t p - 2100 * t p ^ 2 ≤ p.cost := by
  have hfold := folded_frequency_quadratic h.fold_feasible hJ h.fold_A_pos h.fold_B_pos ht
  change 933 / 4 + 588 * (4 * T (signFold p) ^ 2 - 9 / 28) ^ 2 -
    23814 * t p - 2100 * t p ^ 2 ≤ p.cost at hfold
  linarith only [hfold, sq_nonneg (4 * T (signFold p) ^ 2 - 9 / 28)]

/-- Uniform frequency cutoff, including the closed rotation-cut boundary. -/
theorem frequency_lt {p : ReducedPoint} (h : OuterFeasible p) (hJ : p.cost ≤ 231) :
    p.W < 1000000 := by
  by_contra! hW
  have ht : t p ≤ 1 / 1000000 := (div_le_iff₀ h.W_pos).mpr (by linarith only [hW])
  have hcost := frequency_cost_lower h hJ (by linarith only [ht])
  linarith only [hcost, hJ, ht, mul_self_le_mul_self h.t_pos.le ht]

end

end Mhd.RankOneKypFrequencyTail
