import Mhd.Frontiers.RankOneKypTraceGap

/-! Strict normalized feasibility and exact positive definiteness criteria. -/

namespace Mhd.RankOneKypWitness

open Matrix RankOneKypTraceGap

abbrev Mat4 (R : Type*) := Matrix (Fin 4) (Fin 4) R

/-- A diagonal safety shift of four times the largest entry error preserves strict positive
definiteness when transferring a symmetric four-dimensional approximation to its target. -/
theorem posDef_of_entry_error {A B : Mat4 ℝ} {ε : ℝ} (hB : B.IsSymm)
    (hA : (A - (4 * ε) • 1).PosDef) (herr : ∀ i j, |A i j - B i j| ≤ ε) :
    B.PosDef := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (herr 0 0)
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hB)
  intro x hx
  simp only [star_trivial]
  have hterm (i j : Fin 4) :
      (A i j - B i j) * (x i * x j) ≤ ε * ((x i) ^ 2 + (x j) ^ 2) / 2 := by
    have hprod : |x i * x j| ≤ ((x i) ^ 2 + (x j) ^ 2) / 2 := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · nlinarith only [sq_nonneg (x i + x j)]
      · nlinarith only [sq_nonneg (x i - x j)]
    calc
      _ ≤ |A i j - B i j| * |x i * x j| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ ε * |x i * x j| := mul_le_mul_of_nonneg_right (herr i j) (abs_nonneg _)
      _ ≤ _ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hprod hε
  have hbound : dotProduct x ((A - B).mulVec x) ≤ (4 * ε) * dotProduct x x := by
    calc
      dotProduct x ((A - B).mulVec x) =
          ∑ i, ∑ j, (A i j - B i j) * (x i * x j) := by
        simp only [dotProduct, mulVec, sub_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ i, ∑ j, ε * ((x i) ^ 2 + (x j) ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = _ := by
        simp only [dotProduct, Fin.sum_univ_four]
        ring
  have hpositive := hA.dotProduct_mulVec_pos hx
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul] at hpositive hbound
  linarith only [hpositive, hbound]

/-- The determinant of a two-by-two matrix given in row order. -/
def minor2 {R : Type*} [Ring R] (a b c d : R) : R :=
  a * d - b * c

def leadingMinor2 {R : Type*} [Ring R] (M : Mat4 R) : R :=
  minor2 (M 0 0) (M 0 1) (M 0 1) (M 1 1)

def leadingMinor3 {R : Type*} [Ring R] (M : Mat4 R) : R :=
  M 0 0 * minor2 (M 1 1) (M 1 2) (M 1 2) (M 2 2) -
  M 0 1 * minor2 (M 0 1) (M 1 2) (M 0 2) (M 2 2) +
  M 0 2 * minor2 (M 0 1) (M 1 1) (M 0 2) (M 1 2)

/-- The determinant of a symmetric four-by-four matrix, expanded along its first two rows
using its upper triangle. -/
def leadingMinor4 {R : Type*} [Ring R] (M : Mat4 R) : R :=
  leadingMinor2 M * minor2 (M 2 2) (M 2 3) (M 2 3) (M 3 3) -
  minor2 (M 0 0) (M 0 2) (M 0 1) (M 1 2) * minor2 (M 1 2) (M 2 3) (M 1 3) (M 3 3) +
  minor2 (M 0 0) (M 0 3) (M 0 1) (M 1 3) * minor2 (M 1 2) (M 2 2) (M 1 3) (M 2 3) +
  minor2 (M 0 1) (M 0 2) (M 1 1) (M 1 2) * minor2 (M 0 2) (M 2 3) (M 0 3) (M 3 3) -
  minor2 (M 0 1) (M 0 3) (M 1 1) (M 1 3) * minor2 (M 0 2) (M 2 2) (M 0 3) (M 2 3) +
  minor2 (M 0 2) (M 0 3) (M 1 2) (M 1 3) * minor2 (M 0 2) (M 1 2) (M 0 3) (M 1 3)

theorem leadingMinor4_eq_det {R : Type*} [CommRing R] {M : Mat4 R} (hM : M.IsSymm) :
    leadingMinor4 M = M.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, leadingMinor4, leadingMinor2, minor2,
    hM.apply 0 1, hM.apply 0 2, hM.apply 0 3, hM.apply 1 2, hM.apply 1 3, hM.apply 2 3]
  ring

/-- Sylvester's criterion for the exact four leading minors computed by the witness checker. -/
theorem posDef_of_positive_minors {M : Mat4 ℝ} (hM : M.IsSymm)
    (h1 : 0 < M 0 0) (h2 : 0 < leadingMinor2 M) (h3 : 0 < leadingMinor3 M)
    (h4 : 0 < leadingMinor4 M) : M.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hM)
  intro x hx
  simp only [star_trivial]
  let d1 := M 0 0
  let d2 := leadingMinor2 M
  let d3 := leadingMinor3 M
  let d4 := leadingMinor4 M
  let s0 := d1 * x 0 + M 0 1 * x 1 + M 0 2 * x 2 + M 0 3 * x 3
  let s1 := d2 * x 1 + minor2 (M 0 0) (M 0 1) (M 0 2) (M 1 2) * x 2 +
    minor2 (M 0 0) (M 0 1) (M 0 3) (M 1 3) * x 3
  let s2 := d3 * x 2 +
    (M 0 0 * minor2 (M 1 1) (M 1 2) (M 1 3) (M 2 3) -
      M 0 1 * minor2 (M 0 1) (M 1 2) (M 0 3) (M 2 3) +
      M 0 2 * minor2 (M 0 1) (M 1 1) (M 0 3) (M 1 3)) * x 3
  have hd1 : 0 < d1 := h1
  have hd2 : 0 < d2 := h2
  have hd3 : 0 < d3 := h3
  have hd4 : 0 < d4 := h4
  have hdecomp : dotProduct x (M.mulVec x) =
      s0 ^ 2 / d1 + s1 ^ 2 / (d1 * d2) + s2 ^ 2 / (d2 * d3) + d4 / d3 * x 3 ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_four, hM.apply 0 1, hM.apply 0 2,
      hM.apply 0 3, hM.apply 1 2, hM.apply 1 3, hM.apply 2 3]
    field_simp [hd1.ne', hd2.ne', hd3.ne']
    dsimp only [d1, d2, d3, d4, s0, s1, s2, leadingMinor2, leadingMinor3, leadingMinor4, minor2]
    ring
  have hnonzero : s0 ≠ 0 ∨ s1 ≠ 0 ∨ s2 ≠ 0 ∨ x 3 ≠ 0 := by
    by_contra! h
    obtain ⟨h0, h1, h2, h3⟩ := h
    have hx2 : x 2 = 0 := (mul_eq_zero.mp (by
      simpa only [s2, h3, mul_zero, add_zero] using h2)).resolve_left hd3.ne'
    have hx1 : x 1 = 0 := (mul_eq_zero.mp (by
      simpa only [s1, h3, hx2, mul_zero, add_zero] using h1)).resolve_left hd2.ne'
    have hx0 : x 0 = 0 := (mul_eq_zero.mp (by
      simpa only [s0, h3, hx2, hx1, mul_zero, add_zero] using h0)).resolve_left hd1.ne'
    apply hx
    funext i
    fin_cases i <;> assumption
  rw [hdecomp]
  have hnn0 : 0 ≤ s0 ^ 2 / d1 := by positivity
  have hnn1 : 0 ≤ s1 ^ 2 / (d1 * d2) := by positivity
  have hnn2 : 0 ≤ s2 ^ 2 / (d2 * d3) := by positivity
  have hnn3 : 0 ≤ d4 / d3 * x 3 ^ 2 := by positivity
  rcases hnonzero with hn | hn | hn | hn
  · linarith only [div_pos (sq_pos_of_ne_zero hn) hd1, hnn1, hnn2, hnn3]
  · linarith only [div_pos (sq_pos_of_ne_zero hn) (mul_pos hd1 hd2), hnn0, hnn2, hnn3]
  · linarith only [div_pos (sq_pos_of_ne_zero hn) (mul_pos hd2 hd3), hnn0, hnn1, hnn3]
  · linarith only [mul_pos (div_pos hd4 hd3) (sq_pos_of_ne_zero hn), hnn0, hnn1, hnn2]

/-- Strict normalized feasibility with a positive margin on both endpoint pencils. -/
structure StrictFeasible (U : Mat4 ℝ) (a b W ρ t margin : ℝ) : Prop where
  symmetric : U.IsSymm
  t_lower : 1 < t
  t_upper : t < 4 / 3
  w_pos : 0 < W
  rho_lower : 1 < ρ
  rho_upper : ρ < 7 / 5
  margin_pos : 0 < margin
  storage_lower : (U - (1 / 2 : ℝ) • 1).PosDef
  storage_upper : ((2 : ℝ) • 1 - U).PosDef
  pencil_w : (pencil U a b W t - margin • 1).PosDef
  pencil_v : (pencil U a b (W * ρ) t - margin • 1).PosDef

theorem StrictFeasible.w_lt_v {U : Mat4 ℝ} {a b W ρ t margin : ℝ}
    (h : StrictFeasible U a b W ρ t margin) : W < W * ρ := by
  simpa only [mul_one] using mul_lt_mul_of_pos_left h.rho_lower h.w_pos

private theorem posDef_of_posDef_sub_margin {A : Mat4 ℝ} {margin : ℝ} (hm : 0 ≤ margin)
    (hA : (A - margin • 1).PosDef) : A.PosDef := by
  have hm' : (margin • (1 : Mat4 ℝ)).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (isSymm_one.smul _))
    intro x
    simp only [star_trivial]
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hm (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
  simpa using hA.add_posSemidef hm'

theorem StrictFeasible.pencil_w_posSemidef {U : Mat4 ℝ} {a b W ρ t margin : ℝ}
    (h : StrictFeasible U a b W ρ t margin) : (pencil U a b W t).PosSemidef :=
  (posDef_of_posDef_sub_margin h.margin_pos.le h.pencil_w).posSemidef

theorem StrictFeasible.pencil_v_posSemidef {U : Mat4 ℝ} {a b W ρ t margin : ℝ}
    (h : StrictFeasible U a b W ρ t margin) : (pencil U a b (W * ρ) t).PosSemidef :=
  (posDef_of_posDef_sub_margin h.margin_pos.le h.pencil_v).posSemidef

end Mhd.RankOneKypWitness
