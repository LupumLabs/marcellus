import Mhd.Frontiers.RankOneKypPencilEntries

/-! Exact common denominators for the two storage slacks and the endpoint pencil. -/

namespace Mhd.RankOneKypWideWitness

open Matrix RankOneKypWitness RankOneKypTraceGap

/-- Positive common factor for the six terms of an endpoint pencil. -/
noncomputable def pencilScale (D E ωd T H h : ℝ) : ℝ :=
  60 * ωd * E * D ^ 2 * T * (T - H) * h

theorem pencilScale_pos {D E ωd T H h : ℝ}
    (hD : 0 < D) (hE : 0 < E) (hωd : 0 < ωd) (hH : 0 < H) (hTH : H < T) (hh : 0 < h) :
    0 < pencilScale D E ωd T H h := by
  have hT := hH.trans hTH
  have hgap := sub_pos.mpr hTH
  unfold pencilScale
  positivity

/-- Entry numerator over the same positive denominator at every matrix coordinate. -/
noncomputable def clearedEntry (U : Mat4 ℝ) (D E a b ωn ωd T H g h : ℝ) (i j : Fin 4) : ℝ :=
  let S := skewNumerator a b E
  let Q := (5 : ℝ) • U - (6 * D) • 1
  let B := (2 * D) • 1 - (3 : ℝ) • U
  let gap := T - H
  let K := 4 * H - 3 * T
  let C := pencilScale D E ωd T H h
  C * baseEntry i j - (60 * ωd * E * D ^ 2 * T * gap * g) * (1 : Mat4 ℝ) i j +
    (120 * ωn * D * T * gap * h) * (U * S - S * U) i j -
    (9 * ωd * E * T * gap * h) * projectedProduct Q 2 3 i j -
    (20 * ωd * E * gap * h * K) * projectedProduct U 0 1 i j -
    (5 * ωd * E * T * h * K) * projectedProduct B 2 3 i j

theorem clearedEntry_eq (U : Mat4 ℝ) {D E a b ωn ωd T H g h : ℝ}
    (hU : U.IsSymm) (hD : D ≠ 0) (hE : E ≠ 0) (hωd : ωd ≠ 0)
    (hT : T ≠ 0) (hH : H ≠ 0) (hTH : T - H ≠ 0) (hh : h ≠ 0) (i j : Fin 4) :
    clearedEntry U D E a b ωn ωd T H g h i j =
      pencilScale D E ωd T H h *
        (pencil (D⁻¹ • U) (a / E) (b / E) (ωn / ωd) (T / H) - (g / h) • 1) i j := by
  rw [← pencilEntry_eq hU hD hE hωd hT hH hTH]
  rw [pencilEntry, Fin.sum_univ_six]
  change _ = _ * (baseEntry i j + (-(g / h) * (1 : Mat4 ℝ) i j) +
    2 * ωn * (U * skewNumerator a b E - skewNumerator a b E * U) i j / (ωd * D * E) +
    -(3 * projectedProduct ((5 : ℝ) • U - (6 * D) • 1) 2 3 i j) / (20 * D ^ 2) +
    -((4 * H - 3 * T) * projectedProduct U 0 1 i j) / (3 * T * D ^ 2) +
    -((4 * H - 3 * T) * projectedProduct ((2 * D) • 1 - (3 : ℝ) • U) 2 3 i j) /
      (12 * (T - H) * D ^ 2))
  unfold clearedEntry pencilScale
  field_simp [hD, hE, hωd, hT, hTH, hh]
  ring

theorem lower_cleared (U : Mat4 ℝ) {D : ℝ} (hD : D ≠ 0) (i j : Fin 4) :
    2 * U i j - D * (1 : Mat4 ℝ) i j =
      (2 * D) * (D⁻¹ • U - (1 / 2 : ℝ) • 1) i j := by
  rw [← storageLowerEntry_eq U hD]
  unfold storageLowerEntry
  field_simp

theorem upper_cleared (U : Mat4 ℝ) {D : ℝ} (hD : D ≠ 0) (i j : Fin 4) :
    2 * D * (1 : Mat4 ℝ) i j - U i j = D * ((2 : ℝ) • 1 - D⁻¹ • U) i j := by
  rw [← storageUpperEntry_eq U hD]
  unfold storageUpperEntry
  field_simp

theorem posDef_of_cleared_upper {A B : Mat4 ℝ} {scale : ℝ}
    (hA : A.PosDef) (hB : B.IsSymm) (hs : 0 < scale)
    (he : ∀ i j : Fin 4, i ≤ j → A i j = scale * B i j) : B.PosDef := by
  have hAs := isHermitian_iff_isSymm.mp hA.isHermitian
  have hab : A = scale • B := by
    ext i j
    change A i j = scale * B i j
    obtain hij | hji := le_total i j
    · exact he i j hij
    · rw [hAs.apply j i, hB.apply j i]
      exact he j i hji
  rw [hab] at hA
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hB)
  intro x hx
  have h := hA.dotProduct_mulVec_pos hx
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  exact (mul_pos_iff_of_pos_left hs).mp h

end Mhd.RankOneKypWideWitness
