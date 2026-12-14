import Mhd.Frontiers.RankOneKypFeasibility

/-! Exact rational entries of the normalized endpoint pencils and storage slacks. -/

namespace Mhd.RankOneKypWitness

open Matrix RankOneKypTraceGap

/-- The numerator of the normalized skew matrix, with a shared denominator `E`. -/
def skewNumerator {R : Type*} [Ring R] (a b E : R) : Mat4 R :=
  !![0, a, -E, 0; -a, 0, 0, 0; E, 0, 0, b; 0, 0, -b, 0]

/-- An entry of `A P A`, where `P` projects onto the two indicated coordinates. -/
def projectedProduct {R : Type*} [Ring R] (A : Mat4 R) (k l i j : Fin 4) : R :=
  A i k * A k j + A i l * A l j

/-- The constant diagonal in the normalized pencil. -/
def baseEntry {R : Type*} [Field R] (i j : Fin 4) : R :=
  if i = j then (if i.val < 2 then -1 else 7 / 5) else 0

/-- The six rational summands rounded independently by the endpoint checker. The matrix
numerators `U` and `skewNumerator a b E` have shared denominators `D` and `E`.
The endpoint frequency and the pencil parameter are `ωn / ωd` and `T / H`. -/
def pencilEntryTerms {R : Type*} [Field R] (U : Mat4 R)
    (D E a b ωn ωd T H margin : R) (i j : Fin 4) : Fin 6 → R :=
  let S := skewNumerator a b E
  let C := U * S - S * U
  let Q := (5 : R) • U - (6 * D) • 1
  let B := (2 * D) • 1 - (3 : R) • U
  let Δ := 4 * H - 3 * T
  ![baseEntry i j,
    -margin * (1 : Mat4 R) i j,
    2 * ωn * C i j / (ωd * D * E),
    -(3 * projectedProduct Q 2 3 i j) / (20 * D ^ 2),
    -(Δ * projectedProduct U 0 1 i j) / (3 * T * D ^ 2),
    -(Δ * projectedProduct B 2 3 i j) / (12 * (T - H) * D ^ 2)]

/-- An exact entry of the endpoint pencil with its declared margin subtracted. -/
def pencilEntry {R : Type*} [Field R] (U : Mat4 R)
    (D E a b ωn ωd T H margin : R) (i j : Fin 4) : R :=
  ∑ k, pencilEntryTerms U D E a b ωn ωd T H margin i j k

/-- An exact entry of the lower storage slack. -/
def storageLowerEntry {R : Type*} [Field R] (U : Mat4 R) (D : R) (i j : Fin 4) : R :=
  (2 * U i j - D * (1 : Mat4 R) i j) / (2 * D)

/-- An exact entry of the upper storage slack. -/
def storageUpperEntry {R : Type*} [Field R] (U : Mat4 R) (D : R) (i j : Fin 4) : R :=
  (2 * D * (1 : Mat4 R) i j - U i j) / D

theorem storageLowerEntry_eq (U : Mat4 ℝ) {D : ℝ} (hD : D ≠ 0) (i j : Fin 4) :
    storageLowerEntry U D i j = (D⁻¹ • U - (1 / 2 : ℝ) • 1) i j := by
  simp only [storageLowerEntry, sub_apply, smul_apply, smul_eq_mul]
  field_simp

theorem storageUpperEntry_eq (U : Mat4 ℝ) {D : ℝ} (hD : D ≠ 0) (i j : Fin 4) :
    storageUpperEntry U D i j = ((2 : ℝ) • 1 - D⁻¹ • U) i j := by
  simp only [storageUpperEntry, sub_apply, smul_apply, smul_eq_mul]
  field_simp

private theorem skewNumerator_eq (a b : ℝ) {E : ℝ} (hE : E ≠ 0) :
    skewNumerator a b E = E • skew (a / E) (b / E) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [skewNumerator, skew, cons_val_two, cons_val_three, smul_eq_mul] <;>
    field_simp

private theorem skew_transpose (a b : ℝ) : (skew a b)ᵀ = -skew a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [skew, cons_val_two, cons_val_three]

private theorem projectedProduct_smul {R : Type*} [CommRing R] (r : R) (A : Mat4 R)
    (k l i j : Fin 4) : projectedProduct (r • A) k l i j = r ^ 2 * projectedProduct A k l i j := by
  simp only [projectedProduct, smul_apply, smul_eq_mul]
  ring

private theorem projectedProduct_swap (A : Mat4 ℝ) (hA : A.IsSymm) (k l i j : Fin 4) :
    projectedProduct A k l j i = projectedProduct A k l i j := by
  simp only [projectedProduct]
  rw [hA.apply k j, hA.apply i k, hA.apply l j, hA.apply i l]
  ring

private theorem gram_top_apply {A : Mat4 ℝ} (hA : A.IsSymm) (i j : Fin 4) :
    (A * diagonal (![1, 1, 0, 0] : Fin 4 → ℝ) * Aᵀ) i j = projectedProduct A 0 1 i j := by
  rw [mul_apply]
  norm_num [mul_diagonal, Fin.sum_univ_four, cons_val_two, cons_val_three,
    projectedProduct, hA.apply 0 j, hA.apply 1 j]

private theorem gram_bottom_apply {A : Mat4 ℝ} (hA : A.IsSymm) (i j : Fin 4) :
    (A * diagonal (![0, 0, 1, 1] : Fin 4 → ℝ) * Aᵀ) i j = projectedProduct A 2 3 i j := by
  rw [mul_apply]
  norm_num [mul_diagonal, Fin.sum_univ_four, cons_val_two, cons_val_three,
    projectedProduct, hA.apply 2 j, hA.apply 3 j]

private theorem baseEntry_eq (i j : Fin 4) :
    (diagonal ![-1, -1, 7 / 5, 7 / 5] : Mat4 ℝ) i j = baseEntry i j := by
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [baseEntry, cons_val_two, cons_val_three]
  · simp [baseEntry, h]

private theorem pencil_apply {U : Mat4 ℝ} (hU : U.IsSymm) (a b ω t : ℝ) (i j : Fin 4) :
    pencil U a b ω t i j =
      (2 * ω) * (U * skew a b - skew a b * U) i j + baseEntry i j -
        ((15 / 4) * projectedProduct (U - (6 / 5 : ℝ) • 1) 2 3 i j +
          ((4 / 3 - t) / t) * projectedProduct U 0 1 i j +
          ((4 / 3 - t) / (t - 1)) * projectedProduct (1 - (3 / 2 : ℝ) • U) 2 3 i j) := by
  let Q := U - (6 / 5 : ℝ) • 1
  let B := 1 - (3 / 2 : ℝ) • U
  change (2 * ω) * (U * skew a b - skew a b * U) i j +
    (diagonal ![-1, -1, 7 / 5, 7 / 5] : Mat4 ℝ) i j -
    ((15 / 4 : ℝ) * (Q * diagonal (![0, 0, 1, 1] : Fin 4 → ℝ) * Qᵀ) i j +
      ((4 / 3 - t) / t) * (U * diagonal (![1, 1, 0, 0] : Fin 4 → ℝ) * Uᵀ) i j +
      ((4 / 3 - t) / (t - 1)) * (B * diagonal (![0, 0, 1, 1] : Fin 4 → ℝ) * Bᵀ) i j) = _
  rw [baseEntry_eq, gram_bottom_apply (hU.sub (isSymm_one.smul _)),
    gram_top_apply hU, gram_bottom_apply (isSymm_one.sub (hU.smul _))]

theorem pencil_isSymm {U : Mat4 ℝ} (hU : U.IsSymm) (a b ω t : ℝ) :
    (pencil U a b ω t).IsSymm := by
  have hC : (U * skew a b - skew a b * U).IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, transpose_mul, transpose_mul, skew_transpose, hU.eq,
      neg_mul, mul_neg, neg_sub_neg]
  apply IsSymm.ext
  intro i j
  rw [pencil_apply hU, pencil_apply hU, hC.apply i j, ← baseEntry_eq j i, ← baseEntry_eq i j,
    (isSymm_diagonal _).apply i j,
    projectedProduct_swap _ (hU.sub (isSymm_one.smul _)),
    projectedProduct_swap _ hU,
    projectedProduct_swap _ (isSymm_one.sub (hU.smul _))]

/-- The factored rational formula is the original endpoint pencil with its margin subtracted. -/
theorem pencilEntry_eq {U : Mat4 ℝ} {D E a b ωn ωd T H margin : ℝ}
    (hU : U.IsSymm) (hD : D ≠ 0) (hE : E ≠ 0) (hωd : ωd ≠ 0)
    (hT : T ≠ 0) (hH : H ≠ 0) (hTH : T - H ≠ 0) (i j : Fin 4) :
    pencilEntry U D E a b ωn ωd T H margin i j =
      (pencil (D⁻¹ • U) (a / E) (b / E) (ωn / ωd) (T / H) - margin • 1) i j := by
  let U' := D⁻¹ • U
  let S := skew (a / E) (b / E)
  let Q := U' - (6 / 5 : ℝ) • 1
  let B := 1 - (3 / 2 : ℝ) • U'
  have hU' : U = D • U' := by
    simp [U', smul_smul, hD]
  have hC : U * skewNumerator a b E - skewNumerator a b E * U =
      (D * E) • (U' * S - S * U') := by
    calc
      _ = (D • U') * (E • S) - (E • S) * (D • U') := by
        rw [← hU', skewNumerator_eq a b hE]
      _ = _ := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm E D, smul_sub]
  have hQ : (5 : ℝ) • U - (6 * D) • 1 = (5 * D) • Q := by
    ext k l
    simp only [Q, U', sub_apply, smul_apply, smul_eq_mul]
    field_simp
  have hB : (2 * D) • 1 - (3 : ℝ) • U = (2 * D) • B := by
    ext k l
    simp only [B, U', sub_apply, smul_apply, smul_eq_mul]
    field_simp
  have hcomm :
      2 * ωn * (U * skewNumerator a b E - skewNumerator a b E * U) i j /
        (ωd * D * E) = (2 * (ωn / ωd)) * (U' * S - S * U') i j := by
    rw [hC, smul_apply, smul_eq_mul]
    field_simp
  have hbottom :
      -(3 * projectedProduct ((5 : ℝ) • U - (6 * D) • 1) 2 3 i j) / (20 * D ^ 2) =
        -(15 / 4) * projectedProduct Q 2 3 i j := by
    rw [hQ, projectedProduct_smul]
    field_simp
    ring
  have hparam : (T / H - 1) * H = T - H := by
    field_simp
  have hparam' : T / H - 1 ≠ 0 := by
    intro h
    exact hTH (by simpa [h] using hparam.symm)
  have htop :
      -((4 * H - 3 * T) * projectedProduct U 0 1 i j) / (3 * T * D ^ 2) =
        -((4 / 3 - T / H) / (T / H)) * projectedProduct U' 0 1 i j := by
    calc
      _ = -((4 * H - 3 * T) * projectedProduct (D • U') 0 1 i j) / (3 * T * D ^ 2) := by
        rw [← hU']
      _ = _ := by
        rw [projectedProduct_smul]
        field_simp
  have hlast :
      -((4 * H - 3 * T) * projectedProduct ((2 * D) • 1 - (3 : ℝ) • U) 2 3 i j) /
        (12 * (T - H) * D ^ 2) =
        -((4 / 3 - T / H) / (T / H - 1)) * projectedProduct B 2 3 i j := by
    rw [hB, projectedProduct_smul]
    field_simp [hparam', hTH, hH, hD]
    ring
  rw [sub_apply, smul_apply, smul_eq_mul, pencil_apply (hU.smul _)]
  rw [pencilEntry, Fin.sum_univ_six]
  change baseEntry i j + (-margin * (1 : Mat4 ℝ) i j) +
    2 * ωn * (U * skewNumerator a b E - skewNumerator a b E * U) i j / (ωd * D * E) +
    -(3 * projectedProduct ((5 : ℝ) • U - (6 * D) • 1) 2 3 i j) / (20 * D ^ 2) +
    -((4 * H - 3 * T) * projectedProduct U 0 1 i j) / (3 * T * D ^ 2) +
    -((4 * H - 3 * T) * projectedProduct ((2 * D) • 1 - (3 : ℝ) • U) 2 3 i j) /
      (12 * (T - H) * D ^ 2) =
    (2 * (ωn / ωd)) * (U' * S - S * U') i j + baseEntry i j -
      ((15 / 4) * projectedProduct Q 2 3 i j +
        ((4 / 3 - T / H) / (T / H)) * projectedProduct U' 0 1 i j +
        ((4 / 3 - T / H) / (T / H - 1)) * projectedProduct B 2 3 i j) -
      margin * (1 : Mat4 ℝ) i j
  rw [hcomm, hbottom, htop, hlast]
  ring

end Mhd.RankOneKypWitness
