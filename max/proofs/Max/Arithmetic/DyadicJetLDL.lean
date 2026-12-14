import Max.Arithmetic.DyadicJetCornerValuationDefs

/-!. Leading and displaced minors determine a symmetric factorization.
Replacing the final row is a linear functional supported on the prefix.
Applying these functionals to every row gives the lower factor directly. -/

namespace Max.Arithmetic.DyadicJetLDL

open Matrix DyadicJetCornerValuation

set_option autoImplicit false

noncomputable section

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)

private def row (i : Fin n) : (Fin n → ℚ) →ₗ[ℚ] ℚ where
  toFun v := ((A.submatrix (Fin.castLE i.isLt) (Fin.castLE i.isLt)).updateRow (Fin.last i.val)
    (v ∘ Fin.castLE i.isLt)).det / leadingDet A i.isLt
  map_add' v w := by
    rw [show (v + w) ∘ Fin.castLE i.isLt = v ∘ Fin.castLE i.isLt + w ∘ Fin.castLE i.isLt
      from rfl, det_updateRow_add, add_div]
  map_smul' r v := by
    rw [show (r • v) ∘ Fin.castLE i.isLt = r • (v ∘ Fin.castLE i.isLt) from rfl,
      det_updateRow_smul, mul_div_assoc]
    rfl

private def transform : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => row A i (Pi.single j 1)

private theorem transform_apply (i j : Fin n) :
    (A * (transform A)ᵀ) j i = row A i (A j) := by
  have h : ∑ k, A j k • (Pi.single k 1 : Fin n → ℚ) = A j := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  rw [Matrix.mul_apply]
  conv => rhs; rw [← h, map_sum]
  simp [transform]

private theorem transform_above (i j : Fin n) (h : i < j) :
    transform A i j = 0 := by
  have e : (Pi.single j 1 : Fin n → ℚ) ∘ Fin.castLE i.isLt = 0 := by
    funext l
    exact Pi.single_eq_of_ne (by intro he; have : l.val = j.val := congrArg Fin.val he; omega) _
  simp only [transform, of_apply, row, LinearMap.coe_mk, AddHom.coe_mk, e]
  rw [det_succ_row _ (Fin.last i.val)]
  simp

private theorem transform_diag (i : Fin n) :
    transform A i i = leadingDet A i.isLt.le / leadingDet A i.isLt := by
  simp only [transform, of_apply, row, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  rw [det_succ_row _ (Fin.last i.val), Finset.sum_eq_single (Fin.last i.val)]
  · rw [updateRow_self, Function.comp_apply, show Fin.castLE i.isLt (Fin.last i.val) = i
      from rfl, Pi.single_eq_same, Fin.val_last, pow_add, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_mul, one_mul, Fin.succAbove_last]
    unfold leadingDet
    congr 1
    ext k l
    rw [submatrix_apply, updateRow_apply, if_neg k.castSucc_ne_last]
    rfl
  · intro k _ hk
    have ne : Fin.castLE i.isLt k ≠ i := fun e => hk (Fin.ext (congrArg (@Fin.val n) e))
    simp [ne]
  simp

private theorem lower_above (i j : Fin n) (h : i < j) :
    (A * (transform A)ᵀ) i j = 0 := by
  rw [transform_apply]
  simp only [row, LinearMap.coe_mk, AddHom.coe_mk]
  rw [det_zero_of_row_eq (Fin.castSucc_ne_last (⟨i.val, h⟩ : Fin j.val)), zero_div]
  funext k
  rw [updateRow_self, updateRow_apply, if_neg (Fin.castSucc_ne_last _)]
  rfl

private theorem lower_diag (hne : ∀ {r}, ∀ hr : r ≤ n, leadingDet A hr ≠ 0) (i : Fin n) :
    (A * (transform A)ᵀ) i i = 1 := by
  rw [transform_apply]
  simp only [row, LinearMap.coe_mk, AddHom.coe_mk]
  refine (div_eq_one_iff_eq (hne _)).mpr ?_
  unfold leadingDet
  congr 1
  ext k l
  rw [updateRow_apply]
  split
  next h => subst k; rfl
  rfl

private theorem lower_entry (i j : Fin n) (h : i ≤ j) :
    (A * (transform A)ᵀ) j i = shiftedDet A j h / leadingDet A i.isLt := by
  rw [transform_apply]
  simp only [row, LinearMap.coe_mk, AddHom.coe_mk, shiftedDet]
  congr 2
  ext k l
  cases k using Fin.lastCases <;> simp [updateRow_apply]

/-- No pivoting is needed when all the leading minors are nonzero. -/
theorem factor (sym : A.IsSymm) (hne : ∀ {r}, ∀ hr : r ≤ n, leadingDet A hr ≠ 0) :
    ∃ L : Matrix (Fin n) (Fin n) ℚ,
      (∀ i j, i < j → L i j = 0) ∧ (∀ i, L i i = 1) ∧
      (∀ i j : Fin n, ∀ h : i ≤ j, L j i = shiftedDet A j h / leadingDet A i.isLt) ∧
      A = L * diagonal (fun i => leadingDet A i.isLt / leadingDet A i.isLt.le) * Lᵀ := by
  let T := transform A
  let L := A * Tᵀ
  let d (i : Fin n) := leadingDet A i.isLt / leadingDet A i.isLt.le
  refine ⟨L, lower_above A, lower_diag A hne, lower_entry A, ?_⟩
  have hs : (T * L).IsSymm := by
    unfold L Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, sym, Matrix.mul_assoc]
  have ht : T.BlockTriangular OrderDual.toDual := fun i j h => transform_above A i j h
  have hl : L.BlockTriangular OrderDual.toDual := fun i j h => lower_above A i j h
  have eq : T * (L * diagonal d) = 1 := by
    rw [← Matrix.mul_assoc]
    ext i j
    rw [mul_diagonal, Matrix.one_apply]
    rcases lt_trichotomy i j with lt | rfl | gt
    · rw [(ht.mul hl) (show OrderDual.toDual j < OrderDual.toDual i from lt), zero_mul, if_neg lt.ne]
    · rw [if_pos rfl, Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [show L i i = 1 from lower_diag A hne i, mul_one, show T i i = _ from transform_diag A i]
        unfold d
        simpa only [inv_div] using inv_mul_cancel₀ (div_ne_zero (hne i.isLt) (hne i.isLt.le))
      · intro k _ ne
        rcases lt_or_gt_of_ne ne with a | a
        · unfold L T
          rw [lower_above A k i a, mul_zero]
        unfold T
        rw [transform_above A i k a, zero_mul]
      simp
    rw [hs.apply j i, (ht.mul hl) (show OrderDual.toDual i < OrderDual.toDual j from gt), zero_mul, if_neg gt.ne']
  have e := mul_eq_one_comm.mp eq
  change A = L * diagonal d * (A * Tᵀ)ᵀ
  rw [transpose_mul, transpose_transpose, sym, ← Matrix.mul_assoc, e, Matrix.one_mul]

end
end Max.Arithmetic.DyadicJetLDL
