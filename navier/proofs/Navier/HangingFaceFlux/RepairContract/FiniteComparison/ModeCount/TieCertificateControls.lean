import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.TieCertificate
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.CongruenceControls

/-! Controls for the tie certificates; each drops one hypothesis and states the failure of the
conclusion.

`inertia_of_nullComplement`:
* Rank witness (`duplicated_column_control`): for `S = diag(1, 0, -1)`, `N = (e₁, e₁)` and
  `U = (e₀)`, cast to `ℝ`: `S N = 0`, `1 + 2 = 3`, `Uᵀ S U` is signed dominant with no negative
  diagonal entry, no `T` has `T N = h • 1` with `h ≠ 0`, and `sigNeg ≥ 1`.
* Null residual (`null_residual_control`): for `S = diag(1, 1, -1)`, `N = e₁`, `T = e₁ᵀ` and
  `U = (e₀, e₂)`, cast to `ℝ`: `T N = 1 • 1`, `2 + 1 = 3`, `Uᵀ S U` is signed dominant with one
  positive diagonal entry, `S N ≠ 0`, and `sigPos = 2`.

`modeCount_add_null_le`, on `Fin 2 → ℝ` with matrix forms, each ending in
`modeCount QB QR t < modeCount QB QR c + z`:
* Positive reference (`reference_control`): `QR = diag(1, -1)` is not positive definite,
  `QB = 0`, `c = 0 < t = 1`, and the two coordinate vectors are independent and null for
  `QB - 0 QR`; `z = 2`.
* Independence (`independence_control`): `QR = 1`, `QB = diag(0, 1)`, `c = 0 < t = 1/2`, and the
  null vector `e₀` taken twice is not independent; `z = 2`.
* Null vectors (`null_control`): `QR = QB = 1`, `c = 0 < t = 1/2`, and `e₀` is independent with
  `polar (QB - 0 QR) e₀ e₀ ≠ 0`; `z = 1`.
* Strict bracket (`bracket_control`): `QR = 1`, `QB = diag(0, 1)`, `c = t = 0`, and the null
  vector `e₀` is independent; `z = 1`. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.TieControls

open Finset Matrix QuadraticMap CongruenceControls

/-- A filter count over `Fin 2` as a sum of indicator values. -/
theorem card_filter_two (P : Fin 2 → Prop) [DecidablePred P] :
    (univ.filter P).card = (if P 0 then 1 else 0) + (if P 1 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_two]

/-- A filter count over `Fin 3` as a sum of indicator values. -/
theorem card_filter_three (P : Fin 3 → Prop) [DecidablePred P] :
    (univ.filter P).card = (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
      (if P 2 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_three]

/-! ### Null complements -/

/-- Signed dominance passes from an integer matrix to its real cast. -/
theorem signedDominant_cast {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ} (h : IntSignedDominant W) :
    SignedDominant (W.map ((↑) : ℤ → ℝ)) := fun i => by
  simp only [map_apply]
  exact_mod_cast h i

theorem map_mul_int {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (B : Matrix (Fin b) (Fin c) ℤ) :
    (A * B).map ((↑) : ℤ → ℝ) = A.map ((↑) : ℤ → ℝ) * B.map ((↑) : ℤ → ℝ) :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

theorem congruence_map {n m : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) (U : Matrix (Fin n) (Fin m) ℤ) :
    (U.map ((↑) : ℤ → ℝ))ᵀ * S.map ((↑) : ℤ → ℝ) * U.map ((↑) : ℤ → ℝ) =
      (Uᵀ * S * U).map ((↑) : ℤ → ℝ) := by
  rw [map_mul_int, map_mul_int, transpose_map]

/-- `diag(1, 0, -1)`. -/
def tieDiag : Matrix (Fin 3) (Fin 3) ℤ := diagonal ![1, 0, -1]

/-- Two copies of `e₁`. -/
def twinColumns : Matrix (Fin 3) (Fin 2) ℤ := !![0, 0; 1, 1; 0, 0]

/-- The single column `e₀`. -/
def firstColumn : Matrix (Fin 3) (Fin 1) ℤ := !![1; 0; 0]

theorem twin_data :
    tieDiag * twinColumns = 0 ∧ IntSignedDominant (firstColumnᵀ * tieDiag * firstColumn) ∧
      (univ.filter fun i => (firstColumnᵀ * tieDiag * firstColumn) i i < 0).card = 0 ∧
      ((![0, 0, 1] : Fin 3 → ℤ) ⬝ᵥ tieDiag *ᵥ ![0, 0, 1] : ℤ) = -1 := by
  decide +kernel

/-- The rank witness cannot be dropped. For `S = diag(1, 0, -1)`, `N = (e₁, e₁)` and `U = (e₀)`
cast to `ℝ`: `S N = 0`, `1 + 2 = 3`, `Uᵀ S U` is signed dominant with no negative diagonal entry
and no `T` has `T N = h • 1` with `h ≠ 0`, while `sigNeg ≥ 1`. -/
theorem duplicated_column_control :
    tieDiag.map ((↑) : ℤ → ℝ) * twinColumns.map ((↑) : ℤ → ℝ) = 0 ∧ 1 + 2 = 3 ∧
      SignedDominant ((firstColumn.map ((↑) : ℤ → ℝ))ᵀ * tieDiag.map ((↑) : ℤ → ℝ) *
        firstColumn.map ((↑) : ℤ → ℝ)) ∧
      (univ.filter fun i => ((firstColumn.map ((↑) : ℤ → ℝ))ᵀ * tieDiag.map ((↑) : ℤ → ℝ) *
        firstColumn.map ((↑) : ℤ → ℝ)) i i < 0).card = 0 ∧
      (¬ ∃ (T : Matrix (Fin 2) (Fin 3) ℝ) (h : ℝ),
        h ≠ 0 ∧ T * twinColumns.map ((↑) : ℤ → ℝ) = h • 1) ∧
      1 ≤ sigNeg (tieDiag.map ((↑) : ℤ → ℝ)).toQuadraticForm' := by
  obtain ⟨hN, hU, hneg, hval⟩ := twin_data
  rw [congruence_map]
  refine ⟨by rw [← map_mul_int, hN, Matrix.map_zero _ Int.cast_zero], rfl,
    signedDominant_cast hU, ?_, ?_, ?_⟩
  · rw [← hneg]
    exact congrArg Finset.card (Finset.filter_congr fun i _ => by simp)
  · rintro ⟨T, h, hh, hT⟩
    have h00 := congrFun (congrFun hT 0) 0
    have h01 := congrFun (congrFun hT 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, twinColumns, Matrix.smul_apply] at h00 h01
    exact hh (by linarith)
  · exact one_le_sigNeg (v := fun i => ((![0, 0, 1] : Fin 3 → ℤ) i : ℝ))
      (by rw [cast_form, hval]; norm_num)

/-- `diag(1, 1, -1)`. -/
def nonsingularDiag : Matrix (Fin 3) (Fin 3) ℤ := diagonal ![1, 1, -1]

/-- The column `e₁`. -/
def middleColumn : Matrix (Fin 3) (Fin 1) ℤ := !![0; 1; 0]

/-- The row `e₁ᵀ`. -/
def middleRow : Matrix (Fin 1) (Fin 3) ℤ := !![0, 1, 0]

/-- The columns `e₀, e₂`. -/
def outerColumns : Matrix (Fin 3) (Fin 2) ℤ := !![1, 0; 0, 0; 0, 1]

theorem nonsingular_data :
    middleRow * middleColumn = 1 ∧ nonsingularDiag * middleColumn ≠ 0 ∧
      IntSignedDominant (outerColumnsᵀ * nonsingularDiag * outerColumns) ∧
      (univ.filter fun i => 0 < (outerColumnsᵀ * nonsingularDiag * outerColumns) i i).card = 1 ∧
      IntSignedDominant nonsingularDiag ∧ (∀ i j, nonsingularDiag i j = nonsingularDiag j i) ∧
      (univ.filter fun i => 0 < nonsingularDiag i i).card = 2 := by
  decide +kernel

/-- The null residual cannot be dropped. For `S = diag(1, 1, -1)`, `N = e₁`, `T = e₁ᵀ` and
`U = (e₀, e₂)` cast to `ℝ`: `T N = 1 • 1`, `2 + 1 = 3` and `Uᵀ S U` is signed dominant with one
positive diagonal entry, but `S N ≠ 0` and `sigPos = 2`. -/
theorem null_residual_control :
    middleRow.map ((↑) : ℤ → ℝ) * middleColumn.map ((↑) : ℤ → ℝ) = (1 : ℝ) • 1 ∧ 2 + 1 = 3 ∧
      SignedDominant ((outerColumns.map ((↑) : ℤ → ℝ))ᵀ * nonsingularDiag.map ((↑) : ℤ → ℝ) *
        outerColumns.map ((↑) : ℤ → ℝ)) ∧
      (univ.filter fun i => 0 < ((outerColumns.map ((↑) : ℤ → ℝ))ᵀ *
        nonsingularDiag.map ((↑) : ℤ → ℝ) * outerColumns.map ((↑) : ℤ → ℝ)) i i).card = 1 ∧
      nonsingularDiag.map ((↑) : ℤ → ℝ) * middleColumn.map ((↑) : ℤ → ℝ) ≠ 0 ∧
      sigPos (nonsingularDiag.map ((↑) : ℤ → ℝ)).toQuadraticForm' = 2 := by
  obtain ⟨hT, hN, hU, hpos, hS, hsymm, hpos3⟩ := nonsingular_data
  rw [congruence_map]
  refine ⟨by rw [← map_mul_int, hT, one_smul, Matrix.map_one _ Int.cast_zero Int.cast_one], rfl,
    signedDominant_cast hU, ?_, fun h => hN ?_, ?_⟩
  · rw [← hpos]
    exact congrArg Finset.card (Finset.filter_congr fun i _ => by simp)
  · rw [← map_mul_int] at h
    exact Matrix.map_injective Int.cast_injective (h.trans (Matrix.map_zero _ Int.cast_zero).symm)
  · have h := inertia_of_signedDominant (W := nonsingularDiag.map ((↑) : ℤ → ℝ))
      (IsSymm.map (Matrix.ext fun i j => hsymm j i) _) (signedDominant_cast hS)
    rw [h.1, ← hpos3]
    exact congrArg Finset.card (Finset.filter_congr fun i _ => by simp)

/-! ### Bracket saturation -/

/-- The forms `A ↦ xᵀ A x` subtract and scale entrywise. -/
theorem shifted_matrix (A B : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    A.toQuadraticForm' - c • B.toQuadraticForm' = (A - c • B).toQuadraticForm' := by
  ext x
  simp [matrixForm_apply, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul]

theorem polar_matrix (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : Fin 2 → ℝ) :
    QuadraticMap.polar A.toQuadraticForm' x y = x ⬝ᵥ A *ᵥ y + y ⬝ᵥ A *ᵥ x := by
  simp only [QuadraticMap.polar, matrixForm_apply, mulVec_add, dotProduct_add, add_dotProduct]
  ring

/-- Mode count of matrix forms on `Fin 2 → ℝ` read off a signed dominant symmetric shift. -/
theorem modeCount_matrix {A B : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hs : (A - c • B).IsSymm)
    (hd : SignedDominant (A - c • B)) :
    modeCount A.toQuadraticForm' B.toQuadraticForm' c =
      (univ.filter fun i => (A - c • B) i i < 0).card := by
  rw [modeCount, shifted_matrix]
  exact (inertia_of_signedDominant hs hd).2.1

/-- The coordinate vectors of `Fin 2 → ℝ`. -/
def axes : Fin 2 → Fin 2 → ℝ := fun k => Pi.single k 1

theorem axes_independent : LinearIndependent ℝ axes := by
  convert (Pi.basisFun ℝ (Fin 2)).linearIndependent
  funext k
  simp [axes]

/-- The reference must be positive definite. `QR = diag(1, -1)` is not, `QB = 0`, `c = 0 < t = 1`
and the coordinate vectors are independent and null for `QB - 0 QR`, while the mode count at `1`
is below the mode count at `0` plus `2`. -/
theorem reference_control :
    ¬ (diagonal ![(1 : ℝ), -1]).toQuadraticForm'.PosDef ∧ (0 : ℝ) < 1 ∧
      LinearIndependent ℝ axes ∧
      (∀ k y, QuadraticMap.polar ((0 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' -
        (0 : ℝ) • (diagonal ![(1 : ℝ), -1]).toQuadraticForm') (axes k) y = 0) ∧
      modeCount (0 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm'
          (diagonal ![(1 : ℝ), -1]).toQuadraticForm' 1 <
        modeCount (0 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm'
          (diagonal ![(1 : ℝ), -1]).toQuadraticForm' 0 + 2 := by
  refine ⟨fun h => ?_, one_pos, axes_independent, fun k y => ?_, ?_⟩
  · have := h (Pi.single 1 1) (by simp)
    simp [matrixForm_apply, mulVec, dotProduct, Pi.single_apply] at this
    linarith
  · rw [zero_smul, sub_zero, polar_matrix]
    simp
  · rw [modeCount_matrix (by
        unfold Matrix.IsSymm
        simp) (fun i => by fin_cases i <;> simp [Finset.sum_erase_eq_sub, Fin.sum_univ_two])]
    have h0 : modeCount (0 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm'
        (diagonal ![(1 : ℝ), -1]).toQuadraticForm' 0 = 0 :=
      modeCount_eq_zero_of_le fun x => by simp [matrixForm_apply]
    rw [h0, card_filter_two]
    norm_num

/-- `diag(0, 1)`. -/
def lowDiag : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]

theorem lowDiag_null (y : Fin 2 → ℝ) :
    QuadraticMap.polar (lowDiag.toQuadraticForm' -
      (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm') (axes 0) y = 0 := by
  rw [zero_smul, sub_zero, polar_matrix]
  simp [lowDiag, axes, mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]

theorem lowDiag_count_zero :
    modeCount lowDiag.toQuadraticForm' (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' 0 = 0 :=
  modeCount_eq_zero_of_le fun x => by
    simp [lowDiag, matrixForm_apply, mulVec, dotProduct, Fin.sum_univ_two, mul_self_nonneg]

/-- Independence cannot be dropped. With `QR = 1`, `QB = diag(0, 1)` and `c = 0 < t = 1/2`, the
null vector `e₀` taken twice is not independent, and the mode count at `1/2` is below the mode
count at `0` plus `2`. -/
theorem independence_control :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm'.PosDef ∧ (0 : ℝ) < 1 / 2 ∧
      ¬ LinearIndependent ℝ (fun _ : Fin 2 => axes 0) ∧
      (∀ (k : Fin 2) y, QuadraticMap.polar (lowDiag.toQuadraticForm' -
        (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm') ((fun _ => axes 0) k) y = 0) ∧
      modeCount lowDiag.toQuadraticForm' (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' (1 / 2) <
        modeCount lowDiag.toQuadraticForm' (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' 0 +
          2 := by
  refine ⟨Matrix.PosDef.one.toQuadraticForm', by norm_num, fun h => ?_,
    fun _ y => lowDiag_null y, ?_⟩
  · exact absurd (h.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)
  · rw [lowDiag_count_zero, modeCount_matrix (by
        unfold Matrix.IsSymm lowDiag
        simp) (fun i => by
        fin_cases i <;> norm_num [lowDiag, Finset.sum_erase_eq_sub, Fin.sum_univ_two]),
      card_filter_two]
    norm_num [lowDiag]

/-- The null condition cannot be dropped. With `QR = QB = 1` and `c = 0 < t = 1/2`, the vector
`e₀` is independent with `polar (QB - 0 QR) e₀ e₀ ≠ 0`, and the mode count at `1/2` is below the
mode count at `0` plus `1`. -/
theorem null_control :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm'.PosDef ∧ (0 : ℝ) < 1 / 2 ∧
      LinearIndependent ℝ (fun _ : Fin 1 => axes 0) ∧
      QuadraticMap.polar ((1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' -
        (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm') (axes 0) (axes 0) ≠ 0 ∧
      modeCount (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm'
          (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' (1 / 2) <
        modeCount (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm'
          (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' 0 + 1 := by
  refine ⟨Matrix.PosDef.one.toQuadraticForm', by norm_num,
    linearIndependent_unique_iff.mpr (by simp [axes]), ?_, ?_⟩
  · rw [zero_smul, sub_zero, polar_matrix]
    simp [axes, mulVec, dotProduct, Pi.single_apply]
  · rw [modeCount_matrix (by
        unfold Matrix.IsSymm
        simp) (fun i => by
        fin_cases i <;> norm_num [Finset.sum_erase_eq_sub, Fin.sum_univ_two]),
      card_filter_two]
    have h0 : modeCount (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm'
        (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' 0 = 0 :=
      modeCount_eq_zero_of_le fun x => by
        simp only [zero_mul, matrixForm_apply, one_mulVec, dotProduct, Fin.sum_univ_two]
        nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
    rw [h0]
    norm_num

/-- The bracket must be strict. With `QR = 1`, `QB = diag(0, 1)` and `c = t = 0`, the null vector
`e₀` is independent, and the mode count at `0` is below itself plus `1`. -/
theorem bracket_control :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm'.PosDef ∧
      LinearIndependent ℝ (fun _ : Fin 1 => axes 0) ∧
      (∀ (k : Fin 1) y, QuadraticMap.polar (lowDiag.toQuadraticForm' -
        (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm') ((fun _ => axes 0) k) y = 0) ∧
      modeCount lowDiag.toQuadraticForm' (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' 0 <
        modeCount lowDiag.toQuadraticForm' (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' 0 +
          1 := by
  exact ⟨Matrix.PosDef.one.toQuadraticForm', linearIndependent_unique_iff.mpr (by simp [axes]),
    fun _ y => lowDiag_null y, Nat.lt_succ_self _⟩

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.TieControls
