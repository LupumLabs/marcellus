import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pressure correction in reduced coarse coordinates

The columns of `U` are pressure images of coarse basis vectors. If a basis exposes
the invisible coordinates as `U = [V, 0]`, the energy on the retained coordinates
is the Schur complement of the invisible energy block. Restricting the Galerkin
solve to a subspace loses the energy Gram of the solve error. -/

namespace Mhd.PressureCoarseImage

open Matrix

noncomputable section

variable {pressure coarse visible hidden : Type*}

/-- Pressure action of an exact Galerkin coarse solve when `E` is invertible. -/
def correction [Fintype coarse] [DecidableEq coarse]
    (U : Matrix pressure coarse ℝ) (E : Matrix coarse coarse ℝ) : Matrix pressure pressure ℝ :=
  U * E⁻¹ * Uᵀ

section Condensation

variable [Fintype visible] [Fintype hidden] [DecidableEq visible] [DecidableEq hidden]

/-- Eliminate the hidden block of the Galerkin energy before keeping the visible coordinates. -/
def condensedEnergy (E : Matrix (visible ⊕ hidden) (visible ⊕ hidden) ℝ) :
    Matrix visible visible ℝ :=
  E.toBlocks₁₁ - E.toBlocks₁₂ * E.toBlocks₂₂⁻¹ * E.toBlocks₂₁

private theorem inv_condensedEnergy {E : Matrix (visible ⊕ hidden) (visible ⊕ hidden) ℝ}
    (hE : E.PosDef) : (condensedEnergy E)⁻¹ = E⁻¹.toBlocks₁₁ := by
  have hD : E.toBlocks₂₂.PosDef := hE.submatrix Sum.inr_injective
  have hBlocks : IsUnit (fromBlocks E.toBlocks₁₁ E.toBlocks₁₂ E.toBlocks₂₁ E.toBlocks₂₂) := by
    rw [fromBlocks_toBlocks]
    exact hE.isUnit
  letI := hD.isUnit.invertible
  letI := hBlocks.invertible
  letI := invertibleOfFromBlocks₂₂Invertible E.toBlocks₁₁ E.toBlocks₁₂ E.toBlocks₂₁ E.toBlocks₂₂
  have hinv := invOf_fromBlocks₂₂_eq E.toBlocks₁₁ E.toBlocks₁₂ E.toBlocks₂₁ E.toBlocks₂₂
  simp only [invOf_eq_nonsing_inv, fromBlocks_toBlocks] at hinv
  rw [hinv, toBlocks_fromBlocks₁₁, condensedEnergy]

theorem condensedEnergy_posDef {E : Matrix (visible ⊕ hidden) (visible ⊕ hidden) ℝ}
    (hE : E.PosDef) : (condensedEnergy E).PosDef := by
  apply posDef_inv_iff.mp
  rw [inv_condensedEnergy hE]
  exact hE.inv.submatrix Sum.inl_injective

/-- The condensed solve gives exactly the full pressure correction, for every pressure load. -/
theorem correction_eq_condensed {E : Matrix (visible ⊕ hidden) (visible ⊕ hidden) ℝ}
    (hE : E.PosDef) (V : Matrix pressure visible ℝ) :
    correction (fromCols V (0 : Matrix pressure hidden ℝ)) E = correction V (condensedEnergy E) := by
  unfold correction
  rw [inv_condensedEnergy hE]
  conv_lhs => rw [← fromBlocks_toBlocks E⁻¹]
  simp only [transpose_fromCols, transpose_zero, fromCols_mul_fromBlocks, fromCols_mul_fromRows,
    Matrix.zero_mul, Matrix.mul_zero, add_zero]

end Condensation

section Rank

variable [Fintype coarse] [DecidableEq coarse] [Fintype pressure]
variable {E : Matrix coarse coarse ℝ}

/-- The only pressure loads invisible to the correction are those orthogonal to the image. -/
theorem correction_mulVec_eq_zero_iff (hE : E.PosDef) (U : Matrix pressure coarse ℝ)
    (q : pressure → ℝ) : correction U E *ᵥ q = 0 ↔ Uᵀ *ᵥ q = 0 := by
  constructor
  · intro hz
    by_contra hq
    have positive : 0 < (Uᵀ *ᵥ q) ⬝ᵥ (E⁻¹ *ᵥ (Uᵀ *ᵥ q)) := by
      simpa only [star_trivial] using hE.inv.dotProduct_mulVec_pos hq
    have energy : q ⬝ᵥ (correction U E *ᵥ q) = (Uᵀ *ᵥ q) ⬝ᵥ (E⁻¹ *ᵥ (Uᵀ *ᵥ q)) := by
      rw [correction, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    rw [hz, dotProduct_zero] at energy
    exact (ne_of_gt positive) energy.symm
  · intro hz
    simp only [correction, ← mulVec_mulVec, hz, mulVec_zero]

/-- Positive energy can change the strength of the image, while its pressure rank is fixed. -/
theorem correction_rank (hE : E.PosDef) (U : Matrix pressure coarse ℝ) :
    (correction U E).rank = U.rank := by
  have hker : (correction U E).mulVecLin.ker = Uᵀ.mulVecLin.ker := by
    ext q
    simpa only [LinearMap.mem_ker, mulVecLin_apply] using correction_mulVec_eq_zero_iff hE U q
  have hfull := (correction U E).mulVecLin.finrank_range_add_finrank_ker
  have himage := Uᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [hker, ← Matrix.rank] at hfull
  rw [← Matrix.rank, rank_transpose] at himage
  exact Nat.add_right_cancel (hfull.trans himage.symm)

end Rank

/-- Raw deletion leaves the rank unchanged because both energies are positive definite. -/
theorem correction_rank_eq_rawDeletion [Fintype pressure] [Fintype visible] [Fintype hidden]
    [DecidableEq visible] [DecidableEq hidden]
    {E : Matrix (visible ⊕ hidden) (visible ⊕ hidden) ℝ} (hE : E.PosDef)
    (V : Matrix pressure visible ℝ) :
    (correction (fromCols V (0 : Matrix pressure hidden ℝ)) E).rank =
      (correction V E.toBlocks₁₁).rank := by
  have hA : E.toBlocks₁₁.PosDef := hE.submatrix Sum.inl_injective
  rw [correction_eq_condensed hE, correction_rank (condensedEnergy_posDef hE), correction_rank hA]

section GalerkinRestriction

open scoped MatrixOrder

variable {retained : Type*} [Fintype coarse] [DecidableEq coarse]
  [Fintype retained] [DecidableEq retained]
variable {E : Matrix coarse coarse ℝ}

/-- The pressure correction lost by restriction is the energy Gram of the error
between the full and restricted Galerkin solves. -/
theorem correction_sub_restricted_eq_residual_gram (hE : E.PosDef)
    (U : Matrix pressure coarse ℝ) (W : Matrix coarse retained ℝ)
    (hW : (Wᵀ * E * W).PosDef) :
    let Y := E⁻¹ * Uᵀ - W * ((Wᵀ * E * W)⁻¹ * (Wᵀ * Uᵀ))
    correction U E - correction (U * W) (Wᵀ * E * W) = Yᵀ * E * Y := by
  let X := E⁻¹ * Uᵀ
  let T := (Wᵀ * E * W)⁻¹ * (Wᵀ * Uᵀ)
  let Y := X - W * T
  have hSymm : Eᵀ = E := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hE.isHermitian.eq
  have hX : E * X = Uᵀ := by
    dsimp only [X]
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ (E.isUnit_iff_isUnit_det.mp hE.isUnit),
      Matrix.one_mul]
  have hXT : Xᵀ * E = U := by
    simpa only [transpose_mul, hSymm, transpose_transpose] using congrArg Matrix.transpose hX
  have hT : (Wᵀ * E * W) * T = Wᵀ * Uᵀ := by
    dsimp only [T]
    rw [← Matrix.mul_assoc,
      mul_nonsing_inv _ ((Wᵀ * E * W).isUnit_iff_isUnit_det.mp hW.isUnit), Matrix.one_mul]
  have hY : (Wᵀ * E) * Y = 0 := by
    dsimp only [Y]
    rw [Matrix.mul_sub, Matrix.mul_assoc Wᵀ E X, hX, ← Matrix.mul_assoc (Wᵀ * E) W T,
      hT, sub_self]
  have orthogonal : (W * T)ᵀ * E * Y = 0 := by
    rw [transpose_mul, Matrix.mul_assoc Tᵀ Wᵀ E, Matrix.mul_assoc Tᵀ (Wᵀ * E) Y,
      hY, Matrix.mul_zero]
  change _ = Yᵀ * E * Y
  calc
    _ = U * Y := by
      simp only [Y, X, T, correction, transpose_mul, Matrix.mul_sub, Matrix.mul_assoc]
    _ = Yᵀ * E * Y := by
      symm
      change (X - W * T)ᵀ * E * Y = U * Y
      rw [transpose_sub, Matrix.sub_mul, Matrix.sub_mul, hXT, orthogonal, sub_zero]

variable [Fintype pressure]

/-- A Galerkin correction on a restricted subspace is positive semidefinite
and bounded above by the full correction. -/
theorem restricted_correction_bounds (hE : E.PosDef)
    (U : Matrix pressure coarse ℝ) (W : Matrix coarse retained ℝ)
    (hW : (Wᵀ * E * W).PosDef) :
    0 ≤ correction (U * W) (Wᵀ * E * W) ∧
    correction (U * W) (Wᵀ * E * W) ≤ correction U E := by
  constructor
  · apply nonneg_iff_posSemidef.mpr
    simpa only [correction, conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hW.inv.posSemidef.conjTranspose_mul_mul_same (U * W)ᵀ
  · rw [Matrix.le_iff, correction_sub_restricted_eq_residual_gram hE U W hW]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hE.posSemidef.conjTranspose_mul_mul_same (E⁻¹ * Uᵀ - W * ((Wᵀ * E * W)⁻¹ * (Wᵀ * Uᵀ)))

/-- Lifting pressure covectors by `E⁻¹Uᵀ` produces a restricted correction
with image `CV` and energy `VᵀCV`, where `C = UE⁻¹Uᵀ`. -/
theorem covector_correction (hE : E.PosDef) (U : Matrix pressure coarse ℝ)
    (V : Matrix pressure retained ℝ) (hV : (Vᵀ * correction U E * V).PosDef) :
    let C := correction U E
    let W := E⁻¹ * Uᵀ * V
    Wᵀ * E * W = Vᵀ * C * V ∧
    correction (U * W) (Wᵀ * E * W) = correction (C * V) (Vᵀ * C * V) ∧
    0 ≤ correction (C * V) (Vᵀ * C * V) ∧
    correction (C * V) (Vᵀ * C * V) ≤ C ∧
    (correction (C * V) (Vᵀ * C * V)).rank = Fintype.card retained := by
  let C := correction U E
  let W := E⁻¹ * Uᵀ * V
  have hSymm : Eᵀ = E := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hE.isHermitian.eq
  have hEW : E * W = Uᵀ * V := by
    simp only [W, ← Matrix.mul_assoc, mul_nonsing_inv _ (E.isUnit_iff_isUnit_det.mp hE.isUnit),
      Matrix.one_mul]
  have hWE : Wᵀ * E = Vᵀ * U := by
    simpa only [transpose_mul, hSymm, transpose_transpose] using congrArg Matrix.transpose hEW
  have hGram : Wᵀ * E * W = Vᵀ * C * V := by
    rw [hWE]
    simp only [W, C, correction, Matrix.mul_assoc]
  have hImage : U * W = C * V := by
    simp only [W, C, correction, Matrix.mul_assoc]
  have hW : (Wᵀ * E * W).PosDef := hGram.symm ▸ hV
  obtain ⟨hNonneg, hLe⟩ := restricted_correction_bounds hE U W hW
  rw [hGram, hImage] at hNonneg hLe
  refine ⟨hGram, by rw [hGram, hImage], hNonneg, hLe, ?_⟩
  rw [correction_rank hV]
  apply le_antisymm (rank_le_card_width _)
  calc
    Fintype.card retained = (Vᵀ * C * V).rank := (rank_of_isUnit _ hV.isUnit).symm
    _ ≤ (C * V).rank := by rw [Matrix.mul_assoc]; exact rank_mul_le_right _ _

end GalerkinRestriction

namespace InvisibleCoordinate

/-- Two coarse directions with energy `[[1 + t², t], [t, 1]]`. -/
def energy (t : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fromBlocks ((1 + t ^ 2) • 1) (t • 1) (t • 1) 1

/-- The second coarse direction has zero pressure image. -/
def image : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromCols 1 0

theorem image_hidden_zero : image.toCols₂ = 0 := rfl

def rawDeletion (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  correction image.toCols₁ (energy t).toBlocks₁₁

theorem energy_posDef (t : ℝ) : (energy t).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · simp [energy, IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose]
  · have form : star x ⬝ᵥ (energy t *ᵥ x) =
        (x (.inl 0)) ^ 2 + (t * x (.inl 0) + x (.inr 0)) ^ 2 := by
      simp [energy, dotProduct, mulVec, Fintype.sum_sum_type]
      ring
    rw [form]
    by_cases h₁ : x (.inl 0) = 0
    · have h₂ : x (.inr 0) ≠ 0 := by
        intro hz
        apply hx
        funext i
        rcases i with i | i <;> fin_cases i <;> assumption
      simpa [h₁] using sq_pos_of_ne_zero h₂
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (sq_nonneg _)

/-- Condensation leaves the unit energy and the full pressure correction is the identity. -/
theorem full_correction (t : ℝ) : correction image (energy t) = 1 := by
  have condensed : condensedEnergy (energy t) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [condensedEnergy, energy, pow_two]
  rw [image, correction_eq_condensed (energy_posDef t), condensed, correction]
  simp

theorem rawDeletion_eq (t : ℝ) : rawDeletion t = (1 + t ^ 2)⁻¹ • 1 := by
  simp only [rawDeletion, image, toCols₁_fromCols, energy, toBlocks_fromBlocks₁₁, correction,
    transpose_one, Matrix.one_mul, Matrix.mul_one]
  apply inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ (show 1 + t ^ 2 ≠ 0 by positivity), one_smul]

theorem deletion_same_rank (t : ℝ) :
    (correction image (energy t)).rank = 1 ∧ (rawDeletion t).rank = 1 := by
  have hA : (energy t).toBlocks₁₁.PosDef := (energy_posDef t).submatrix Sum.inl_injective
  rw [full_correction, rawDeletion, correction_rank hA, image, toCols₁_fromCols]
  simp

/-- With primal energy `energy t`, divergence `image`, and the full coarse basis, the
reference pressure metric is the unit full correction. Raw deletion can lose an
arbitrarily large factor of that pressure strength at the same rank. -/
theorem rawDeletion_unbounded_loss (factor : ℝ) :
    ∃ t : ℝ, factor * rawDeletion t 0 0 < correction image (energy t) 0 0 := by
  let t := max factor 0 + 1
  have h : factor < 1 + t ^ 2 := by
    dsimp only [t]
    nlinarith [le_max_left factor 0, le_max_right factor 0, sq_nonneg (max factor 0)]
  refine ⟨t, ?_⟩
  rw [full_correction, rawDeletion_eq]
  simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one, div_eq_mul_inv] using
    (div_lt_one (show 0 < 1 + t ^ 2 by positivity)).mpr h

end InvisibleCoordinate

namespace StrengthTruncation

open scoped MatrixOrder

/-- Two pressure channels and three primal coordinates, with unit primal energy. -/
def divergence : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 3 / 5, 4 / 5]

def coarseBasis : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]

def reference : Matrix (Fin 2) (Fin 2) ℝ := correction divergence 1

def localPressure : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1 / 2]

def fullCorrection : Matrix (Fin 2) (Fin 2) ℝ :=
  correction (divergence * coarseBasis) (coarseBasisᵀ * coarseBasis)

def strongerCorrection : Matrix (Fin 2) (Fin 2) ℝ :=
  correction (replicateCol (Fin 1) ((divergence * coarseBasis).col 0)) 1

def weakerCorrection : Matrix (Fin 2) (Fin 2) ℝ :=
  correction (replicateCol (Fin 1) ((divergence * coarseBasis).col 1)) 1

/-- The two Galerkin components are already in a pressure eigenbasis and have
distinct strengths `1` and `9/25` in the reference metric. -/
theorem normalized_corrections :
    reference = 1 ∧ fullCorrection = diagonal ![1, 9 / 25] ∧
    strongerCorrection = diagonal ![1, 0] ∧ weakerCorrection = diagonal ![0, 9 / 25] := by
  have hE : coarseBasisᵀ * coarseBasis = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [coarseBasis, mul_apply, transpose_apply, Matrix.one_apply, Fin.sum_univ_three,
        cons_val_two]
  have hU : divergence * coarseBasis = !![1, 0; 0, 3 / 5] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [divergence, coarseBasis, mul_apply, Fin.sum_univ_three, cons_val_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [reference, correction, divergence, mul_apply, transpose_apply, Matrix.one_apply,
        Fin.sum_univ_three, cons_val_two]
  · rw [fullCorrection, hE, hU]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [correction, mul_apply, transpose_apply, diagonal, Fin.sum_univ_two]
  · rw [strongerCorrection, hU]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [correction, mul_apply, transpose_apply, diagonal, replicateCol_apply, col_apply]
  · rw [weakerCorrection, hU]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [correction, mul_apply, transpose_apply, diagonal, replicateCol_apply, col_apply]

/-- The weaker component is a positive correction capped by the available Galerkin action. -/
theorem weaker_capped : 0 ≤ weakerCorrection ∧ weakerCorrection ≤ fullCorrection := by
  obtain ⟨_, hFull, _, hWeak⟩ := normalized_corrections
  rw [hFull, hWeak, nonneg_iff_posSemidef, Matrix.le_iff, diagonal_sub]
  constructor <;> rw [posSemidef_diagonal_iff] <;> intro i <;> fin_cases i <;> norm_num

/-- Strength-only rank-one truncation can miss the entire pressure deficit.
The full correction and the weaker component both meet the same lower target
and upper cap. -/
theorem strongest_truncation_fails :
    localPressure.PosDef ∧ fullCorrection ≤ reference ∧
    fullCorrection = strongerCorrection + weakerCorrection ∧
    strongerCorrection.rank = 1 ∧ weakerCorrection.rank = 1 ∧
    ¬ (3 / 4 : ℝ) • reference ≤ localPressure + strongerCorrection ∧
    (3 / 4 : ℝ) • reference ≤ localPressure + fullCorrection ∧
    localPressure + fullCorrection ≤ (2 : ℝ) • reference ∧
    (3 / 4 : ℝ) • reference ≤ localPressure + weakerCorrection ∧
    localPressure + weakerCorrection ≤ (2 : ℝ) • reference := by
  obtain ⟨hRef, hFull, hStrong, hWeak⟩ := normalized_corrections
  rw [hRef, hFull, hStrong, hWeak]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [localPressure, posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  · rw [Matrix.le_iff, ← diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  · rw [diagonal_add]
    congr 1
    funext i
    fin_cases i <;> norm_num
  · norm_num [rank_diagonal, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
  · norm_num [rank_diagonal, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
  · intro h
    have deficient := (Matrix.le_iff.mp h).diag_nonneg (i := 1)
    norm_num [localPressure, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply] at deficient
  all_goals
    rw [localPressure, Matrix.le_iff, smul_one_eq_diagonal, diagonal_add, diagonal_sub,
      posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num

end StrengthTruncation

end

/-- info: 'Mhd.PressureCoarseImage.condensedEnergy_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms condensedEnergy_posDef

/-- info: 'Mhd.PressureCoarseImage.correction_eq_condensed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correction_eq_condensed

/-- info: 'Mhd.PressureCoarseImage.correction_rank_eq_rawDeletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correction_rank_eq_rawDeletion

/-- info: 'Mhd.PressureCoarseImage.correction_sub_restricted_eq_residual_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correction_sub_restricted_eq_residual_gram

/-- info: 'Mhd.PressureCoarseImage.covector_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms covector_correction

/-- info: 'Mhd.PressureCoarseImage.InvisibleCoordinate.rawDeletion_unbounded_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms InvisibleCoordinate.rawDeletion_unbounded_loss

/-- info: 'Mhd.PressureCoarseImage.StrengthTruncation.strongest_truncation_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StrengthTruncation.strongest_truncation_fails

end Mhd.PressureCoarseImage
