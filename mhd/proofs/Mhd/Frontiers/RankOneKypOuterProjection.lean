import Mhd.Frontiers.RankOneKypCollisionAnchor
import Mhd.Frontiers.RankOneKypRecoveryArcs
import Mhd.Frontiers.RankOneKypTailBounds

/-! Exact necessary four-entry constraints for the full rank-one terminal pencils. -/

namespace Mhd.RankOneKypOuterProjection

open Matrix RankOneKypTraceGap RankOneKypPerspective RankOneKypRecoveryBounds
open RankOneKypLowerCertificates RankOneKypRecoveryArcs RankOneKypWitness
open RankOneKypTailBounds
open scoped MatrixOrder

noncomputable section

private def reflection : Mat4 := diagonal ![1, -1, -1, 1]

private theorem reflection_transpose : reflectionᵀ = reflection := by
  ext i j
  by_cases hij : i = j
  · subst j
    rfl
  · simp [reflection, transpose_apply, hij, Ne.symm hij]

private theorem reflection_square : reflection * reflection = 1 := by
  rw [reflection, diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diagonal_apply, one_apply, cons_val_two, cons_val_three]

/-- Conjugation by the diagonal parity reflection `(1,-1,-1,1)`. -/
def conjugate (M : Mat4) : Mat4 := reflection * M * reflection

@[simp] theorem trace_conjugate (M : Mat4) : (conjugate M).trace = M.trace := by
  rw [conjugate, Matrix.trace_mul_comm, ← Matrix.mul_assoc, reflection_square, Matrix.one_mul]

private theorem conjugate_one : conjugate 1 = 1 := by
  simp [conjugate, reflection_square]

private theorem conjugate_add (M N : Mat4) : conjugate (M + N) = conjugate M + conjugate N := by
  simp only [conjugate, Matrix.mul_add, Matrix.add_mul]

private theorem conjugate_sub (M N : Mat4) : conjugate (M - N) = conjugate M - conjugate N := by
  simp only [conjugate, Matrix.mul_sub, Matrix.sub_mul]

private theorem conjugate_smul (c : ℝ) (M : Mat4) : conjugate (c • M) = c • conjugate M := by
  simp only [conjugate, Matrix.mul_smul, Matrix.smul_mul]

private theorem conjugate_mul (M N : Mat4) : conjugate (M * N) = conjugate M * conjugate N := by
  simp only [conjugate, Matrix.mul_assoc, ← Matrix.mul_assoc reflection reflection,
    reflection_square, Matrix.one_mul]

private theorem conjugate_transpose (M : Mat4) : conjugate Mᵀ = (conjugate M)ᵀ := by
  simp only [conjugate, transpose_mul, reflection_transpose, Matrix.mul_assoc]

theorem conjugate_posSemidef {M : Mat4} (hM : M.PosSemidef) :
    (conjugate M).PosSemidef := by
  simpa only [conjugate, conjTranspose_eq_transpose_of_trivial, reflection_transpose] using
    hM.mul_mul_conjTranspose_same reflection

private theorem conjugate_skew (a b : ℝ) : conjugate (skew a b) = -skew a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [conjugate, reflection, skew, diagonal_mul, mul_diagonal, cons_val_two, cons_val_three]

private theorem conjugate_J0 : conjugate J0 = J0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [conjugate, reflection, J0, diagonal_mul, mul_diagonal, diagonal_apply,
      cons_val_two, cons_val_three]

private theorem conjugate_projector : conjugate lowerProjector = lowerProjector := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [conjugate, reflection, lowerProjector, diagonal_mul, mul_diagonal, diagonal_apply,
      cons_val_two, cons_val_three]

private def oddPart (Q : Mat4) : Mat4 := (1 / 2 : ℝ) • (Q - conjugate Q)

private def centeredPencil (Q : Mat4) (a b ω : ℝ) : Mat4 :=
  J0 + (2 * ω) • (Q * skew a b - skew a b * Q) -
    (15 / 4 : ℝ) • (Q * lowerProjector * Qᵀ)

private theorem centeredPencil_eq (U : Mat4) (a b ω : ℝ) :
    centeredPencil (U - (6 / 5 : ℝ) • 1) a b ω = pencil U a b ω (4 / 3) := by
  simp only [centeredPencil, pencil_terminal_eq, drift, terminalPenalty, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  module

private theorem centeredPencil_conjugate (Q : Mat4) (a b ω : ℝ) :
    centeredPencil (-conjugate Q) a b ω = conjugate (centeredPencil Q a b ω) := by
  simp only [centeredPencil, conjugate_sub, conjugate_add, conjugate_smul, conjugate_mul,
    conjugate_J0, conjugate_projector, conjugate_skew, conjugate_transpose,
    transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

private theorem centeredPencil_midpoint (Q M : Mat4) (a b ω : ℝ) :
    centeredPencil ((1 / 2 : ℝ) • (Q + M)) a b ω =
      (1 / 2 : ℝ) • (centeredPencil Q a b ω + centeredPencil M a b ω) +
        (15 / 16 : ℝ) • ((Q - M) * lowerProjector * (Q - M)ᵀ) := by
  simp only [centeredPencil, transpose_smul, transpose_add, transpose_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub]
  module

private theorem oddPart_eq (U : Mat4) (hU : U.IsSymm) (a b W ρ : ℝ) :
    oddPart (U - (6 / 5 : ℝ) • 1) =
      storage (ofStorage U a b W ρ) - (6 / 5 : ℝ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [oddPart, conjugate, reflection, diagonal_mul, mul_diagonal,
      storage, ofStorage, Matrix.smul_apply, Matrix.sub_apply, one_apply,
      cons_val_two, cons_val_three, hU.apply 0 1, hU.apply 0 2, hU.apply 1 3, hU.apply 2 3] <;>
    ring_nf <;> first | rfl | exact hU.apply 0 2 | exact hU.apply 1 3 | exact hU.apply 2 3

/-- The projected pencil is the even part of the full pencil plus the Gram
penalty of the deleted storage entries. -/
theorem projected_pencil_eq {U : Mat4} (hU : U.IsSymm) (a b W ρ ω : ℝ) :
    let P := storage (ofStorage U a b W ρ)
    let F := pencil U a b ω (4 / 3)
    pencil P a b ω (4 / 3) = (1 / 2 : ℝ) • (F + conjugate F) +
      (15 / 4 : ℝ) • ((U - P) * lowerProjector * (U - P)ᵀ) := by
  let Q := U - (6 / 5 : ℝ) • (1 : Mat4)
  have hE : U - storage (ofStorage U a b W ρ) = (1 / 2 : ℝ) • (Q - (-conjugate Q)) := by
    rw [← sub_sub_sub_cancel_right U (storage (ofStorage U a b W ρ)) ((6 / 5 : ℝ) • 1),
      ← oddPart_eq U hU a b W ρ]
    simp only [oddPart, Q]
    module
  dsimp only
  rw [hE, ← centeredPencil_eq (storage _), ← oddPart_eq U hU a b W ρ]
  change centeredPencil ((1 / 2 : ℝ) • (Q - conjugate Q)) a b ω = _
  rw [sub_eq_add_neg, centeredPencil_midpoint]
  simp only [centeredPencil_conjugate, Q, centeredPencil_eq, transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul]
  module

/-- The same four-entry projection works at every feasible endpoint. -/
theorem projected_pencil_posSemidef {U : Mat4} {a b W ρ ω : ℝ} (hU : U.IsSymm)
    (h : (pencil U a b ω (4 / 3)).PosSemidef) :
    (pencil (storage (ofStorage U a b W ρ)) a b ω (4 / 3)).PosSemidef := by
  rw [projected_pencil_eq hU]
  have hpen := (lowerProjector_posSemidef.mul_mul_conjTranspose_same
    (U - storage (ofStorage U a b W ρ))).smul (show 0 ≤ (15 / 4 : ℝ) by norm_num)
  rw [conjTranspose_eq_transpose_of_trivial] at hpen
  exact ((h.add (conjugate_posSemidef h)).smul (by norm_num)).add hpen

/-- The four diagonals and both separate determinants are necessary at each
endpoint, even when a pivot vanishes. -/
theorem projected_blocks {U : Mat4} {a b W ρ r : ℝ} (hU : U.IsSymm) (hW : 0 < W)
    (h : (pencil U a b (r * W) (4 / 3)).PosSemidef) :
    let p := ofStorage U a b W ρ
    p.DiagonalFeasible r ∧ 0 ≤ p.det14 r ∧ 0 ≤ p.det23 r := by
  let p := ofStorage U a b W ρ
  have hWa : p.A / p.W = a := by
    change W * a / W = a
    field_simp
  have hWb : p.B / p.W = b := by
    change W * b / W = b
    field_simp
  have hp := projected_pencil_posSemidef (W := W) (ρ := ρ) hU h
  change (pencil (storage p) a b (r * p.W) (4 / 3)).PosSemidef at hp
  rw [← hWa, ← hWb, terminal_pencil_eq_blocks p (show p.W ≠ 0 from hW.ne')] at hp
  have h₁ := hp.diag_nonneg (i := 0)
  have h₂ := hp.diag_nonneg (i := 1)
  have h₃ := hp.diag_nonneg (i := 2)
  have h₄ := hp.diag_nonneg (i := 3)
  have h₁₄ := (hp.submatrix (![0, 3] : Fin 2 → Fin 4)).det_nonneg
  have h₂₃ := (hp.submatrix (![1, 2] : Fin 2 → Fin 4)).det_nonneg
  refine ⟨⟨h₁, h₂, h₃, h₄⟩, ?_, ?_⟩
  · simpa [ReducedPoint.det14, det_fin_two, Matrix.submatrix, cons_val_two, cons_val_three, sq] using h₁₄
  · simpa [ReducedPoint.det23, det_fin_two, Matrix.submatrix, cons_val_two, cons_val_three, sq] using h₂₃

private theorem oddPart_shift (U : Mat4) (c : ℝ) :
    oddPart (U - c • 1) = oddPart U := by
  simp only [oddPart, conjugate_sub, conjugate_smul, conjugate_one]
  module

private theorem projected_square {U : Mat4} {a b W ρ : ℝ}
    (lo : (U - (1 / 2 : ℝ) • 1).PosSemidef) (hi : ((2 : ℝ) • 1 - U).PosSemidef) :
    let Q := storage (ofStorage U a b W ρ) - (6 / 5 : ℝ) • 1
    ((9 / 16 : ℝ) • 1 - Q * Q).PosSemidef := by
  let Q := oddPart U
  have hLo : ((3 / 4 : ℝ) • 1 + Q).PosSemidef := by
    convert (lo.add (conjugate_posSemidef hi)).smul (show 0 ≤ (1 / 2 : ℝ) by norm_num) using 1
    simp only [Q, oddPart, conjugate_sub, conjugate_smul, conjugate_one]
    module
  have hHi : ((3 / 4 : ℝ) • 1 - Q).PosSemidef := by
    convert ((conjugate_posSemidef lo).add hi).smul (show 0 ≤ (1 / 2 : ℝ) by norm_num) using 1
    simp only [Q, oddPart, conjugate_sub, conjugate_smul, conjugate_one]
    module
  have hc : Commute ((3 / 4 : ℝ) • 1 - Q) ((3 / 4 : ℝ) • 1 + Q) :=
    (((Commute.refl ((3 / 4 : ℝ) • (1 : Mat4))).sub_left
      ((Commute.one_right Q).smul_right (3 / 4 : ℝ))).add_right
      (((Commute.one_left Q).smul_left (3 / 4 : ℝ)).sub_left (Commute.refl Q)))
  have hprod : ((9 / 16 : ℝ) • 1 - Q * Q) =
      ((3 / 4 : ℝ) • 1 - Q) * ((3 / 4 : ℝ) • 1 + Q) := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    module
  have hQ : ((9 / 16 : ℝ) • 1 - Q * Q).PosSemidef :=
    hprod.symm ▸ (hc.mul_nonneg hHi.nonneg hLo.nonneg).posSemidef
  have hU : U.IsSymm := by
    have hh := (isHermitian_iff_isSymm.mp lo.isHermitian).add (isSymm_one.smul (1 / 2 : ℝ))
    simpa using hh
  dsimp only
  rw [← oddPart_eq U hU, oddPart_shift]
  exact hQ

/-- The retained storage block in the parity ordering `(1,4) | (2,3)`. -/
def storageBlock (p : ReducedPoint) : Matrix (Fin 2) (Fin 2) ℝ := !![p.x, p.z; p.w, p.y]

/-- The tight necessary storage norm cutoff follows by taking a principal
submatrix of the squared, reflected storage bound. -/
theorem projected_storage_gram {U : Mat4} {a b W ρ : ℝ}
    (lo : (U - (1 / 2 : ℝ) • 1).PosSemidef) (hi : ((2 : ℝ) • 1 - U).PosSemidef) :
    let K := storageBlock (ofStorage U a b W ρ)
    ((9 / 16 : ℝ) • 1 - Kᵀ * K).PosSemidef := by
  let p := ofStorage U a b W ρ
  let Q := storage p - (6 / 5 : ℝ) • (1 : Mat4)
  let ix : Fin 2 → Fin 4 := ![1, 2]
  have hs : ((9 / 16 : ℝ) • 1 - Q * Q).PosSemidef := projected_square lo hi
  have hQ : Q = !![0, p.x, p.z, 0; p.x, 0, 0, p.w; p.z, 0, 0, p.y; 0, p.w, p.y, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, storage, Matrix.sub_apply, Matrix.smul_apply, one_apply,
        cons_val_two, cons_val_three]
  have heq : (((9 / 16 : ℝ) • 1 - Q * Q).submatrix ix ix) =
      (9 / 16 : ℝ) • 1 - (storageBlock p)ᵀ * storageBlock p := by
    rw [hQ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ix, storageBlock, Matrix.submatrix, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.mul_apply, transpose_apply, Fin.sum_univ_four, Fin.sum_univ_two,
        one_apply, cons_val_two, cons_val_three] <;> simp (config := { decide := true })
  simpa only [heq] using hs.submatrix ix

private theorem entry_bounds_of_gram {p : ReducedPoint}
    (h : ((9 / 16 : ℝ) • 1 - (storageBlock p)ᵀ * storageBlock p).PosSemidef) :
    |p.x| ≤ 3 / 4 ∧ |p.z| ≤ 3 / 4 ∧ |p.w| ≤ 3 / 4 ∧ |p.y| ≤ 3 / 4 := by
  have h0 := h.diag_nonneg (i := 0)
  have h1 := h.diag_nonneg (i := 1)
  norm_num [storageBlock, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply,
    Fin.sum_univ_two, one_apply] at h0 h1
  have abs_of_sq {v : ℝ} (hv : v ^ 2 ≤ (3 / 4 : ℝ) ^ 2) : |v| ≤ 3 / 4 := by
    simpa only [abs_of_nonneg (by norm_num : 0 ≤ (3 / 4 : ℝ))] using sq_le_sq.mp hv
  refine ⟨abs_of_sq ?_, abs_of_sq ?_, abs_of_sq ?_, abs_of_sq ?_⟩
  · nlinarith only [h0, sq_nonneg p.w]
  · nlinarith only [h1, sq_nonneg p.y]
  · nlinarith only [h0, sq_nonneg p.x]
  · nlinarith only [h1, sq_nonneg p.z]

/-- A full finite terminal point satisfies all guards used by the tail proof. -/
theorem outer_of_terminal {U : Mat4} {a b W ρ : ℝ} (h : TerminalFeasible U a b W ρ) :
    OuterFeasible (ofStorage U a b W ρ) := by
  obtain ⟨hx, hz, hw, hy⟩ := entry_bounds_of_gram
    (projected_storage_gram (a := a) (b := b) (W := W) (ρ := ρ) h.storage_lower h.storage_upper)
  obtain ⟨hdW, hw₁, hw₂⟩ := projected_blocks (ρ := ρ) (r := 1) h.symmetric h.w_pos
    (by simpa using h.pencil_w)
  obtain ⟨hdV, hv₁, hv₂⟩ := projected_blocks (ρ := ρ) (r := ρ) h.symmetric h.w_pos
    (by simpa only [mul_comm W ρ] using h.pencil_v)
  have hg := mul_pos (pow_pos h.w_pos 4)
    (sub_pos.mpr (RankOneKypCollisionAnchor.strict_rotation_gap h.symmetric h.pencil_w))
  refine ⟨h.w_pos, h.rho_lower, h.rho_upper, hx, hz, hw, hy, ?_, hdW, hdV, hw₁, hw₂, hv₁, hv₂⟩
  unfold ReducedPoint.rotationGap ofStorage
  nlinarith only [hg]

/-- The same necessary guards follow directly from an original strict witness. -/
theorem outer_of_strict {U : Mat4} {a b W ρ t m : ℝ} (h : StrictFeasible U a b W ρ t m) :
    OuterFeasible (ofStorage U a b W ρ) :=
  outer_of_terminal ⟨h.w_pos, h.rho_lower.le, h.rho_upper, h.storage_lower.posSemidef,
    h.storage_upper.posSemidef,
    pencil_terminal_of_posSemidef h.t_lower h.t_upper.le h.pencil_w_posSemidef,
    pencil_terminal_of_posSemidef h.t_lower h.t_upper.le h.pencil_v_posSemidef⟩

end
end Mhd.RankOneKypOuterProjection
