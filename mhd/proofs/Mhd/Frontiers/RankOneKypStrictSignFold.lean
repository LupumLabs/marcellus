import Mhd.Frontiers.RankOneKypStrictTangentData
import Mhd.Frontiers.RankOneKypTailBounds

/-! Diagonal sign changes preserve strict feasibility at the original margin. -/

namespace Mhd.RankOneKypStrictSignFold

open Matrix RankOneKypLowerCertificates RankOneKypTailBounds RankOneKypTraceGap
open RankOneKypRecoveryBounds RankOneKypStrictTangent RankOneKypPerspective
open RankOneKypWitness (StrictFeasible)

noncomputable section

private def sgn (v : ℝ) : ℝ := if v < 0 then -1 else 1

private theorem sgn_sq (v : ℝ) : sgn v * sgn v = 1 := by
  unfold sgn
  split <;> norm_num

private def signs (p : ReducedPoint) : Fin 4 → ℝ :=
  ![1, sgn p.A, 1, sgn p.B]

private def reflection (p : ReducedPoint) : unitary Mat4 := by
  have hs : diagonal (signs p) * diagonal (signs p) = 1 := by
    rw [diagonal_mul_diagonal, diagonal_eq_one]
    funext i
    fin_cases i <;> simp [signs, cons_val_two, cons_val_three, sgn_sq]
  exact ⟨diagonal (signs p), by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      diagonal_transpose]
    exact ⟨hs, hs⟩⟩

private def reflect (p : ReducedPoint) := Unitary.conjStarAlgAut ℝ Mat4 (reflection p)

variable (p : ReducedPoint)

private theorem reflect_eq (U : Mat4) :
    reflect p U = diagonal (signs p) * U * diagonal (signs p) := by
  change diagonal (signs p) * U * star (diagonal (signs p)) = _
  rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]

private theorem reflect_diag (d : Fin 4 → ℝ) : reflect p (diagonal d) = diagonal d := by
  have hs := map_one (reflect p)
  rw [reflect_eq, Matrix.mul_one] at hs
  rw [reflect_eq, (commute_diagonal (signs p) d).eq, Matrix.mul_assoc, hs, Matrix.mul_one]

private theorem reflect_transpose (U : Mat4) : reflect p Uᵀ = (reflect p U)ᵀ := by
  simpa only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    map_star (reflect p) U

private theorem reflect_storage : reflect p (storage p) = storage (signFold p) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflect_eq, storage, signs, signFold, diagonal_mul, mul_diagonal, -mul_eq_mul_right_iff,
      cons_val_two, cons_val_three, mul_right_comm _ (6 / 5 : ℝ), sgn_sq] <;> ring!

private theorem reflect_skew : reflect p (skew (p.A / p.W) (p.B / p.W)) =
    skew ((signFold p).A / (signFold p).W) ((signFold p).B / (signFold p).W) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflect_eq, skew, signs, signFold, diagonal_mul, mul_diagonal,
      cons_val_two, cons_val_three] <;> ring!

private theorem reflect_pencil (ω t : ℝ) :
    reflect p (pencil (storage p) (p.A / p.W) (p.B / p.W) ω t) =
      pencil (storage (signFold p)) ((signFold p).A / (signFold p).W)
        ((signFold p).B / (signFold p).W) ω t := by
  rw [pencil_restoration, pencil_restoration (storage (signFold p))]
  simp only [pencil_terminal_eq, drift, J0, terminalPenalty, restoration, lowerProjector,
    map_sub, map_add, map_smul, map_mul, map_one, reflect_diag, reflect_transpose,
    reflect_storage, reflect_skew]

private theorem reflect_posDef {U : Mat4} (h : U.PosDef) : (reflect p U).PosDef :=
  (Matrix.IsUnit.posDef_star_right_conjugate_iff
    (Unitary.isUnit_coe (U := reflection p))).mpr h

/-- Folding the signs of the two rotations preserves both strict endpoint margins. -/
theorem fold_strict {p : ReducedPoint} {t m : ℝ}
    (h : StrictFeasible (storage p) (p.A / p.W) (p.B / p.W) p.W p.ρ t m) :
    StrictFeasible (storage (signFold p)) ((signFold p).A / (signFold p).W)
      ((signFold p).B / (signFold p).W) (signFold p).W (signFold p).ρ t m := by
  refine ⟨?_, h.t_lower, h.t_upper, h.w_pos, h.rho_lower, h.rho_upper, h.margin_pos, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.IsSymm, ← reflect_storage, ← reflect_transpose, h.symmetric.eq]
  · simpa only [map_sub, map_smul, map_one, reflect_storage] using reflect_posDef p h.storage_lower
  · simpa only [map_sub, map_smul, map_one, reflect_storage] using reflect_posDef p h.storage_upper
  · simpa only [map_sub, map_smul, map_one, reflect_pencil] using! reflect_posDef p h.pencil_w
  · simpa only [map_sub, map_smul, map_one, reflect_pencil] using! reflect_posDef p h.pencil_v

end
end Mhd.RankOneKypStrictSignFold
