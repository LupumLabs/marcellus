import Max.Hypotheses.Electrostatics.PoissonFifty
import Max.Hypotheses.Electrostatics.PoissonFiftyIntegral
import Max.Hypotheses.Electrostatics.MotzkinResidual

/-! # The top of the fifty-kernel pencil

The monomial basis is not orthonormal. Use the area matrix on the
right of the eigenvalue equation to avoid taking a matrix square root.
-/

namespace Max.Hypotheses.Electrostatics.Motzkin.PoissonFifty

open TwoShell Matrix Module MeasureTheory

set_option autoImplicit false
noncomputable section

private def rows : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![1, 1, 1, 0; 1, -1, 0, 0; 1, 1, -2, 0; 0, 0, 0, 1]
  | _ => !![5, 1, 1, 0; 0, 1, 1, 0; 0, 1, -1, 0; 0, 0, 0, 1]

private def pivots (b i : Fin 4) : ℕ :=
  ![![175,105,35,105], ![9,21,15,105], ![9,21,15,105], ![9,21,15,15]] b i

private def cert : ParityFactor := ⟨rows, pivots, 1575⟩

private theorem factor :
    areaGram = (blockDiagonal cert.changeBasis)ᵀ * diagonal (fun i : Index => cert.pivot i.2 i.1) *
      blockDiagonal cert.changeBasis := by
  apply cert.factor
  · have off : ∀ i j : Index, i.2 ≠ j.2 → areaNumerator (basis i + basis j) = 0 := by decide
    intro i j h
    simp [areaGram, area, off i j h]
  · have block : ∀ b i j : Fin 4, 15 * (areaNumerator (basis (i, b) + basis (j, b)) : ℤ) =
        ∑ k, rows b k i * pivots b k * rows b k j := by
      simp only [Fin.sum_univ_four]
      decide
    intro b i j
    simp only [cert, areaGram, of_apply, area, ← block]
    push_cast
    ring

theorem area_posDef : areaGram.PosDef := by
  have unit := cert.unit (by
    simp only [det_succ_row (n := 3) _ 3, Fin.sum_univ_four, det_fin_three]
    decide)
  have pos : ∀ i : Index, 0 < pivots i.2 i.1 := by decide
  have h : (diagonal (fun i : Index => cert.pivot i.2 i.1)).PosDef :=
    PosDef.diagonal fun i => div_pos (Nat.cast_pos.mpr (pos i)) (by norm_num [cert])
  rw [factor]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr unit))

def eigenspace (t : ℝ) := LinearMap.ker (t • areaGram - poissonGram).mulVecLin

theorem mem_eigenspace {t : ℝ} {v : Index → ℝ} :
    v ∈ eigenspace t ↔ poissonGram *ᵥ v = t • (areaGram *ᵥ v) := by
  rw [eigenspace, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, sub_eq_zero, eq_comm]

theorem top_dimension : finrank ℝ (eigenspace (1001 / 1000)) = 3 := by
  have eq : eigenspace (1001 / 1000) = LinearMap.ker gram.mulVecLin := by
    ext v
    rw [eigenspace, matrix_identity, LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply,
      mulVecLin_apply, smul_mulVec, smul_eq_zero]
    norm_num
  rw [eq]
  have h := gram.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, gram_rank, Module.finrank_pi] at h
  norm_num [Index] at h
  omega

theorem top_value :
    IsGreatest {t : ℝ | ∃ v : Index → ℝ, v ≠ 0 ∧ v ∈ eigenspace t} (1001 / 1000) := by
  constructor
  · obtain ⟨v, hv⟩ := (finrank_pos_iff_exists_ne_zero (R := ℝ)
      (M := eigenspace (1001 / 1000))).mp (by rw [top_dimension]; decide)
    exact ⟨v.val, fun h => hv (Subtype.ext h), v.property⟩
  · rintro t ⟨v, hv, he⟩
    have pos := area_posDef.dotProduct_mulVec_pos hv
    have h := congrArg (fun A : Matrix Index Index ℝ => star v ⬝ᵥ A *ᵥ v) matrix_identity
    simp only [sub_mulVec, smul_mulVec, mem_eigenspace.mp he, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at h
    apply le_of_mul_le_mul_right _ pos
    linarith only [h, gram_posSemidef.dotProduct_mulVec_nonneg v]

/-- Normalize the top residual to mass one before testing representation. -/
theorem no_outer_measure :
    ¬ ∃ μ : Measure Point, ∀ e : Exponent, e.1 + e.2.1 + e.2.2 ≤ 6 →
      Integrable (fun p => monomial p e) μ ∧
      (∫ p, monomial p e ∂μ) = 1001 * area e - 1000 * mixture e := by
  rintro ⟨μ, rep⟩
  apply square_positive_without_measure.2
  refine ⟨μ, fun e he => ⟨(rep e he).1, ?_⟩⟩
  rw [(rep e he).2]
  linarith only [residual_identity e he]

end
end Max.Hypotheses.Electrostatics.Motzkin.PoissonFifty
