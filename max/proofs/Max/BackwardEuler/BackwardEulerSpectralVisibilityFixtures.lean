import Max.BackwardEuler.BackwardEulerCoupledWindows
import Max.BackwardEuler.BackwardEulerPointwiseMixture

/-! # Rational orthogonal fixtures for three-rate spectral visibility -/

namespace Max.BackwardEulerCoupled.SpectralVisibility

open Matrix
open scoped InnerProductSpace NNReal

set_option autoImplicit false
noncomputable section

/-- Its one vanishing overlap is between the two rate-two eigenspaces. -/
def missingHighHigh : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 25 : ℝ) • !![-12, 16, 15; 9, -12, 20; 20, 15, 0]

/-- Its one vanishing overlap is between input rate one and output rate zero. -/
def missingFirstPure : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 25 : ℝ) • !![15, 16, -12; 0, 15, 20; 20, -12, 9]

theorem missingHighHigh_orthogonal : missingHighHighᴴ * missingHighHigh = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
  fin_cases i <;> fin_cases j <;>
    norm_num [missingHighHigh, Matrix.one_apply, Fin.sum_univ_three, Matrix.cons_val_two, Fin.ext_iff]

theorem missingFirstPure_orthogonal : missingFirstPureᴴ * missingFirstPure = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
  fin_cases i <;> fin_cases j <;>
    norm_num [missingFirstPure, Matrix.one_apply, Fin.sum_univ_three, Matrix.cons_val_two, Fin.ext_iff]

theorem missingHighHigh_eq_zero_iff (i j : Fin 3) : missingHighHigh i j = 0 ↔ (i, j) = (2, 2) := by
  fin_cases i <;> fin_cases j <;> norm_num [missingHighHigh, Fin.ext_iff]

theorem missingFirstPure_eq_zero_iff (i j : Fin 3) : missingFirstPure i j = 0 ↔ (i, j) = (1, 0) := by
  fin_cases i <;> fin_cases j <;> norm_num [missingFirstPure, Fin.ext_iff]

/-- The conjugate of the rate matrix `diag(0,1,2)` in the supplied basis. -/
def conjugateGenerator (U : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  U * firstGenerator * Uᴴ

theorem conjugateGenerator_psd (U : Matrix (Fin 3) (Fin 3) ℝ) :
    (conjugateGenerator U).PosSemidef :=
  firstGenerator_psd.mul_mul_conjTranspose_same U

theorem conjugateGenerator_spectrum (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᴴ * U = 1) :
    spectrum ℝ (conjugateGenerator U) = {0, 1, 2} := by
  let V : unitary (Matrix (Fin 3) (Fin 3) ℝ) := ⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU⟩
  exact (Unitary.spectrum_star_right_conjugate (R := ℝ) (a := firstGenerator) (U := V)).trans
    generator_spectra.1

private def column (U : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => U i j

private theorem columns_orthonormal (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᴴ * U = 1) :
    Orthonormal ℝ (column U) := by
  rw [orthonormal_iff_ite]
  intro i j
  have entry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hU
  simpa [column, EuclideanSpace.inner_toLp_toLp, dotProduct, Matrix.mul_apply,
    Matrix.one_apply, mul_comm] using entry

/-- The columns of the orthogonal matrix, bundled as an orthonormal basis. -/
def basisOfColumns (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᴴ * U = 1) :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (basisOfOrthonormalOfCardEqFinrank (columns_orthonormal U hU) (by simp)).toOrthonormalBasis
    (by simpa using columns_orthonormal U hU)

private theorem basisOfColumns_apply (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᴴ * U = 1) (j : Fin 3) :
    basisOfColumns U hU j = column U j := by
  simp [basisOfColumns]

/-- Rows of the overlap matrix index input eigenvectors, and columns index output eigenvectors. -/
theorem basisOfColumns_overlap (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᴴ * U = 1) (i j : Fin 3) :
    ⟪basisOfColumns U hU j, EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ = U i j := by
  rw [EuclideanSpace.inner_basisFun_real, basisOfColumns_apply]
  rfl

theorem conjugateGenerator_eigen (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᴴ * U = 1) (j : Fin 3) :
    (conjugateGenerator U).toEuclideanLin (basisOfColumns U hU j) =
      (j.val : ℝ) • basisOfColumns U hU j := by
  rw [basisOfColumns_apply]
  have intertwine : conjugateGenerator U * U = U * firstGenerator := by
    rw [conjugateGenerator, Matrix.mul_assoc _ Uᴴ, hU, Matrix.mul_one]
  apply WithLp.ofLp_injective 2
  funext i
  change (conjugateGenerator U * U) i j = (j.val : ℝ) * U i j
  rw [intertwine, firstGenerator, Matrix.mul_diagonal, mul_comm]

theorem scaled_conjugateGenerator_eigen (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᴴ * U = 1)
    (β : ℝ) (j : Fin 3) :
    (β • conjugateGenerator U).toEuclideanLin (basisOfColumns U hU j) =
      (β * (j.val : ℝ)) • basisOfColumns U hU j := by
  rw [map_smul, LinearMap.smul_apply, conjugateGenerator_eigen, smul_smul]

private theorem exp_mul_nat_eq_pow (r : ℝ) (i : ℕ) :
    Real.exp (-(r * (i : ℝ))) = Real.exp (-r) ^ i := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Scaling the second generator by `β` and its Euler step length by `β⁻¹`
preserves the Euler power targets. The exact second base uses the scaled time. -/
theorem scaled_conjugate_mixture_iff_mixed_moments {K : Type*} [Fintype K]
    (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᴴ * U = 1) {β : ℝ≥0} (hβ : 0 < β)
    (w : K → ℝ) (t : K → ℝ≥0 × ℝ≥0) :
    (∑ k, w k • exactPair firstGenerator ((β : ℝ) • conjugateGenerator U) (t k)) =
        eulerPair firstGenerator ((β : ℝ) • conjugateGenerator U) (1, β⁻¹) ↔
      ∀ i j : Fin 3, U i j ≠ 0 →
        moment w (fun k => decay (t k).1) (fun k => scaledDecay (β : ℝ) (t k).2) i.val j.val =
          unitMoment i.val * unitMoment j.val := by
  have hβ' : (β : ℝ) ≠ 0 := by exact_mod_cast hβ.ne'
  have eigen (j : Fin 3) :
      ((β : ℝ) • conjugateGenerator U).toEuclideanLin (basisOfColumns U hU j) =
        ((β * (j.val : ℝ≥0) : ℝ≥0) : ℝ) • basisOfColumns U hU j := by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast] using scaled_conjugateGenerator_eigen U hU (β : ℝ) j
  simpa only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_one, one_mul,
    ← mul_assoc, inv_mul_cancel₀ hβ', exp_mul_nat_eq_pow, unitMoment, moment, decay, scaledDecay,
    basisOfColumns_overlap] using
    mixture_iff_spectral_moments firstGenerator_psd ((conjugateGenerator_psd U).smul β.coe_nonneg)
      (EuclideanSpace.basisFun (Fin 3) ℝ) (basisOfColumns U hU)
      (fun i => (i.val : ℝ≥0)) (fun j => β * (j.val : ℝ≥0))
      (fun i => by simpa only [NNReal.coe_natCast] using firstGenerator_eigen i)
      eigen (1, β⁻¹) w t

/-- The visible mixed moments are exactly the nonzero entries of the supplied overlap. -/
theorem conjugate_mixture_iff_mixed_moments {K : Type*} [Fintype K]
    (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᴴ * U = 1) (w : K → ℝ) (t : K → ℝ≥0 × ℝ≥0) :
    (∑ k, w k • exactPair firstGenerator (conjugateGenerator U) (t k)) =
        unitEulerPair firstGenerator (conjugateGenerator U) ↔
      ∀ i j : Fin 3, U i j ≠ 0 →
        moment w (fun k => decay (t k).1) (fun k => decay (t k).2) i.val j.val =
          unitMoment i.val * unitMoment j.val := by
  simpa only [NNReal.coe_one, one_smul, inv_one, unitEulerPair, scaledDecay, decay, mul_one] using
    scaled_conjugate_mixture_iff_mixed_moments U hU (β := 1) zero_lt_one w t

theorem missingHighHigh_noncommuting : ¬ Commute firstGenerator (conjugateGenerator missingHighHigh) := by
  intro eq
  have entry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) eq.eq
  rw [firstGenerator, Matrix.diagonal_mul, Matrix.mul_diagonal] at entry
  norm_num [firstGenerator, conjugateGenerator, missingHighHigh, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.cons_val_two,
    Matrix.vecMul_diagonal, Fin.ext_iff] at entry

theorem missingFirstPure_noncommuting : ¬ Commute firstGenerator (conjugateGenerator missingFirstPure) := by
  intro eq
  have entry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) eq.eq
  rw [firstGenerator, Matrix.diagonal_mul, Matrix.mul_diagonal] at entry
  norm_num [firstGenerator, conjugateGenerator, missingFirstPure, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.cons_val_two,
    Matrix.vecMul_diagonal, Fin.ext_iff] at entry

/-- info: 'Max.BackwardEulerCoupled.SpectralVisibility.conjugate_mixture_iff_mixed_moments'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conjugate_mixture_iff_mixed_moments

end

end Max.BackwardEulerCoupled.SpectralVisibility
