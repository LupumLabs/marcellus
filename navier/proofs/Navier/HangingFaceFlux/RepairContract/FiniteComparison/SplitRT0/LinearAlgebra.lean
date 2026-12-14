import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Gram
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.SplitRT0.Arithmetic
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The rational replay transfers to real quadratic forms. It gives the dimension and the
weighted complement of the coupling kernel in coefficient space. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.SplitRT0

noncomputable section

/-- Entrywise cast of a checked rational matrix into the ambient real scalar field. -/
def realMatrix {m n : Type*} (A : Matrix m n ℚ) : Matrix m n ℝ :=
  A.map (Rat.castHom ℝ)

theorem realMatrix_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℚ) (B : Matrix n p ℚ) :
    realMatrix (A * B) = realMatrix A * realMatrix B :=
  Matrix.map_mul

theorem realMatrix_add {m n : Type*} (A B : Matrix m n ℚ) :
    realMatrix (A + B) = realMatrix A + realMatrix B := by
  ext i j
  exact Rat.cast_add _ _

theorem realMatrix_sub {m n : Type*} (A B : Matrix m n ℚ) :
    realMatrix (A - B) = realMatrix A - realMatrix B := by
  ext i j
  exact Rat.cast_sub _ _

theorem realMatrix_transpose {m n : Type*} (A : Matrix m n ℚ) :
    realMatrix Aᵀ = (realMatrix A)ᵀ := rfl

theorem realMatrix_smul {m n : Type*} (c : ℚ) (A : Matrix m n ℚ) :
    realMatrix (c • A) = (c : ℝ) • realMatrix A := by
  ext i j
  exact Rat.cast_mul _ _

theorem realMatrix_diagonal {n : Type*} [DecidableEq n] (v : n → ℚ) :
    realMatrix (Matrix.diagonal v) = Matrix.diagonal (fun i => (v i : ℝ)) := by
  ext i j
  by_cases h : i = j <;> simp [realMatrix, Matrix.diagonal, h]

/-- The weighted mass of residual coordinates. -/
def quotientMass : Matrix (Fin 15) (Fin 15) ℝ :=
  (realMatrix R)ᵀ * realMatrix G * realMatrix R

/-- The projected test Gram matrix from the checked solve. -/
def projectedGram : Matrix (Fin 15) (Fin 15) ℝ :=
  (realMatrix B * realMatrix R)ᵀ * realMatrix Y

def zReal (i : Fin 16) : ℝ := z i

theorem kernel_vector_ne_zero : zReal ≠ 0 := by
  intro h
  have he := congrFun h 0
  norm_num [zReal, z] at he

theorem normal_equation_real :
    realMatrix S * realMatrix Y = realMatrix B * realMatrix R := by
  simpa only [realMatrix_mul] using congrArg realMatrix normal_equation

theorem comparison_psd : (projectedGram - (1 / 2 : ℝ) • quotientMass).PosSemidef := by
  have h := congrArg realMatrix comparison_factor
  simp only [realMatrix_sub, realMatrix_smul, realMatrix_mul, realMatrix_diagonal,
    realMatrix_transpose, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  unfold projectedGram quotientMass
  rw [h]
  exact posSemidef_of_diagonal_factor (realMatrix F) _ fun i =>
    (Rat.cast_pos.mpr (pivots_positive i)).le

theorem coupling_kernel_vector_real : realMatrix B *ᵥ zReal = 0 := by
  funext i
  have hh := (Rat.castHom ℝ).map_mulVec B z i
  rw [coupling_kernel_vector, Pi.zero_apply, map_zero] at hh
  exact hh.symm

theorem mass_posDef : (realMatrix G).PosDef := by
  rw [G, realMatrix_diagonal]
  refine Matrix.PosDef.diagonal fun i => Rat.cast_pos.mpr ?_
  unfold massDiagonal
  split <;> norm_num

private theorem zero_row (j : Fin 15) :
    realMatrix R 0 j = 4 * (massDiagonal j.succ : ℝ) * zReal j.succ := by
  change ((4 * massDiagonal j.succ * z j.succ : ℚ) : ℝ) = _
  push_cast
  rfl

private theorem successor_row (y : Fin 15 → ℝ) (i : Fin 15) :
    (realMatrix R *ᵥ y) i.succ = y i := by
  have h (j : Fin 15) : realMatrix R i.succ j = if i = j then (1 : ℝ) else 0 := by
    change ((if i = j then (1 : ℚ) else 0 : ℚ) : ℝ) = _
    split <;> norm_num
  simp [Matrix.mulVec, dotProduct, h]

theorem residual_coordinates_injective : Function.Injective (realMatrix R).mulVec := by
  intro y u h
  funext i
  simpa only [successor_row] using congrFun h i.succ

theorem quotient_mass_posDef : quotientMass.PosDef := by
  have h : (realMatrix R)ᴴ = (realMatrix R)ᵀ := by ext i j; simp
  simpa only [quotientMass, h] using
    mass_posDef.conjTranspose_mul_mul_same residual_coordinates_injective

/-- The columns of `R` cover every coefficient vector perpendicular to `z` in the mass norm. -/
theorem residual_coordinates {u : Fin 16 → ℝ} (hu : u ⬝ᵥ (realMatrix G *ᵥ zReal) = 0) :
    ∃ y, realMatrix R *ᵥ y = u := by
  refine ⟨fun j => u j.succ, funext fun i => ?_⟩
  refine Fin.cases ?_ (successor_row _) i
  simp only [G, realMatrix_diagonal, dotProduct, Matrix.mulVec_diagonal] at hu
  rw [Fin.sum_univ_succ] at hu
  have hm : (massDiagonal 0 : ℝ) = 1 / 4 := by norm_num [massDiagonal]
  have hz : zReal 0 = -1 := by norm_num [zReal, z]
  rw [hm, hz] at hu
  calc
    (realMatrix R *ᵥ fun j => u j.succ) 0 =
        4 * ∑ j : Fin 15, u j.succ * ((massDiagonal j.succ : ℝ) * zReal j.succ) := by
      simp only [Matrix.mulVec, dotProduct, zero_row, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = u 0 := by linarith only [hu]

/-- The coupling kernel is exactly the line through the checked RT₀ direction. -/
theorem coupling_kernel_iff (u : Fin 16 → ℝ) :
    realMatrix B *ᵥ u = 0 ↔ ∃ t : ℝ, u = t • zReal := by
  constructor
  · intro hB
    have hden : 0 < zReal ⬝ᵥ (realMatrix G *ᵥ zReal) := by
      simpa only [star_trivial] using mass_posDef.dotProduct_mulVec_pos kernel_vector_ne_zero
    let t := (u ⬝ᵥ (realMatrix G *ᵥ zReal)) / (zReal ⬝ᵥ (realMatrix G *ᵥ zReal))
    have ho : (u - t • zReal) ⬝ᵥ (realMatrix G *ᵥ zReal) = 0 := by
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hden.ne', sub_self]
    obtain ⟨y, hy⟩ := residual_coordinates ho
    have hb : (realMatrix B * realMatrix R) *ᵥ y = 0 := by
      rw [← Matrix.mulVec_mulVec, hy, Matrix.mulVec_sub, Matrix.mulVec_smul, hB,
        coupling_kernel_vector_real, smul_zero, sub_self]
    have hyzero : y = 0 := by
      by_contra hne
      have hn := quotient_mass_posDef.dotProduct_mulVec_pos hne
      have hc := comparison_psd.dotProduct_mulVec_nonneg y
      rw [star_trivial] at hn
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, projectedGram, dotProduct_transpose_mul, hb, zero_dotProduct] at hc
      linarith only [hn, hc]
    rw [hyzero, Matrix.mulVec_zero] at hy
    exact ⟨t, sub_eq_zero.mp hy.symm⟩
  · rintro ⟨t, rfl⟩
    rw [Matrix.mulVec_smul, coupling_kernel_vector_real, smul_zero]

theorem coupling_kernel_dimension :
    Module.finrank ℝ (LinearMap.ker (realMatrix B).mulVecLin) = 1 := by
  have hk : LinearMap.ker (realMatrix B).mulVecLin = ℝ ∙ zReal := by
    ext u
    simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton, eq_comm]
      using coupling_kernel_iff u
  rw [hk]
  exact finrank_span_singleton kernel_vector_ne_zero

theorem coupling_rank : (realMatrix B).rank = 15 := by
  have h := (realMatrix B).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, coupling_kernel_dimension, Module.finrank_fin_fun] at h
  omega

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.SplitRT0
