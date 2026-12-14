import Max.Remeshing.RemeshingWriteHalo
import Max.Remeshing.RemeshingWhitneyControls
import Mathlib.LinearAlgebra.Matrix.Block

/-! Matrix certificates used by the finite Whitney write-halo controls. -/

namespace Max.WhitneyWriteHaloControlsMatrix

open Matrix
open RemeshingWhitneyControls (Mat pullback realMat realVec squaredEnergy squaredEnergy_pullback)

set_option autoImplicit false

theorem realMat_sub {m n : ℕ} (A B : Mat m n) :
    realMat (A - B) = realMat A - realMat B := by
  ext i j
  exact Rat.cast_sub _ _

theorem realMat_transpose {m n : ℕ} (A : Mat m n) : realMat Aᵀ = (realMat A)ᵀ := rfl

theorem realMat_pullback {m n : ℕ} (A : Mat m n) (H : Mat m m) :
    realMat (pullback A H) = pullback (realMat A) (realMat H) := by
  simp only [pullback, RemeshingWhitneyControls.realMat_mul]
  rfl

theorem realMat_diagonal {n : ℕ} (d : Fin n → ℚ) :
    realMat (diagonal d) = diagonal (realVec d) := by
  ext i j
  by_cases h : i = j <;> simp [realMat, realVec, h]

theorem energy_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    squaredEnergy (A - B) x = squaredEnergy A x - squaredEnergy B x := by
  simp only [squaredEnergy, sub_mulVec, dotProduct_sub]

/-- A finite weighted triangular factor gives a positive definite physical metric. -/
theorem realPosDef_of_unit_upper_factor {n : ℕ} {H U : Mat n n} {d : Fin n → ℚ}
    (factor : H = pullback U (diagonal d))
    (lower : ∀ i j, j < i → U i j = 0) (diag : ∀ i, U i i = 1) (positive : ∀ i, 0 < d i) :
    (realMat H).PosDef := by
  have hUpper : (realMat U).BlockTriangular id := by
    intro i j hij
    simp [realMat, lower i j hij]
  have hDet : (realMat U).det = 1 := by
    rw [det_of_upperTriangular hUpper]
    simp [realMat, diag]
  have hUnit : IsUnit (realMat U) := (isUnit_iff_isUnit_det _).2 (by simp [hDet])
  have hD : (diagonal (realVec d)).PosDef :=
    PosDef.diagonal fun i => by simpa [realVec] using positive i
  have hPull := hD.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 hUnit)
  rw [factor, realMat_pullback, realMat_diagonal]
  simpa only [pullback, conjTranspose_eq_transpose_of_trivial] using hPull

theorem copy_real_row {m n : ℕ} {A : Mat m n} {i : Fin m} {j : Fin n}
    (row : ∀ k, A i k = if k = j then 1 else 0) (x : Fin n → ℝ) :
    (realMat A *ᵥ x) i = x j := by
  simp [Matrix.mulVec, dotProduct, realMat, row, apply_ite, ite_mul]

/-- A difference factoring through a detail metric reduces to its two detail coordinates. -/
theorem factor_energy_defect {m n k : ℕ} {Mf : Mat n n} {Mc : Mat m m}
    {P : Mat m n} {F : Mat k n} {S : Mat k k}
    (factor : Mf - pullback P Mc = pullback F S) (x : Fin n → ℝ) :
    squaredEnergy (realMat Mf) x - squaredEnergy (realMat Mc) (realMat P *ᵥ x) =
      squaredEnergy (realMat S) (realMat F *ᵥ x) := by
  simpa only [realMat_pullback, realMat_sub, energy_sub, squaredEnergy_pullback] using
    congrArg (fun H => squaredEnergy (realMat H) x) factor

end Max.WhitneyWriteHaloControlsMatrix
