import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Max.Arithmetic.PadicInterpolationDeterminant

/-! Exact obstructions to shortcuts in the perturbed interpolation determinant argument. -/

namespace Max.Hypotheses.Diophantine.PerturbedInterpolationDeterminant

set_option autoImplicit false

/-- Even an identically vanishing full determinant cannot replace partial-minor control.
Here the entrywise perturbation meets the nominal cutoff for degrees `0, 1, 2`. -/
theorem full_determinant_cannot_replace_minor_bounds :
    let A : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
    let E : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 0, 0, 0; 0, 0, 4]
    (2 ^ 3 : ℤ) ∣ A.det ∧ (∀ i j, (2 ^ 2 : ℤ) ∣ E i j) ∧
      ¬ (2 ^ 3 : ℤ) ∣ (A + E).det := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    decide
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [Matrix.det_fin_three]
    decide

/-- The monomial rows `1, Y, Y²` at `Y = 9^x` for `x = 0, 1, 2` give
degrees `0, 1, 2` and depth 3. An error of depth 5 loses divisibility by
`2^9`, so in this case the cutoff of 6 cannot be lowered by even one. -/
theorem sub_cutoff_error_for_monomial_interpolation :
    let A : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 1; 1, 9, 81; 1, 81, 6561]
    let E : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 0, 0, 0; 0, 0, 32]
    (2 ^ 9 : ℤ) ∣ A.det ∧ (∀ i j, (2 ^ 5 : ℤ) ∣ E i j) ∧
      (2 ^ 8 : ℤ) ∣ (A + E).det ∧ ¬ (2 ^ 9 : ℤ) ∣ (A + E).det := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    decide
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [Matrix.det_fin_three]
    decide
  · rw [Matrix.det_fin_three]
    decide

/-- At depth six the same interpolation family can attain the predicted depth nine.
The stronger depth of the unperturbed determinant need not survive. -/
theorem cutoff_gives_exact_depth_for_monomial_interpolation :
    let A : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 1; 1, 9, 81; 1, 81, 6561]
    let E : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 0, 0, 0; 0, 0, 64]
    (∀ i j, (2 ^ 6 : ℤ) ∣ E i j) ∧
      (2 ^ 10 : ℤ) ∣ A.det ∧ (2 ^ 9 : ℤ) ∣ (A + E).det ∧ ¬ (2 ^ 10 : ℤ) ∣ (A + E).det := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [Matrix.det_fin_three]
    decide
  · rw [Matrix.det_fin_three]
    decide
  · rw [Matrix.det_fin_three]
    decide

/-- Taking a cube root at the prime 3 can lose depth, even for principal units. -/
theorem nonunit_pivot_loses_precision :
    (3 : ℤ) ∣ (4 - 1) ∧ (3 ^ 2 : ℤ) ∣ (4 ^ 3 - 1) ∧
      ¬ (3 ^ 2 : ℤ) ∣ (4 - 1) := by
  norm_num

/-- Determinant one over the fraction field does not make a change of basis integral. -/
theorem determinant_one_cannot_preserve_perturbation_depth :
    let changeOfBasis : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 3, 0; 0, 3]
    let E : Matrix (Fin 2) (Fin 2) ℚ := !![9, 0; 0, 0]
    changeOfBasis.det = 1 ∧ (changeOfBasis * E) 0 0 = 3 ∧ ¬ (9 : ℤ) ∣ 3 := by
  dsimp only
  norm_num [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- Hermite columns can collide if the characteristic identifies integer nodes. -/
theorem confluent_rank_drops_at_characteristic_two :
    ¬ LinearIndependent (ZMod 2)
      (fun c : Fin 3 => Max.Arithmetic.InterpolationJetRank.hermiteColumn
        (F := ZMod 2) 1 3 c.val) := by
  intro hind
  have he :
      Max.Arithmetic.InterpolationJetRank.hermiteColumn (F := ZMod 2) 1 3 1 =
        Max.Arithmetic.InterpolationJetRank.hermiteColumn (F := ZMod 2) 1 3 2 := by
    funext r
    obtain ⟨b, a⟩ := r
    fin_cases b
    fin_cases a <;>
      norm_num [Max.Arithmetic.InterpolationJetRank.hermiteColumn, Polynomial.taylor_coeff_zero]
    rw [← Polynomial.C_1, Polynomial.coeff_X_add_C_pow]
    norm_num
  exact (by decide : (1 : Fin 3) ≠ 2) (hind.injective he)

/-- Computing an integer binomial coefficient at the output precision loses a bit.
The difference has exactly depth two, although the inputs agree to depth three. -/
theorem binomial_coordinate_precision_can_lose_a_bit :
    (8 : ℕ) ∣ (8 - 0) ∧ 4 ∣ (Nat.choose 8 2 - Nat.choose 0 2) ∧
      ¬ 8 ∣ (Nat.choose 8 2 - Nat.choose 0 2) := by
  decide

/-- Repeated weights belong to different transverse blocks and must both count. -/
theorem repeated_jet_degrees_contribute_to_rank_and_cutoff :
    Max.Arithmetic.InterpolationJetRank.rankCount 2 2 1 = 1 ∧
      Max.Arithmetic.InterpolationJetRank.rankCount 2 2 2 = 3 ∧
      Max.Arithmetic.InterpolationJetRank.rankCount 2 2 3 = 5 ∧
      Max.Arithmetic.InterpolationDegreeWeight.weight
        (Max.Arithmetic.InterpolationJetRank.rankCount 2 2) 3 6 = 9 := by
  decide

open scoped Padic in
open Max.Arithmetic.PadicInterpolationDeterminant Max.Arithmetic.InterpolationJetRank in
open Max.Arithmetic.InterpolationDegreeWeight Max.Arithmetic.PerturbedBinomialInterpolation in
theorem interpolation_depth_three_at_cutoff
    [Fact (Nat.Prime 2)] (E : Matrix (Fin 3) (Fin 3) ℤ_[2])
    (hE : ∀ i j, (2 : ℤ_[2]) ^ 6 ∣ E i j) :
    (2 : ℤ_[2]) ^ 9 ∣ (Matrix.of fun i j => (9 : ℤ_[2]) ^ (i.val * j.val) + E i j).det := by
  let rows (i : Fin 3) : Row 1 3 := ⟨0, 0, i⟩
  have h := pow_dvd_padic_det 1 3 (s := 3) (by decide) 1 0 rows
    (fun j => (j.val : ℤ_[2])) (fun _ => 0) E hE
  have hdeg : weight (rankCount 1 3) (1 * 3 - 1) (Fintype.card (Fin 3)) -
      ∑ i, rowDegree (rows i) = 3 := by decide
  rw [hdeg] at h
  have hdet : (Matrix.of fun (i j : Fin 3) =>
        ((0 : ℤ_[2]) ^ (rows i).1.val * (j.val : ℤ_[2]) ^ (rows i).2.1.val) *
        (principalPower (s := 3) (by decide) 1 ((i.val : ℤ_[2]) * (j.val : ℤ_[2])) *
          principalPower (s := 3) (by decide) 0 ((i.val : ℤ_[2]) * 0)) + E i j) =
      Matrix.of (fun i j => (9 : ℤ_[2]) ^ (i.val * j.val) + E i j) := by
    ext1 i j
    simp only [Matrix.of_apply, rows, Fin.val_zero, pow_zero, one_mul, mul_zero]
    rw [← Nat.cast_mul, principalPower_natCast]
    rw [show (0 : ℤ_[2]) = ((0 : ℕ) : ℤ_[2]) by rfl, principalPower_natCast]
    norm_num
  exact hdet ▸ h

end Max.Hypotheses.Diophantine.PerturbedInterpolationDeterminant
