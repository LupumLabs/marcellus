import Mhd.Frontiers.BoxCoercivityStarContractionFastStep
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite derivative averaging for the conducting-box tensor

At fixed values and primitive, the signed row is jointly affine in the two
tangential derivatives. Nonnegative, normalized independent samples preserve
any common bound on the sum of the absolute values of the rows.
-/

namespace Mhd.Frontiers.ConductingBoxAveraging

open scoped BigOperators
open Mhd.Frontiers.BoxCoercivityStarContractionFastStep

private theorem affineRow_average_le {ι α : Type*} [Fintype ι] [Fintype α]
    (a b : ι → ℝ) (p u : α → ℝ) (r : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hp_total : ∑ j, p j = 1)
    (hr : ∀ j, (∑ i, |a i + u j * b i|) ≤ r) :
    (∑ i, |a i + (∑ j, p j * u j) * b i|) ≤ r := by
  calc
    (∑ i, |a i + (∑ j, p j * u j) * b i|) ≤
        ∑ i, ∑ j, p j * |a i + u j * b i| := by
      apply Finset.sum_le_sum
      intro i _
      have hmean : a i + (∑ j, p j * u j) * b i =
          ∑ j, p j * (a i + u j * b i) := by
        simp_rw [mul_add, ← mul_assoc]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hp_total, one_mul]
      rw [hmean]
      calc
        |∑ j, p j * (a i + u j * b i)| ≤ ∑ j, |p j * (a i + u j * b i)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, p j * |a i + u j * b i| := by
          simp_rw [abs_mul, abs_of_nonneg (hp _)]
    _ = ∑ j, p j * (∑ i, |a i + u j * b i|) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ j, p j * r :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hr j) (hp j)
    _ = r := by rw [← Finset.sum_mul, hp_total, one_mul]

/-- Averaging each of two scalar arguments of an affine row preserves a common
entrywise ℓ¹ bound on the full product of the two sample sets. -/
theorem affineRow_independent_average_le
    {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (a b c : ι → ℝ) (p u : α → ℝ) (q v : β → ℝ) (r : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hp_total : ∑ j, p j = 1)
    (hq : ∀ k, 0 ≤ q k) (hq_total : ∑ k, q k = 1)
    (hr : ∀ j k, (∑ i, |a i + u j * b i + v k * c i|) ≤ r) :
    (∑ i, |a i + (∑ j, p j * u j) * b i + (∑ k, q k * v k) * c i|) ≤ r := by
  apply affineRow_average_le (fun i => a i + (∑ j, p j * u j) * b i) c q v r hq hq_total
  intro k
  simpa only [add_right_comm (a _) _ (v k * c _)] using
    affineRow_average_le (fun i => a i + v k * c i) b p u r hp hp_total
      (fun j => by simpa only [add_right_comm (a _) _ (v k * c _)] using hr j k)

private theorem boxTensor_derivative_affine
    (sy sz x y z F wx wy wz s t : ℝ) (i : Fin 4 × Fin 3 × Fin 3) :
    boxTensor sy sz x y z F wx wy wz s t i =
      boxTensor sy sz x y z F wx wy wz 0 0 i +
      s * (boxTensor sy sz x y z F wx wy wz 1 0 i -
        boxTensor sy sz x y z F wx wy wz 0 0 i) +
      t * (boxTensor sy sz x y z F wx wy wz 0 1 i -
        boxTensor sy sz x y z F wx wy wz 0 0 i) := by
  obtain ⟨i, j, k⟩ := i
  fin_cases j <;> fin_cases k <;> simp [boxTensor, boxPsiDeriv] <;> ring

/-- The exact signed conducting-box row obeys the finite averaging bound.
The same position, value and primitive data are used for every sample. -/
theorem boxTensor_independent_derivative_average_le
    {α β : Type*} [Fintype α] [Fintype β]
    (sy sz x y z F wx wy wz : ℝ)
    (p u : α → ℝ) (q v : β → ℝ) (r : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hp_total : ∑ j, p j = 1)
    (hq : ∀ k, 0 ≤ q k) (hq_total : ∑ k, q k = 1)
    (hr : ∀ j k, (∑ i, |boxTensor sy sz x y z F wx wy wz (u j) (v k) i|) ≤ r) :
    (∑ i, |boxTensor sy sz x y z F wx wy wz (∑ j, p j * u j) (∑ k, q k * v k) i|) ≤ r := by
  let a := boxTensor sy sz x y z F wx wy wz 0 0
  let b i := boxTensor sy sz x y z F wx wy wz 1 0 i - a i
  let c i := boxTensor sy sz x y z F wx wy wz 0 1 i - a i
  have hrow (s t : ℝ) (i : Fin 4 × Fin 3 × Fin 3) :
      boxTensor sy sz x y z F wx wy wz s t i = a i + s * b i + t * c i :=
    boxTensor_derivative_affine sy sz x y z F wx wy wz s t i
  have hsamples (j : α) (k : β) : (∑ i, |a i + u j * b i + v k * c i|) ≤ r := by
    simpa only [hrow (u j) (v k)] using hr j k
  simp_rw [hrow (∑ j, p j * u j) (∑ k, q k * v k)]
  exact affineRow_independent_average_le a b c p u q v r hp hp_total hq hq_total hsamples

/-- One entry at fixed pointwise values and primitive changes at an exact rate
with the common derivative. This tests dependence on derivative data at the row
level, even when all three coordinates have the same mask data. -/
theorem boxTensor_entry_same_values_derivative (s : ℝ) :
    boxTensor 1 1 (1 / 4) (1 / 4) (1 / 4) (1 / 8) 1 1 1 s s (1, 1, 1) =
      -(7 / 8) + (57 / 64) * s := by
  norm_num [boxTensor, boxPhi, boxPhiDeriv, boxPsi, boxPsiDeriv]
  ring

/-- The fixed pointwise values and primitive alone give no bound on the signed
row norm over its possible common scalar derivative data. -/
theorem boxTensor_fixed_values_unbounded (r : ℝ) :
    ∃ s : ℝ, r <
      ∑ i, |boxTensor 1 1 (1 / 4) (1 / 4) (1 / 4) (1 / 8) 1 1 1 s s i| := by
  let s : ℝ := (64 / 57) * (r + 2)
  refine ⟨s, lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i =>
    |boxTensor 1 1 (1 / 4) (1 / 4) (1 / 4) (1 / 8) 1 1 1 s s i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ (1, 1, 1)))⟩
  rw [boxTensor_entry_same_values_derivative]
  apply lt_of_lt_of_le _ (le_abs_self _)
  dsimp [s]
  linarith

end Mhd.Frontiers.ConductingBoxAveraging
