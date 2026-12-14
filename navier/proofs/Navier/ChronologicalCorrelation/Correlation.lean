import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite correlation bounds after chronological transport. The weights include elapsed time. -/

namespace Navier.ChronologicalCorrelation

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

variable {α ι : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] {span : ℕ}

/-- Keep the cross terms between ages by summing the transported contributions before squaring. -/
def weightedGram (sites : Finset ι) (mass : ι → α) (contribution : ι → Fin (span + 1) → α) : α :=
  ∑ i ∈ sites, mass i * (∑ age, contribution i age) ^ 2

def weightedAbsoluteAverage (sites : Finset ι) (mass : ι → α)
    (contribution : ι → Fin (span + 1) → α) : α :=
  ∑ i ∈ sites, mass i * |(∑ age, contribution i age) / (span + 1 : ℕ)|

/-- Squared form of the positive-row bound, with no square root in exact replay. -/
theorem weightedAbsoluteAverage_sq_le (sites : Finset ι) (mass : ι → α)
    (contribution : ι → Fin (span + 1) → α) (nonnegative : ∀ i ∈ sites, 0 ≤ mass i) :
    (((span + 1 : ℕ) : α) * weightedAbsoluteAverage sites mass contribution) ^ 2 ≤
      (∑ i ∈ sites, mass i) * weightedGram sites mass contribution := by
  have denom : 0 < ((span + 1 : ℕ) : α) := Nat.cast_pos.mpr (Nat.succ_pos span)
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul sites (f := mass)
    (g := fun i => mass i * (∑ age, contribution i age) ^ 2)
    (r := fun i => mass i * |∑ age, contribution i age|) nonnegative
    (fun i hi => mul_nonneg (nonnegative i hi) (sq_nonneg _)) (fun i _ => by
      rw [mul_pow, sq_abs]
      ring_nf
      rfl)
  simp only [weightedAbsoluteAverage, abs_div, abs_of_pos denom, ← mul_div_assoc, ← Finset.sum_div,
    mul_div_cancel₀ _ denom.ne']
  exact h

theorem abs_signedAverage_le (sites : Finset ι) (row mass : ι → α)
    (contribution : ι → Fin (span + 1) → α) (dominates : ∀ i ∈ sites, |row i| ≤ mass i) :
    |∑ i ∈ sites, row i * ((∑ age, contribution i age) / (span + 1 : ℕ))| ≤
      weightedAbsoluteAverage sites mass contribution := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (dominates i hi) (abs_nonneg _)

/-- A residual average bounded by half a quantum also controls its normalized Gram cost. -/
theorem normalizedGram_le_half_absoluteAverage (sites : Finset ι) (mass : ι → α)
    (contribution : ι → Fin (span + 1) → α) (nonnegative : ∀ i ∈ sites, 0 ≤ mass i)
    (bounded : ∀ i ∈ sites, |(∑ age, contribution i age) / (span + 1 : ℕ)| ≤ 1 / 2) :
    weightedGram sites mass contribution / ((span + 1 : ℕ) : α) ^ 2 ≤
      weightedAbsoluteAverage sites mass contribution / 2 := by
  unfold weightedGram weightedAbsoluteAverage
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  let average := (∑ age, contribution i age) / ((span + 1 : ℕ) : α)
  have small : average ^ 2 ≤ |average| / 2 := calc
    _ = |average| * |average| := by rw [← sq_abs average, pow_two]
    _ ≤ |average| * (1 / 2) := mul_le_mul_of_nonneg_left (bounded i hi) (abs_nonneg average)
    _ = _ := by rw [← mul_div_assoc, mul_one]
  calc
    _ = mass i * average ^ 2 := by
      dsimp only [average]
      rw [div_pow, mul_div_assoc]
    _ ≤ mass i * (|average| / 2) := mul_le_mul_of_nonneg_left small (nonnegative i hi)
    _ = _ := by rw [mul_div_assoc]

/-- Prescribed coherent residuals can cancel on a signed row while retaining a quadratic Gram
cost. Identity transports preserve these residuals at every age. -/
theorem coherent_residuals_signed_zero_gram_quadratic (span : ℕ) :
    let sites := (Finset.univ : Finset (Fin 2))
    let row (i : Fin 2) : ℚ := if i = 0 then 15 / 256 else -(15 / 256)
    let mass (_ : Fin 2) : ℚ := 15 / 256
    let residual (_ : Fin 2) (_ : Fin (span + 1)) : ℚ := 1 / 2
    (∀ i, |row i| = mass i) ∧ (∑ i, row i) = 0 ∧ (∑ i, mass i) = 15 / 128 ∧
      (∑ i ∈ sites, row i * ((∑ age, residual i age) / (span + 1 : ℕ))) = 0 ∧
      weightedGram sites mass residual = 15 / 512 * ((span + 1 : ℕ) : ℚ) ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    split_ifs <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two, Finset.sum_const, nsmul_eq_mul]
  · simp [weightedGram, Finset.sum_const, nsmul_eq_mul]
    ring

end Navier.ChronologicalCorrelation
