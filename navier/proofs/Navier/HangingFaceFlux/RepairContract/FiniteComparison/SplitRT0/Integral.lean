import Navier.HangingFaceFlux.RepairContract.FiniteComparison.SplitRT0.Moments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The rational coefficient rule used in the matrix assembly integrates the actual
one-dimensional reference polynomials. -/

open MeasureTheory

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.SplitRT0

noncomputable section

def polynomialValue {m : ℕ} (p : Fin m → ℚ) (x : ℝ) : ℝ :=
  ∑ i, (p i : ℝ) * x ^ i.val

theorem polynomialProductMoment_eq_integral {m n : ℕ} (p : Fin m → ℚ) (q : Fin n → ℚ) :
    (polynomialProductMoment p q : ℝ) =
      ∫ x in (0 : ℝ)..1, polynomialValue p x * polynomialValue q x := by
  let term (i : Fin m) (j : Fin n) (x : ℝ) :=
    ((p i : ℝ) * (q j : ℝ)) * x ^ (i.val + j.val)
  have expand (x : ℝ) : polynomialValue p x * polynomialValue q x = ∑ i, ∑ j, term i j x := by
    unfold polynomialValue
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, term, pow_add]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hterm (i : Fin m) (j : Fin n) : Continuous (term i j) := by
    unfold term
    fun_prop
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ (fun j _ => hterm i j)).intervalIntegrable 0 1)]
  simp_rw [intervalIntegral.integral_finsetSum (fun j _ => (hterm _ j).intervalIntegrable 0 1),
    term, intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
    sub_zero]
  push_cast [polynomialProductMoment]
  simp only [mul_one_div]

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.SplitRT0
