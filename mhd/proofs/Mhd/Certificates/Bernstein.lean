import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Integer coefficients in the homogeneous Bernstein basis, without division
by binomial coefficients. The first argument is the weight of the low endpoint. -/

namespace Mhd.Certificates.Bernstein

variable {m n : ℕ}

abbrev Poly (n : ℕ) := Fin (n + 1) → ℤ

noncomputable def monomial (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  b ^ i.val * a ^ (n - i.val)

noncomputable def value (a b : ℝ) (p : Poly n) : ℝ :=
  ∑ i, monomial a b n i * p i

def linear (x y : ℤ) : Poly 1 := ![x, y]

theorem value_linear (a b : ℝ) (x y : ℤ) :
    value a b (linear x y) = a * x + b * y := by
  simp [value, monomial, linear, Fin.sum_univ_two]

private def index (i : Fin (m + 1)) (j : Fin (n + 1)) : Fin (m + n + 1) :=
  ⟨i.val + j.val, by omega⟩

def mul (p : Poly m) (q : Poly n) : Poly (m + n) :=
  fun k => ∑ i, ∑ j, if k = index i j then p i * q j else 0

private theorem monomial_index (a b : ℝ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    monomial a b (m+n) (index i j) = monomial a b m i * monomial a b n j := by
  unfold monomial index
  dsimp
  rw [show m + n - (i.val + j.val) = m - i.val + (n - j.val) by omega, pow_add, pow_add]
  ring

theorem value_mul (a b : ℝ) (p : Poly m) (q : Poly n) :
    value a b (mul p q) = value a b p * value a b q := by
  unfold value
  rw [Finset.sum_mul]
  simp only [mul, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [apply_ite Int.cast, Int.cast_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Int.cast_mul, monomial_index]
  ring

end Mhd.Certificates.Bernstein
