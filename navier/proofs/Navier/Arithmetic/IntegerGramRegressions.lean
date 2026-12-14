import Navier.Arithmetic.IntegerGramReserve
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A half-grid rounding test with exact zeros

The target is diag(3, 13), rounded up on a grid of step two. Its Gram
factor has one column (1, -2). The off-diagonal entries round exactly,
but their Gram residuals are nonzero.
-/

namespace Navier.Arithmetic.IntegerGram.Regressions

set_option autoImplicit false

def matrix (i j : Fin 2) : ℤ := if i = j then (if i = 0 then 2 else 7) else 0
def factor (i : Fin 2) (_ : Fin 1) : ℤ := if i = 0 then 1 else -2
def error (i j : Fin 2) : ℤ := if i = j then 1 else 0

/-- No choice of uniform diagonal reserve compensates for charging a unit
of rounding on the exact zero in the first row. -/
theorem uniform_fails (reserve : ℤ) : reserve < charge 2 reserve 1 matrix factor 0 := by
  norm_num [charge, residual, matrix, factor, Fin.sum_univ_two]
  linarith only [neg_le_abs (3 - reserve)]

/-- With the exact zeros, the first margin is zero and the second is seven.
Both the Gram square and the second row's surplus survive in the bound. -/
theorem exact_zeros (x : Fin 2 → ℝ) :
    (x 0 - 2 * x 1) ^ 2 + 7 * x 1 ^ 2 ≤ 3 * x 0 ^ 2 + 13 * x 1 ^ 2 := by
  let A := fun i j : Fin 2 => if i = j then (if i = 0 then (3 : ℝ) else 13) else 0
  have symm (i j : Fin 2) : A i j = A j i := by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have rounding (i j : Fin 2) :
      |1 * A i j - ((2 : ℤ) : ℝ) * (matrix i j : ℝ)| ≤ (error i j : ℝ) := by
    fin_cases i <;> fin_cases j <;> norm_num [A, matrix, error]
  have bound := lower_bound factor symm rounding x
  norm_num [margin, residual, matrix, factor, error, A, Fin.sum_univ_two] at bound
  linarith only [bound]

end Navier.Arithmetic.IntegerGram.Regressions

/-- info: 'Navier.Arithmetic.IntegerGram.Regressions.uniform_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.IntegerGram.Regressions.uniform_fails

/-- info: 'Navier.Arithmetic.IntegerGram.Regressions.exact_zeros' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.IntegerGram.Regressions.exact_zeros
