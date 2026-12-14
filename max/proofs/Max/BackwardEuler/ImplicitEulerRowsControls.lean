import Max.BackwardEuler.ImplicitEulerRows
import Max.BackwardEuler.ImplicitEulerRowsBounds
import Max.BackwardEuler.ImplicitEulerRowsSupport

/-! # Exact zero-duration and near-one coefficient controls -/

namespace Max.ImplicitEulerRows.Controls

set_option autoImplicit false

open Matrix
open scoped Matrix

private def asymmetric (a b : ℕ) (hab : a < b) : Input (Fin 2) where
  mass := !![1, 1; 1, 2]
  den := ![2, 3]
  den_pos := by decide +kernel
  mass_sum := by decide +kernel
  a := a
  b := b
  damping_lt := hab

/-- With zero implicit duration the input forward weights leave the identity row. -/
theorem zero_duration :
    (asymmetric 0 1 (by decide)).coefficients = (1 : Matrix (Fin 2) (Fin 2) ℚ) :=
  (asymmetric 0 1 (by decide)).coefficients_of_zero rfl

private def nearOne : Input (Fin 2) := asymmetric 4294967295 4294967296 (by decide)

private def nearOneNumerators : Matrix (Fin 2) (Fin 2) ℤ :=
  !![8589934596, 12884901885; 8589934590, 12884901891]

private theorem near_one_residual :
    nearOne.integerSystem * nearOneNumerators = (21474836481 : ℤ) • nearOne.integerRhs := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- This is the native fixture with forward duration 1 and implicit duration
`2^32 - 1`. Its two different row denominators distinguish the solve order. -/
theorem near_one_rows :
    nearOne.coefficients = fun i j => (nearOneNumerators i j : ℚ) / 21474836481 := by
  ext i j
  exact nearOne.coefficients_of_integer_residual 21474836481 (by decide)
    nearOneNumerators near_one_residual i j

theorem near_one_common_denominator : nearOne.denominator = 21474836481 := by
  decide +kernel

private def swapInput : Input (Fin 2) where
  mass := !![0, 1; 1, 0]
  den := ![1, 1]
  den_pos := by decide +kernel
  mass_sum := by decide +kernel
  a := 1
  b := 2
  damping_lt := by decide

/-- A forward row with just one edge can give positive implicit weights at
every index. -/
theorem swap_produces_dense_rows (i j : Fin 2) : 0 < swapInput.coefficients i j := by
  apply (positive_iff_reaches (by decide +kernel : 0 < swapInput.gamma) swapInput.gamma_lt_one
    swapInput.weight_stochastic (fun _ _ => nonneg_of_mem_rowStochastic swapInput.coefficients_stochastic)
    swapInput.coefficients_right i j).mpr
  by_cases h : i = j
  · subst j
    exact .refl
  · apply Relation.ReflTransGen.single
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide +kernel

/-- info: 'Max.ImplicitEulerRows.Controls.near_one_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms near_one_rows

end Max.ImplicitEulerRows.Controls
