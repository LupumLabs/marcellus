import Max.Heat.BranchHeatProjection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-! A rational certificate for a mixed-strict linear refutation. -/

namespace Max.FrozenPatchLinearRefutation

open BranchHeatProjection (Endpoints)
open scoped BigOperators

set_option autoImplicit false

structure Row (n : ℕ) where
  coefficients : Fin n → ℚ
  upper : ℚ
  tag : Endpoints

variable {n k : ℕ}

noncomputable def Row.eval (row : Row n) (x : Fin n → ℝ) : ℝ :=
  ∑ j, (row.coefficients j : ℝ) * x j

def combinedUpper (rows : Fin k → Row n) (multipliers : Fin k → ℚ) : ℚ :=
  ∑ i, multipliers i * (rows i).upper

/-- Equalities can enter as two closed rows. A zero combined upper value
requires a strictly positive multiplier on an open row. -/
def check (rows : Fin k → Row n) (multipliers : Fin k → ℚ) : Bool :=
  decide ((∀ i, 0 ≤ multipliers i) ∧
    (∀ j, (∑ i, multipliers i * (rows i).coefficients j) = 0) ∧
    (combinedUpper rows multipliers < 0 ∨
      combinedUpper rows multipliers = 0 ∧
        ∃ i, 0 < multipliers i ∧ (rows i).tag = .openInterval))

/-- An exact rational refutation also excludes real assignments. -/
theorem check_refutes (rows : Fin k → Row n) (multipliers : Fin k → ℚ)
    (accepted : check rows multipliers = true) :
    ¬ ∃ x : Fin n → ℝ, ∀ i, (rows i).tag.allows ((rows i).eval x) (rows i).upper := by
  obtain ⟨nonnegative, cancels, closes⟩ := of_decide_eq_true accepted
  rintro ⟨x, allowed⟩
  let slack (i : Fin k) : ℝ := (multipliers i : ℝ) * ((rows i).upper - (rows i).eval x)
  have nonneg (i : Fin k) : 0 ≤ slack i :=
    mul_nonneg (by exact_mod_cast nonnegative i) (sub_nonneg.mpr (Endpoints.allows_le (allowed i)))
  have weightedRows : ∑ i, (multipliers i : ℝ) * (rows i).eval x = 0 := by
    simp only [Row.eval, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have balance : ∑ i, (multipliers i : ℝ) * (rows i).coefficients j = 0 := by
      have eqn := congrArg (fun q : ℚ => (q : ℝ)) (cancels j)
      simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero] using eqn
    rw [← Finset.sum_mul, balance, zero_mul]
  have total : ∑ i, slack i = (combinedUpper rows multipliers : ℝ) := by
    simp only [slack, mul_sub, Finset.sum_sub_distrib, weightedRows, sub_zero, combinedUpper,
      Rat.cast_sum, Rat.cast_mul]
  rcases closes with negative | ⟨eqn, i, positive, strict⟩
  · exact (not_lt_of_ge (total ▸ Finset.sum_nonneg (fun i _ => nonneg i))) (by exact_mod_cast negative)
  · have sumZero : ∑ i, slack i = 0 := by exact total.trans (by exact_mod_cast eqn)
    have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nonneg i)).mp sumZero
    have allowedStrict := allowed i
    rw [strict, Endpoints.allows] at allowedStrict
    have pos : 0 < slack i := mul_pos (by exact_mod_cast positive) (sub_pos.mpr allowedStrict)
    exact pos.ne' (zero i (Finset.mem_univ i))

section Controls

private def zeroRows (tag : Endpoints) : Fin 2 → Row 1 :=
  fun i => if i = 0 then ⟨fun _ => -1, 0, .closed⟩ else ⟨fun _ => 1, 0, tag⟩

/-- The weak relaxation admits zero. The strict row makes zero infeasible
at the same combined upper value. -/
theorem zero_margin_strict : check (zeroRows .openInterval) (fun _ => 1) = true ∧
    check (zeroRows .closed) (fun _ => 1) = false := by decide +kernel

theorem closed_zero_fit : ∃ x : Fin 1 → ℝ, ∀ i,
    (zeroRows .closed i).tag.allows ((zeroRows .closed i).eval x) (zeroRows .closed i).upper := by
  refine ⟨fun _ => 0, fun i => ?_⟩
  by_cases first : i = 0 <;> simp [zeroRows, first, Row.eval, Endpoints.allows]

theorem zero_multipliers_rejected : check (zeroRows .openInterval) (fun _ => 0) = false := by
  decide +kernel

end Controls

end Max.FrozenPatchLinearRefutation

/-- info: 'Max.FrozenPatchLinearRefutation.check_refutes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchLinearRefutation.check_refutes

/-- info: 'Max.FrozenPatchLinearRefutation.zero_margin_strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchLinearRefutation.zero_margin_strict
