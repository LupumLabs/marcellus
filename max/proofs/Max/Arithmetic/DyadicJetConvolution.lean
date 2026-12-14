import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!. The positive integer convolution for the reciprocal coefficients,
with order `m + 1` and coefficient index `j`. -/

namespace Max.Arithmetic.DyadicJetEndpoint

set_option autoImplicit false

/-- Let the two negative-binomial factors have independent orders `m + 1`
and `b + 1`. The carry argument only uses the first order. -/
def mixedTerm (m b j r : ℕ) : ℕ :=
  (m + (j - r)).choose (j - r) * (b + r).choose r * 10 ^ r * 9 ^ (j - r)

lemma mixedTerm_pos (m b j r : ℕ) : 0 < mixedTerm m b j r :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (Nat.le_add_left _ _))
    (Nat.choose_pos (Nat.le_add_left _ _))) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))

def summand (m j r : ℕ) : ℕ := mixedTerm m m j r

def numerator (m j : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (j + 1), summand m j r

theorem summand_pos (m j r : ℕ) : 0 < summand m j r :=
  mixedTerm_pos m m j r

theorem numerator_pos (m j : ℕ) : 0 < numerator m j :=
  Finset.sum_pos (fun r _ => summand_pos m j r) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

/-- Reverse the reciprocal coefficients, clearing the common denominator
and removing the odd row and column factors. Extend by zero at the boundary. -/
def entry (m t : ℕ) : ℤ :=
  if t ≤ m then 16 ^ t * (numerator m (m - t) : ℤ) else 0

end Max.Arithmetic.DyadicJetEndpoint
