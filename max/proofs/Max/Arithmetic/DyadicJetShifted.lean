import Max.Arithmetic.DyadicJetNumerator

/-! The degree-`k` coefficient after reducing the order of the factor at nine by two.
The order at ten stays `k + 3`. -/

namespace Max.Arithmetic.DyadicJetEndpoint

set_option autoImplicit false

def shiftedTerm (k r : ℕ) : ℕ :=
  mixedTerm k (k + 2) k r

def shifted (k : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (k + 1), shiftedTerm k r

theorem shifted_pos (k : ℕ) : 0 < shifted k :=
  Finset.sum_pos (fun r _ => mixedTerm_pos k (k + 2) k r)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

theorem shifted_valuation (k : ℕ) (hk : 0 < k) (he : k % 2 = 0) :
    padicValNat 2 (shifted k) = (Nat.digits 2 k).sum + 2 := by
  by_cases h : k = 2
  · subst k
    apply valuation_eq <;> decide
  have hd := diagonal_valuation k (k + 2) (by omega)
  rw [show (k + 2 + 1) % 2 = 1 by omega, mul_one] at hd
  exact hd

end Max.Arithmetic.DyadicJetEndpoint
