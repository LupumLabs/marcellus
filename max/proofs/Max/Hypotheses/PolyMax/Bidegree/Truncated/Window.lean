import Max.Hypotheses.PolyMax.Bidegree.Truncated

/-! # Reduction with extra multiplier degrees

A multiplier of bidegree at most (4k,16k) shifts the two cutoffs by
4k and 8k. For large k the second cutoff already pays for every branch,
so the extra spatial degree needs no additional boundary allowance.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

open Set

set_option autoImplicit false

namespace Truncated

/-- Extra spatial slack needed only while the second cutoff is at most m+6. -/
def slack (m k : ℕ) : ℕ := if 16*k+11 ≤ m then 4*k else 0

/-- Dimension allowance for the relative equations with multiplier degrees. -/
def window (m k : ℕ) : ℕ :=
  cutWith (7 + slack m k) m ((m+24+16*k)/2)

theorem window_zero (m : ℕ) : window m 0 = cut m ((m+24)/2) := by
  simp only [window, slack, mul_zero, ite_self, Nat.add_zero]
  rfl

end Truncated

open Truncated

variable {α β : Type} [Fintype α] [Fintype β]

/-- Quotient reduction for arbitrary multiplier order, with no size restriction. -/
theorem window_reduces (ha : Fintype.card α = 4)
    {t : Option (Fin 3) ⊕ β → ℝ} (inj : Function.Injective t)
    (d : Option (Fin 3) ⊕ β → Degree)
    (d0 : d (.inl none) = (2,0)) (d1 : ∀ i, d (.inl (some i)) = (1,3))
    (d2 : ∀ i, d (.inr i) = (1,2)) (k : ℕ) :
    ReducesAt (range (fun i => model (α := α) (β := β) (t i) (d i)))
      (Fintype.card β + 7 + 4*k, (Fintype.card β + 24 + 16*k)/2)
      (window (Fintype.card β) k) := by
  apply truncated_reduces_slack (w := 7 + slack (Fintype.card β) k) ha inj d d0 d1 d2
  · omega
  · unfold slack
    split <;> omega
  · omega

end Max.Hypotheses.PolyMax.Bidegree
