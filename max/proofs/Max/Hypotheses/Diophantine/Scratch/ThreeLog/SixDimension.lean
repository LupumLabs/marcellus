import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixFreedom
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixUniform

/-! # Dimension-dependent valuation budgets

The four-base case is unconditional. The general induction remains open
here. The intended use of the component estimate in SixFreedom is to
count translates stabilizing a candidate zero component. A small orbit
would force collisions on all coordinate faces of dimension r+1 and
hence short relations for a descent to fewer bases. This last implication
and the arbitrary-dimensional interpolation rank remain to be proved.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixDimension

open SixMatrix SixPrimitive

set_option autoImplicit false
noncomputable section

/-- At each fixed dimension, one polynomial in the two bit heights should
work uniformly in the prime, the positive rational units and all signed
exponents yielding a nontrivial product. The number of bases is d+1. -/
def Estimate (d : ℕ) : Prop :=
  ∃ C a b : ℕ, ∀ (p : ℕ) [Fact p.Prime] (s n T : ℕ), 0 < s →
    (p = 2 → 2 ≤ s) → s ≤ 3 → 16 ≤ n → 0 < T →
    ∀ (γ : Roots d) (c : Keys d), Data p s n T γ c →
      padicValRat p (form γ c - 1) < ((C * T ^ a * n ^ b : ℕ) : ℤ)

theorem four : Estimate 3 := by
  refine ⟨2 ^ 730, 12, 70, ?_⟩
  intro p hp s n T hs even small hn ht γ c h
  exact SixUniform.valuation hs even small hn ht h

/-- Open for general d in this inquiry. -/
def All : Prop := ∀ d, Estimate d

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixDimension
