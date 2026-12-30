import Max.Hypotheses.PolyMax.Bidegree.Reduction

/-! # A reduction at a prescribed bidegree

The y block can be truncated before the quotient stabilizes. At smaller
degrees a family of representatives can have substantially fewer members.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

open Set

set_option autoImplicit false
noncomputable section

variable {α β : Type}

/-- Reduction at one degree. Only the sampled span of the representatives
matters. The same family works in every subspace containing the indicated
multiples of the equations. -/
def ReducesAt (S : Rows α β) (d : Degree) (k : ℕ) : Prop :=
  ∃ N : Finset (Form α β), N.card ≤ k ∧
    ∀ V : Submodule ℝ (Form α β), Contains V d S → (∀ f ∈ N, f ∈ V) → level α β d ≤ V

theorem ReducesAt.mono {S : Rows α β} {d : Degree} {k l : ℕ} (h : ReducesAt S d k)
    (le : k ≤ l) : ReducesAt S d l := by
  obtain ⟨N,size,cov⟩ := h
  exact ⟨N,size.trans le,cov⟩

end
end Max.Hypotheses.PolyMax.Bidegree
