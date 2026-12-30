import Max.Hypotheses.PolyMax.Bidegree.Complex.Deformation
import Max.Hypotheses.PolyMax.ComplexRoots.Continuation

/-! # Two-block Bézout for simple complex roots

Continue the chosen roots along a polynomial pencil through the given
system at the imaginary unit. On a cofinite set of real parameters the
complex roots are counted by a real two-block reduction on a grid.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

open Filter ComplexRoots

set_option autoImplicit false

/-- A square complex polynomial system has at most the mixed two-block
degree budget in distinct simple roots. The degrees are tested on the
real and imaginary parts of the restriction to real points. -/
theorem complex_bound {α β J : Type} [Fintype α] [Fintype β] [Fintype J]
    {F : ((α ⊕ β) → ℂ) → (α ⊕ β) → ℂ} {z : J → (α ⊕ β) → ℂ}
    (D : (α ⊕ β) → Degree)
    (pol : ∀ i, CPoly (fun x => F x i))
    (re : ∀ i, (fun x : Point α β =>
      (F (fun j => ((Sum.elim x.1 x.2 j : ℝ) : ℂ)) i).re) ∈ level α β (D i))
    (im : ∀ i, (fun x : Point α β =>
      (F (fun j => ((Sum.elim x.1 x.2 j : ℝ) : ℂ)) i).im) ∈ level α β (D i))
    (inj : Function.Injective z) (roots : ∀ j, Simple F (z j)) :
    Fintype.card J ≤ budget D (Fintype.card α) := by
  obtain ⟨L, pencil, eq, upper⟩ := Complexification.deformation J D pol re im
  have hit : ∀ j, Simple (L Complex.I) (z j) := by rwa [eq]
  have nearby := Complex.ofReal_injective.tendsto_cofinite.eventually
    (continuation pencil inj hit)
  obtain ⟨t, bound, w, distinct, sol⟩ := (upper.and nearby).exists
  exact bound w distinct (fun j => (sol j).root)

end Max.Hypotheses.PolyMax.Bidegree
