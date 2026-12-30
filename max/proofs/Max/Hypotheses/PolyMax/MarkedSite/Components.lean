import Max.Hypotheses.PolyMax.MarkedSite.Components.Bound
import Max.Hypotheses.PolyMax.MarkedSite.Components.Parallel

/-! # Global count of equilibrium lines and circles

For n distinct sites of arbitrary nonzero strength, n > 0,
`Components.finite_curves` bounds the total number of distinct lines
and circles containing infinitely many equilibria by n(n−1)/6.
Each entire curve consists of exceptional equilibria. Marking one
charge groups the curves by proportional distance profiles. In each
group a meridian count controls the number of distinct curves,
after inversion at the marked charge for a noncollinear group.

One site on no charge-compatible circle improves the count to
(n−1)/2. Two such sites force a finite remainder. In general other
curves can occur, so the numerical estimates concern only lines and
circles. For equal magnitudes, `Components.parallel_of_quartet` gives
a geometric obstruction to four-site charge compatibility.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components

open Electrostatics Set

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ}

/-- The part of the equilibrium locus outside all whole lines and circles. -/
def remainder (p : ι → Space) (q : ι → ℝ) : Set Space :=
  {x | Equilibrium p q x} \ ⋃₀ curves p q

/-- Two sites on no charge-compatible circle leave only finitely many
points outside the counted curves. -/
theorem finite_remainder (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {i j : ι} (ij : i ≠ j) (hi : Resonance.Outside p q i) (hj : Resonance.Outside p q j) :
    (remainder p q).Finite := by
  obtain ⟨F,_,all,fin⟩ := Resonance.cover_circles hp hq ij hi hj
  refine fin.subset (sdiff_subset_sdiff Subset.rfl (sUnion_mono ?_))
  intro T hT
  exact (mem_curves hp hq).mpr ⟨.inr (all _ hT).1,(all _ hT).2⟩

end
end Max.Hypotheses.PolyMax.MarkedSite.Components
