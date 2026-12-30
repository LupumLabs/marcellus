import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Onto
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Caustic

/-! # Three positive charges: four equilibria from an outside of the caustic

Three sites s of space, not on one line. The caustic is the image of
the frontier of the region under the normalised charges
(`Triangle.normal`). Call a preconnected set C of the plane an outside
of the caustic when it misses the caustic, holds a point with negative
first entry, has the caustic in its closure, and the complement of its
closure is simply connected.

If the caustic has an outside, the region is one sheet
(`Triangle.sheet_of_outside`): this is `Triangle.sheet_of_caustic'`, and
the region is connected by `Disc.region_connected`. Then three positive
charges at these sites, with every equilibrium nondegenerate, have at
most four equilibria (`Offplane.three_caustic`, from
`Offplane.three_sheet`).

That the caustic has an outside is a hypothesis. It is proved for no
triangle.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

set_option autoImplicit false

variable {s : Fin 3 → Space}

/-- Let three sites not be on one line. Let a preconnected set C of the plane miss the image
of the frontier of the region under the normalised charges, hold a point with negative first
entry and have that image in its closure, and let the complement of the closure of C be
simply connected. Then the region is one sheet. -/
theorem sheet_of_outside (line : ¬Collinear ℝ (Set.range s)) {C : Set (ℝ × ℝ)}
    (conn : IsPreconnected C) (miss : Disjoint C (normal s '' frontier (region s)))
    {c : ℝ × ℝ} (hc : c ∈ C) (neg : c.1 < 0)
    (edge : normal s '' frontier (region s) ⊆ closure C)
    [SimplyConnectedSpace ↥(closure C)ᶜ] : Sheet s :=
  sheet_of_caustic' line (Disc.region_connected line).isPreconnected conn miss hc neg edge

end Max.Hypotheses.PolyMax.Offplane.Triangle

namespace Max.Hypotheses.PolyMax.Offplane

open Challenge

set_option autoImplicit false

variable {p : Fin 3 → Space} {q : Fin 3 → ℝ}

/-- Three positive charges at sites not on one line, with every equilibrium nondegenerate,
have at most four equilibria, if some preconnected set C of the plane misses the image of the
frontier of the region under the normalised charges, holds a point with negative first entry,
has that image in its closure, and has a simply connected complement of its closure. -/
theorem three_caustic (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ i, 0 < q i)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x)
    {C : Set (ℝ × ℝ)} (conn : IsPreconnected C)
    (miss : Disjoint C (Triangle.normal p '' frontier (Triangle.region p))) {c : ℝ × ℝ}
    (hc : c ∈ C) (neg : c.1 < 0)
    (edge : Triangle.normal p '' frontier (Triangle.region p) ⊆ closure C)
    [SimplyConnectedSpace ↥(closure C)ᶜ] : (equilibria q p).encard ≤ 4 :=
  three_sheet line pos reg (Triangle.sheet_of_outside line conn miss hc neg edge)

end Max.Hypotheses.PolyMax.Offplane
