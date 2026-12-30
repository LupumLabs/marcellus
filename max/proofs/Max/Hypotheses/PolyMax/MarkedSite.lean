import Max.Hypotheses.PolyMax.MarkedSite.Hyperplane
import Max.Hypotheses.PolyMax.MarkedSite.Level

/-! # One site in general position implies global finiteness

For arbitrary active signed charges at distinct sites in three dimensions,
`finite_circle` needs only one site that avoids collinear triples and
concyclic quartets. This covers all equilibria, including singular points.

On the zero level of the potential `finite_zero` allows collinear triples
at the marked site as well. On all nonzero levels `finite_nonzero` needs
no restriction on circles if no three sites are collinear.

The imported `finite` and `finite_hyperplane` work in all finite dimensions.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Electrostatics EuclideanGeometry Module Set

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : ι → Space} {q : ι → ℝ} {j : ι}

private theorem independent_triple (hp : Function.Injective p)
    (line : ∀ A : Finset ι, j ∈ A → A.card = 3 → ¬ Collinear ℝ (p '' (A : Set ι)))
    (A : Finset ι) (mark : j ∈ A) (small : A.card ≤ 3) :
    AffineIndependent ℝ (fun i : A => p i) := by
  by_cases size : A.card = 3
  · by_contra dep
    apply line A mark size
    rw [Set.image_eq_range,collinear_iff_finrank_le_one]
    exact (finrank_vectorSpan_le_iff_not_affineIndependent ℝ _
      (by simpa using size : Fintype.card A = 1+2)).mpr dep
  exact independent_pair hp A (by omega)

-- Preserve the pre-circle API order `@finite_spatial ι p q j inst` and
-- `@finite_coplanar ι p q j inst` (before 4c27c58a).
variable [Fintype ι]

/-- A single marked site in a three-dimensional array. The other
sites need not be in general position among themselves. -/
theorem finite_spatial (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (line : ∀ A : Finset ι, j ∈ A → A.card = 3 → ¬ Collinear ℝ (p '' (A : Set ι)))
    (plane : ∀ A : Finset ι, j ∈ A → A.card = 4 → ¬ Coplanar ℝ (p '' (A : Set ι)))
    (sphere : ∀ A : Finset ι, j ∈ A → A.card = 5 → ¬ Cospherical (p '' (A : Set ι))) :
    {x | Equilibrium p q x}.Finite := by
  apply finite hp hq (j := j)
  have dim : finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  constructor
  · intro A mark small
    by_cases size : A.card = 4
    · by_contra dep
      apply plane A mark size
      rw [Set.image_eq_range,coplanar_iff_finrank_le_two]
      exact (finrank_vectorSpan_le_iff_not_affineIndependent ℝ _
        (by simpa using size : Fintype.card A = 2+2)).mpr dep
    exact independent_triple hp line A mark (by omega)
  · simpa only [dim] using sphere

/-- For planar sites the conclusion still concerns *all of space*.
No circling or alignment restrictions are needed away from j. -/
theorem finite_coplanar (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (plane : Coplanar ℝ (range p))
    (line : ∀ A : Finset ι, j ∈ A → A.card = 3 → ¬ Collinear ℝ (p '' (A : Set ι)))
    (circle : ∀ A : Finset ι, j ∈ A → A.card = 4 → ¬ Concyclic (p '' (A : Set ι))) :
    {x | Equilibrium p q x}.Finite := by
  exact finite_circle hp hq line fun A mark size cc =>
    circle A mark size ⟨cc.Cospherical,plane.subset (image_subset_range _ _)⟩

end
end Max.Hypotheses.PolyMax.MarkedSite
