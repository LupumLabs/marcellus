import Max.Hypotheses.PolyMax.Balance

/-! # Reflection in a subspace containing all sites -/

namespace Max.Hypotheses.PolyMax.Balance

open Electrostatics EuclideanGeometry AffineSubspace

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {p : ι → V} {q : ι → ℝ} {y : V}
    {A : AffineSubspace ℝ V} [Nonempty A]

theorem reflect_exceptional (mem : ∀ i, p i ∈ A) (ey : Exceptional p q y) :
    Exceptional p q (reflection A y) := by
  have dist_eq (i : ι) : dist (reflection A y) (p i) = dist y (p i) := by
    rw [dist_comm, dist_comm y]
    exact dist_reflection_eq_of_mem A (mem i) y
  have eq : weight p q (reflection A y) = weight p q y := by
    funext i
    rw [weight, weight, dist_eq]
  rw [exceptional_iff, eq]
  refine ⟨fun i => dist_ne_zero.mp ?_, ((exceptional_iff p q y).mp ey).2⟩
  rw [dist_eq]
  exact dist_ne_zero.mpr (ey.1.1 i)

theorem reflect_equilibrium (mem : ∀ i, p i ∈ A) (hy : Equilibrium p q y) :
    Equilibrium p q (reflection A y) := by
  by_cases e : y ∈ A
  · rwa [(reflection_eq_self_iff y).mpr e]
  have sub : affineSpan ℝ (Set.range p) ≤ A := affineSpan_le.mpr (Set.range_subset_iff.mpr mem)
  exact (reflect_exceptional mem (exceptional_of_off_span hy fun h => e (sub h))).1

end
end Max.Hypotheses.PolyMax.Balance
