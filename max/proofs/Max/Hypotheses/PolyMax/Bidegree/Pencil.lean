import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Instances.RealVectorSpace

/-! # Spanning along a linear perturbation

The witnesses need not depend linearly on the input. Choosing them on
one basis gives a linear endomorphism. The exceptional parameters for
this endomorphism form a finite set.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

open Set Filter
open scoped Pointwise

set_option autoImplicit false
noncomputable section

variable {α β ι : Type}

open Module Topology

theorem pencil {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (L : ℝ → V →ₗ[ℝ] W) (S : ℝ → Submodule ℝ W)
    (terms : ∀ v, ∃ u, ∀ᶠ t in 𝓝 (0 : ℝ), L t (t • v + u) ∈ S t) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ v, L t v ∈ S t := by
  choose f hf using terms
  let b := finBasis ℝ V
  let T : End ℝ V := b.constr ℝ (fun i => f (b i))
  let D (t : ℝ) : End ℝ V := t • LinearMap.id + T
  have surj : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Function.Surjective (D t) := by
    filter_upwards [(-T).finite_hasEigenvalue.eventually_cofinite_notMem.filter_mono
      (nhdsNE_le_cofinite _)] with t avoid
    apply LinearMap.injective_iff_surjective.mp
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra ne
    apply avoid
    apply End.hasEigenvalue_of_hasEigenvector (x := x)
    refine ⟨End.mem_eigenspace_iff.mpr ?_,ne⟩
    change t • x + T x = 0 at hx
    exact (eq_neg_of_add_eq_zero_left hx).symm
  have good : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, L t (D t (b i)) ∈ S t := by
    apply eventually_all.mpr
    intro i
    simpa [D,T] using hf (b i)
  filter_upwards [surj,good.filter_mono nhdsWithin_le_nhds] with t ht eq
  have sub : ⊤ ≤ (S t).comap ((L t).comp (D t)) := by
    rw [← b.span_eq,Submodule.span_le]
    exact range_subset_iff.mpr eq
  intro v
  obtain ⟨x,rfl⟩ := ht v
  exact sub (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ V))

end
end Max.Hypotheses.PolyMax.Bidegree
