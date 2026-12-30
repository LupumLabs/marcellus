import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleBound
import Max.Hypotheses.PolyMax.Challenge.Planar.Rank

/-! # One support plane for both retained counts

A persistent root outside the original plane forces all sufficiently
small perturbations within that plane to span the same plane. The new
array is neither collinear nor concyclic. We use one off-plane root
here, so no assumption on the regularity of other roots is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSupport

open Electrostatics Set Filter Topology AffineSubspace EuclideanGeometry
open BranchCircleGeneric BranchCircleBound

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p z : Fin n → Space} {q r : Fin n → ℝ} {x : Space}

theorem distinct (nc : ¬Collinear ℝ (range p)) (good : ∀ i j k, Good p i j k) :
    Function.Injective p := by
  intro i j eq
  by_contra ij
  apply nc
  apply Collinear.subset _ (collinear_singleton ℝ (p i))
  rintro _ ⟨k,rfl⟩
  by_cases ik : i = k
  · simp [ik]
  by_cases jk : j = k
  · rw [← jk,← eq]
    exact mem_singleton _
  exfalso
  apply good i j k ij ik jk
  rw [eq,insert_idem]
  exact collinear_pair ..

theorem full_plane [NeZero n] (cop : Coplanar ℝ (range p))
    (sites : ∀ i, z i ∈ affineSpan ℝ (range p)) (nc : ¬Collinear ℝ (range z)) :
    affineSpan ℝ (range z) = affineSpan ℝ (range p) := by
  have small : range z ⊆ affineSpan ℝ (range p) := range_subset_iff.mpr sites
  refine le_antisymm (affineSpan_le.mpr small) ?_
  have plan : Coplanar ℝ (affineSpan ℝ (range p) : Set Space) := by
    rw [Coplanar,← direction_affineSpan,affineSpan_coe,direction_affineSpan]
    exact cop
  intro u hu
  by_contra out
  exact BranchCircleOutside.beyond nc out (plan.subset (insert_subset_iff.mpr ⟨hu,small⟩))

theorem support [NeZero n] (cop : Coplanar ℝ (range p))
    (sites : ∀ i, z i ∈ affineSpan ℝ (range p))
    (reg : Nondegenerate z r x) (out : x ∉ affineSpan ℝ (range p)) :
    ¬Collinear ℝ (range z) ∧ ¬Concyclic (range z) ∧
      affineSpan ℝ (range z) = affineSpan ℝ (range p) := by
  have sub : affineSpan ℝ (range z) ≤ affineSpan ℝ (range p) :=
    affineSpan_le.mpr (range_subset_iff.mpr sites)
  have iso : x ∈ isolatedLocus z r :=
    ⟨reg.1,reg.isolated.mono fun _ h eq => h eq.2⟩
  have nc : ¬Collinear ℝ (range z) :=
    fun line => out (sub (Axial.isolated_on_span line iso))
  exact ⟨nc,fun circ => out (sub (BranchCircleSpan.on_span circ.1 iso)),
    full_plane cop sites nc⟩

/-- The in-plane count to preserve. -/
def interior (p : Fin n → Space) (q : Fin n → ℝ) :=
  {x | x ∈ affineSpan ℝ (range p) ∧ Nondegenerate p q x}

theorem keep [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) :
    ∀ᶠ t in 𝓝 (p,q), affineSpan ℝ (range t.1) = affineSpan ℝ (range p) →
      (interior p q).encard ≤ (interior t.1 t.2).encard := by
  have near := Challenge.Planar.retain (p := p) (q := q) (S := interior p q)
    (fun _ h => h.2) (affineSpan ℝ (range p))
  filter_upwards [near] with t ht span
  obtain ⟨y,inj,mem⟩ := ht (fun i => by rw [← span]; exact mem_affineSpan ℝ (mem_range_self i))
  exact Challenge.encard_of_injection inj fun a =>
    ⟨by rw [span]; exact (mem a).2.mpr a.property.1,(mem a).1⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSupport
