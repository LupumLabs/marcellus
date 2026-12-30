import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Geometry of a fiber of the site distances

The fiber is a round sphere in the orthogonal complement of the site
differences, centered at the affine projection. Its tangent equations
are the homogeneous linearized distance constraints.
-/

namespace Max.Hypotheses.PolyMax

open AffineSubspace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : ι → V} {x o v : V}

namespace Intrinsic

theorem center [FiniteDimensional ℝ V] [Nonempty ι] (p : ι → V) (x : V) :
    ∃ o ∈ affineSpan ℝ (Set.range p), x - o ∈ (vectorSpan ℝ (Set.range p))ᗮ := by
  let k : ι := Classical.arbitrary ι
  let D := vectorSpan ℝ (Set.range p)
  let z := D.starProjection (x - p k)
  refine ⟨p k + z, ?_, ?_⟩
  · rw [← vsub_right_mem_direction_iff_mem (mem_affineSpan ℝ (Set.mem_range_self k)),
      direction_affineSpan, vsub_eq_sub, add_sub_cancel_left]
    exact (D.orthogonalProjectionOnto _).property
  · rw [← sub_sub]
    exact Submodule.sub_starProjection_mem_orthogonal _

private theorem orth (ho : o ∈ affineSpan ℝ (Set.range p))
    (hv : v ∈ (vectorSpan ℝ (Set.range p))ᗮ) (i : ι) : ⟪o - p i,v⟫ = 0 := by
  apply ((vectorSpan ℝ (Set.range p)).mem_orthogonal _).mp hv
  rw [← direction_affineSpan]
  exact vsub_mem_direction ho (mem_affineSpan ℝ (Set.mem_range_self i))

private theorem constant [Nonempty ι] (ho : o ∈ affineSpan ℝ (Set.range p)) {c : ℝ}
    (h : ∀ i, ⟪x - p i,v⟫ = c) :
    v ∈ (vectorSpan ℝ (Set.range p))ᗮ ∧ ⟪x - o,v⟫ = c := by
  let k : ι := Classical.arbitrary ι
  have le : vectorSpan ℝ (Set.range p) ≤ (ℝ ∙ v)ᗮ := by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ p k]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    change ⟪p i - p k,v⟫ = 0
    rw [show p i - p k = x - p k - (x - p i) by abel, inner_sub_left, h, h, sub_self]
  have hv : v ∈ (vectorSpan ℝ (Set.range p))ᗮ :=
    ((vectorSpan ℝ (Set.range p)).mem_orthogonal _).mpr fun z hz =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (le hz)
  refine ⟨hv, ?_⟩
  have eq := h k
  rwa [← sub_add_sub_cancel x o (p k),inner_add_left,orth ho hv,add_zero] at eq

theorem fiber [Nonempty ι] (ho : o ∈ affineSpan ℝ (Set.range p))
    (hx : x - o ∈ (vectorSpan ℝ (Set.range p))ᗮ) (y : V) :
    (∀ i, dist y (p i) = dist x (p i)) ↔
      y - o ∈ (vectorSpan ℝ (Set.range p))ᗮ ∧ ‖y - o‖ = ‖x - o‖ := by
  have eq (z : V) (i : ι) :
      dist z (p i)^2 = ‖o - p i‖^2 + 2 * ⟪o - p i,z-o⟫ + ‖z-o‖^2 := by
    rw [dist_eq_norm,← sub_add_sub_cancel z o (p i),add_comm, norm_add_sq_real]
  constructor
  · intro h
    have diff (i) : ⟪o - p i,y-o⟫ = (‖x-o‖^2 - ‖y-o‖^2)/2 := by
      have t := eq y i
      rw [h i, eq x i, orth ho hx] at t
      linarith
    obtain ⟨hy,he⟩ := constant ho diff
    rw [sub_self,inner_zero_left] at he
    exact ⟨hy,(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)⟩
  · rintro ⟨hy, same⟩ i
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [eq,eq,orth ho hy,orth ho hx,same]

theorem tangent [Nonempty ι] (ho : o ∈ affineSpan ℝ (Set.range p)) (x v : V) :
    (∀ i, ⟪x - p i,v⟫ = 0) ↔ v ∈ (vectorSpan ℝ (Set.range p) ⊔ ℝ ∙ (x-o))ᗮ := by
  rw [← Submodule.inf_orthogonal, Submodule.mem_inf,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
  refine ⟨constant ho, ?_⟩
  rintro ⟨hv,h⟩ i
  rw [← sub_add_sub_cancel x o (p i), inner_add_left, h, orth ho hv, zero_add]

end Intrinsic

end
end Max.Hypotheses.PolyMax
