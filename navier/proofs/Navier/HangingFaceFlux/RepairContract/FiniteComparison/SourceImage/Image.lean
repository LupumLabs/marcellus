import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! For a finite-dimensional represented space `V`, the projected image of
a subspace `G` is `V ⊓ (V ⊓ Gᗮ)ᗮ`. For the weak gradient space it is the quotient space `U`. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A represented vector annihilates `P_V G` exactly when it annihilates `G`. -/
theorem inf_orthogonal_map_starProjection (V G : Submodule ℝ E) [V.HasOrthogonalProjection] :
    V ⊓ (G.map (V.starProjection : E →ₗ[ℝ] E))ᗮ = V ⊓ Gᗮ := by
  ext v
  simp only [Submodule.mem_inf, and_congr_right_iff]
  intro hv
  simp only [Submodule.mem_orthogonal', Submodule.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ContinuousLinearMap.coe_coe]
  refine forall₂_congr fun g _ => ?_
  rw [← Submodule.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.mpr hv]

/-- For finite-dimensional `V`, the projected image of any subspace `G` is `V ⊓ (V ⊓ Gᗮ)ᗮ`. The
proof uses that the image is then finite-dimensional, hence closed. -/
theorem starProjection_map_eq_inf_orthogonal (V G : Submodule ℝ E) [FiniteDimensional ℝ V] :
    G.map (V.starProjection : E →ₗ[ℝ] E) = V ⊓ (V ⊓ Gᗮ)ᗮ := by
  set Y := G.map (V.starProjection : E →ₗ[ℝ] E) with hY
  have hYV : Y ≤ V := by
    rintro _ ⟨g, -, rfl⟩
    exact V.starProjection_apply_mem g
  haveI : FiniteDimensional ℝ Y := Submodule.finiteDimensional_of_le hYV
  rw [← inf_orthogonal_map_starProjection V G]
  refine le_antisymm (le_inf hYV ((Submodule.le_orthogonal_orthogonal Y).trans
    (Submodule.orthogonal_le inf_le_right))) ?_
  rintro x ⟨hxV, hx⟩
  set r := x - Y.starProjection x
  have hr : r ∈ V ⊓ Yᗮ :=
    ⟨V.sub_mem hxV (hYV (Y.starProjection_apply_mem x)), Y.sub_starProjection_mem_orthogonal x⟩
  have hrx : inner ℝ r x = 0 := Submodule.inner_right_of_mem_orthogonal hr hx
  have hrp : inner ℝ r (Y.starProjection x) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Y.starProjection_apply_mem x) hr.2
  have hzero : r = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    change inner ℝ r (x - Y.starProjection x) = 0
    rw [inner_sub_right, hrx, hrp, sub_zero]
  rw [← Y.starProjection_eq_self_iff]
  exact (sub_eq_zero.mp hzero).symm

/-- The weak gradient space projects onto `U = V ⊓ Nᗮ` with native kernel `N = V ⊓ Wᗮ`. -/
theorem starProjection_map_weak_eq_quotient (V W N : Submodule ℝ E) [FiniteDimensional ℝ V]
    (hN : V ⊓ Wᗮ = N) : W.map (V.starProjection : E →ₗ[ℝ] E) = V ⊓ Nᗮ := by
  rw [starProjection_map_eq_inf_orthogonal, hN]

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage
