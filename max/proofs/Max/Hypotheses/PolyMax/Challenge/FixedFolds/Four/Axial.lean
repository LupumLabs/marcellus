import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Meridian

/-! # Axial dipoles have no spatial four-site configuration

Move each site to one meridian by an isometry fixing the common axis.
One off-axis solution and its reflection exhaust the planar count, so
every site has the same height.
-/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four

open Electrostatics Folds Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {e v w X Y : Space}

private theorem meridian {V : Submodule ℝ Space} (he : e ∈ V) (hx : X ∈ V)
    (outside : X ∉ ℝ ∙ e) (Z : Space) :
    ∃ R : Space ≃ₗᵢ[ℝ] Space, R e = e ∧ R Z ∈ V := by
  let L := ℝ ∙ e
  have sub : L ≤ V := Submodule.span_le.mpr (singleton_subset_iff.mpr he)
  let A := X - L.starProjection X
  let B := Z - L.starProjection Z
  have na : A ≠ 0 := fun h =>
    outside (Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp h).symm)
  let T := (‖B‖ / ‖A‖) • A
  have hT : T ∈ V :=
    V.smul_mem _ (V.sub_mem hx (sub (L.orthogonalProjectionOnto X).property))
  have ht : ‖B‖ = ‖T‖ := by
    have pos := norm_pos_iff.mpr na
    rw [show T = _ • A from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_mul_cancel₀ _ pos.ne').symm
  let R := (ℝ ∙ (B-T))ᗮ.reflection
  have fix {z : Space} (h : z ∈ L) : R z = z := by
    apply Submodule.reflection_mem_subspace_eq_self
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    have orth : B-T ∈ Lᗮ := Lᗮ.sub_mem (Submodule.sub_starProjection_mem_orthogonal _)
      (Lᗮ.smul_mem _ (Submodule.sub_starProjection_mem_orthogonal _))
    exact orth z h
  refine ⟨R,fix (Submodule.mem_span_singleton_self e),?_⟩
  have eq : R B = T := Submodule.reflection_sub ht
  have pr : L.starProjection Z ∈ L := (L.orthogonalProjectionOnto Z).property
  rw [show B = Z - L.starProjection Z from rfl,map_sub,fix pr] at eq
  rw [sub_eq_iff_eq_add.mp eq]
  exact V.add_mem hT (sub pr)

private theorem plane (ne : e ≠ 0) (outside : X ∉ ℝ ∙ e) :
    ∃ V : Submodule ℝ Space, Module.finrank ℝ V = 2 ∧ e ∈ V ∧ X ∈ V := by
  classical
  let V := Submodule.span ℝ ({e,X} : Set Space)
  have he : e ∈ V := Submodule.subset_span (by simp)
  have hx : X ∈ V := Submodule.subset_span (by simp)
  have lo := Submodule.finrank_lt_finrank_of_lt
    (show ℝ ∙ e < V from lt_of_le_not_ge
      (Submodule.span_le.mpr (singleton_subset_iff.mpr he)) fun h => outside (h hx))
  rw [finrank_span_singleton ne] at lo
  have ne' : e ≠ X := fun h => outside (h ▸ Submodule.mem_span_singleton_self e)
  have hi : Module.finrank ℝ V ≤ 2 := by
    simpa [V,ne'] using finrank_span_le_card (R := ℝ) ({e,X} : Set Space)
  exact ⟨V,by omega,he,hx⟩

/-- For axial dipoles, a single off-axis solution pins every other
solution to the same plane perpendicular to the axis. -/
theorem Site.height (nv : v ≠ 0) (nw : w ≠ 0) (sv : ∃ a : ℝ, v = a • e)
    (sw : ∃ b : ℝ, w = b • e) (s : Site e v w X Y) (out : X ∉ ℝ ∙ e)
    {Z W : Space} (other : Site e v w Z W) :
    ⟪e,Z⟫ = ⟪e,X⟫ := by
  classical
  obtain ⟨V,dim,he,hx⟩ := plane s.ne out
  obtain ⟨a,ha⟩ := sv
  obtain ⟨b,hb⟩ := sw
  have moved {U T : Space} (h : Site e v w U T) (R : Space ≃ₗᵢ[ℝ] Space)
      (fix : R e = e) : Site e v w (R U) (R T) := by
    have hh := h.map R
    rwa [fix,show R v = v by rw [ha,map_smul,fix],
      show R w = w by rw [hb,map_smul,fix]] at hh
  let r := (ℝ ∙ e).reflection
  have re : r e = e := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_span_singleton_self e)
  have rx : r X ∈ V := by
    unfold r
    rw [Submodule.reflection_singleton_apply]
    exact V.sub_mem (V.nsmul_mem (V.smul_mem _ he) _) hx
  have ne : X ≠ r X := fun h => out ((Submodule.reflection_eq_self_iff X).mp h.symm)
  obtain ⟨R,fix,inside⟩ := meridian he hx out Z
  have hv : v ∈ V := ha.symm ▸ V.smul_mem a he
  have hw : w ∈ V := hb.symm ▸ V.smul_mem b he
  have cases := Site.exhaust dim he hv hw nv nw hx rx inside s (moved s r re)
    (moved other R fix) ne
  calc
    ⟪e,Z⟫ = ⟪e,R Z⟫ := by rw [← R.inner_map_map e Z,fix]
    _ = ⟪e,X⟫ := by
      rcases cases with h|h
      · rw [h]
      rw [h,← r.inner_map_map e X,re]

/-- Two matching axial dipoles cannot be observed at four affinely
independent sites. Neither charge balance nor genericity is needed. -/
theorem axial {p : Fin 4 → Space} {x y v w : Space}
    (aff : AffineIndependent ℝ p) (nv : v ≠ 0) (nw : w ≠ 0)
    (sv : ∃ a : ℝ, v = a • (x-y)) (sw : ∃ b : ℝ, w = b • (x-y))
    (loc : ∀ i, Site (x-y) v w (x-p i) (y-p i)) : False := by
  let e := x-y
  have ne : e ≠ 0 := (loc 0).ne
  have full : vectorSpan ℝ (range p) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [aff.finrank_vectorSpan (n := 3) (by simp)]
      simp [Space])
  have all (V : Submodule ℝ Space) (h : ∀ i j, p i - p j ∈ V) : V = ⊤ := by
    apply top_unique
    rw [← full,vectorSpan,Submodule.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact h i j
  obtain ⟨i,off⟩ : ∃ i, x-p i ∉ ℝ ∙ e := by
    by_contra! h
    have eq := all (ℝ ∙ e) (fun i j => by
      rw [show p i - p j = (x - p j) - (x - p i) by abel]
      exact Submodule.sub_mem _ (h j) (h i))
    have d := finrank_span_singleton (K := ℝ) ne
    rw [eq] at d
    simp [Space] at d
  have height := fun j => (loc i).height nv nw sv sw off (loc j)
  have eq := all (ℝ ∙ e)ᗮ (fun j k => by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [show p j - p k = (x - p k) - (x - p j) by abel,inner_sub_right,
      height k,height j,sub_self])
  have orth : e ∈ (ℝ ∙ e)ᗮ := by rw [eq]; trivial
  exact ne (inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp orth))

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
