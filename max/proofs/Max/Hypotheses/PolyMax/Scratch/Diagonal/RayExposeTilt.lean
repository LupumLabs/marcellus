import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeLocal

/-! # A prescribed direction separated from tangency

The two-preimage bound sharpens to one when the directed line pairs
positively with every chosen kernel vector. A smaller aperture in
the same model achieves this uniformly on any fixed transverse strip.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeTilt

open Electrostatics RayExposeFrame RayExposeLocal RayExposeChord
open RayNormal Metric Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x y a d c : Space} {S : Set Space} {M : Model} {s t : ℝ}

def narrow (M : Model) (s : ℝ) (pos : 0 < s) : Model :=
  { M with
    α := min M.α s
    aperture := lt_min M.aperture pos
    small := by
      apply le_trans _ M.small
      gcongr
      exact min_le_left .. }

theorem positive (h : Region p q S M) (hx : x ∈ S) (hy : y ∈ S)
    (ax : Axis p q x a) (near : ‖a-M.e‖ ≤ M.α) (bad : Discriminant.critical p q y)
    (ne : y ≠ x) : 0 < ⟪a,field p q y - field p q x⟫ := by
  obtain ⟨b,by',db⟩ := axis M bad (h.close y hy)
  have seg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x + t • (y-x) ∈ S := by
    apply h.convex.segment_subset hx hy
    rw [segment_eq_image']
    exact ⟨t,ht,rfl⟩
  have clear : Clear p x y := fun t ht => h.off _ (seg t ht)
  obtain ⟨r,hr,null⟩ := mixed (q := q) clear ax.2 by'.2
  apply expose clear ax.2
  intro u hu
  exact RayExposeControl.strict (h.close _ (seg _ (Ioo_subset_Icc_self hr)))
    (h.close _ (seg _ (Ioo_subset_Icc_self hu))) ax.1 by'.1 near db (sub_ne_zero.mpr ne) null

theorem order (h : Region p q S M) (tilt : M.α * ‖d‖ < ⟪M.e,d⟫)
    (hx : x ∈ S) (hy : y ∈ S) (cx : Discriminant.critical p q x)
    (cy : Discriminant.critical p q y) (fx : field p q x = c + s • d)
    (fy : field p q y = c + t • d) (ne : y ≠ x) : s < t := by
  obtain ⟨a,ax,near⟩ := axis M cx (h.close x hx)
  have lo := positive h hx hy ax near cy ne
  rw [fx,fy,add_sub_add_left_eq_sub,← sub_smul,real_inner_smul_right] at lo
  have test := (real_inner_le_norm (M.e-a) d).trans_lt (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right ((norm_sub_rev ..).trans_le near) (norm_nonneg _)) tilt)
  rw [inner_sub_left] at test
  exact sub_pos.mp (pos_of_mul_pos_left lo (by linarith only [test]))

theorem unique (h : Region p q S M) (tilt : M.α * ‖d‖ < ⟪M.e,d⟫)
    (hx : x ∈ S) (hy : y ∈ S) (cx : Discriminant.critical p q x)
    (cy : Discriminant.critical p q y) (fx : field p q x = c + s • d)
    (fy : field p q y = c + t • d) : x = y := by
  by_contra ne
  exact (order h tilt hx hy cx cy fx fy (Ne.symm ne)).not_ge
    (order h tilt hy hx cy cx fy fx ne).le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeTilt
