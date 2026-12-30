import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Site
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Isometries and the two-solution bound on a meridian -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four

open Electrostatics Folds Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {e v w X Y : Space}

private theorem transport (R : Space ≃ₗᵢ[ℝ] Space) (u Z : Space) :
    tidal (R u) (R Z) = R (tidal u Z) := by
  simp only [tidal_eq,R.norm_map,R.inner_map_map,map_sub,map_smul]

theorem Site.map (s : Site e v w X Y) (R : Space ≃ₗᵢ[ℝ] Space) :
    Site (R e) (R v) (R w) (R X) (R Y) where
  offset := by rw [← map_sub,s.offset]
  ne := R.map_ne_zero_iff.mpr s.ne
  nx := R.map_ne_zero_iff.mpr s.nx
  ny := R.map_ne_zero_iff.mpr s.ny
  eq := by rw [transport,transport,s.eq]

theorem Site.exhaust {V : Submodule ℝ Space} (dim : Module.finrank ℝ V = 2)
    (he : e ∈ V) (hv : v ∈ V) (hw : w ∈ V) (nv : v ≠ 0) (nw : w ≠ 0)
    {X' Y' Z W : Space} (hx : X ∈ V) (hx' : X' ∈ V) (hz : Z ∈ V)
    (s : Site e v w X Y) (s' : Site e v w X' Y') (other : Site e v w Z W)
    (ne : X ≠ X') : Z = X ∨ Z = X' := by
  classical
  let E : V := ⟨e,he⟩
  let A : V := ⟨v,hv⟩
  let B : V := ⟨w,hw⟩
  let S := Planar.locus E A B
  obtain ⟨fin,size⟩ := Planar.count dim
    (show E ≠ 0 from fun h => s.ne (Submodule.coe_eq_zero.mpr h))
    (show A ≠ 0 from fun h => nv (Submodule.coe_eq_zero.mpr h))
    (show B ≠ 0 from fun h => nw (Submodule.coe_eq_zero.mpr h))
  have mem {U T : Space} (h : Site e v w U T) (hu : U ∈ V) : (⟨U,hu⟩ : V) ∈ S := by
    have off : U - e = T := by rw [← h.offset]; abel
    refine ⟨fun z => h.nx (Submodule.coe_eq_zero.mpr z),?_,?_⟩
    · intro z
      apply h.ny
      rw [← off]
      exact Submodule.coe_eq_zero.mpr z
    · change tidal v U = tidal w (U - e)
      rw [off,h.eq]
  let P : V := ⟨X,hx⟩
  let Q : V := ⟨X',hx'⟩
  have neq : P ≠ Q := fun h => ne (congrArg Subtype.val h)
  have sub : ({P,Q} : Set V) ⊆ S := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem s hx,mem s' hx'⟩
  have eq := Set.eq_of_subset_of_ncard_le sub (by
    rw [ncard_pair neq]
    change (Planar.locus E A B).ncard ≤ 2
    rw [size]; split <;> omega) fin
  have h := mem other hz
  rw [← eq,mem_insert_iff,mem_singleton_iff] at h
  exact h.imp (congrArg Subtype.val) (congrArg Subtype.val)

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
