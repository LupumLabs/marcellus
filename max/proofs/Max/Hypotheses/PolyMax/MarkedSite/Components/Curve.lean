import Max.Hypotheses.Electrostatics.TripleLocus
import Max.Hypotheses.PolyMax.Basic
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Whole curves determined by two distance ratios

The curves are point sets, so changing their coordinates or orientation
does not change the count. A whole line or circle contained in another
such curve equals it.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components

open Electrostatics EuclideanGeometry Set Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {S T : Set Space}

theorem line_shape (h : IsLine S) : Collinear ℝ S := by
  obtain ⟨o,e,_,rfl⟩ := h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨o,e,?_⟩
  rintro _ ⟨t,rfl⟩
  exact ⟨t,add_comm ..⟩

theorem line_maximal (h : IsLine S) (ht : Collinear ℝ T) (sub : S ⊆ T) : S = T := by
  obtain ⟨x,hx,y,hy,ne⟩ := h.infinite.nontrivial
  refine Subset.antisymm sub (fun z hz => ?_)
  have mem := ht.mem_affineSpan_of_mem_of_ne (sub hx) (sub hy) hz ne
  rw [(line_shape h).affineSpan_eq_of_ne hx hy ne] at mem
  obtain ⟨o,e,_,rfl⟩ := h
  refine affineSpan_induction (p := fun z => z ∈ range (fun t : ℝ => o + t • e)) mem
    (fun _ h => h) ?_
  rintro a _ _ _ ⟨s,rfl⟩ ⟨t,rfl⟩ ⟨u,rfl⟩
  exact ⟨a*(s-t)+u,by rw [vadd_eq_add,vsub_eq_sub]; module⟩

private theorem length_sq {e f : Space} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (orth : ⟪e,f⟫ = 0)
    (a b : ℝ) : ‖a • e + b • f‖^2 = a^2 + b^2 := by
  simp [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,orth,
    norm_smul,he,hf,Real.norm_eq_abs]

private theorem sphere {o e f : Space} {R : ℝ} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (orth : ⟪e,f⟫ = 0) {x : Space} (mem : x ∈ circle o e f R) :
    dist x o ^ 2 = R^2 := by
  obtain ⟨a,b,eq,rfl⟩ := mem
  rw [dist_eq_norm,add_sub_cancel_left,length_sq he hf orth,eq]

theorem circle_infinite (h : IsCircle S) : S.Infinite := by
  obtain ⟨o,e,f,R,pos,he,_,orth,rfl⟩ := h
  apply Set.Infinite.of_image (fun x => ⟪e,x-o⟫)
  apply (Ioo_infinite (show (0:ℝ) < R from pos)).mono
  intro a ha
  let b := Real.sqrt (R^2-a^2)
  refine ⟨o+(a • e+b • f),⟨a,b,?_,rfl⟩,?_⟩
  · have le := pow_le_pow_left₀ ha.1.le ha.2.le 2
    rw [show b^2 = _ from Real.sq_sqrt (sub_nonneg.mpr le)]
    ring
  simp [inner_add_right,real_inner_smul_right,orth,he]

private theorem plane {o e f : Space} {R : ℝ} :
    Coplanar ℝ (circle o e f R) := by
  classical
  let B : Finset Space := {e,f}
  let V := Submodule.span ℝ (B : Set Space)
  have sub : vectorSpan ℝ (circle o e f R) ≤ V := by
    have h : o + (R • e + (0 : ℝ) • f) ∈ circle o e f R := ⟨R,0,by simp,rfl⟩
    rw [vectorSpan_eq_span_vsub_set_right ℝ h,Submodule.span_le]
    rintro _ ⟨_,⟨a,b,_,rfl⟩,rfl⟩
    dsimp only
    rw [vsub_eq_sub,add_sub_add_left_eq_sub]
    have e' : e ∈ V := Submodule.subset_span (by simp [B] : e ∈ (B : Set Space))
    have f' : f ∈ V := Submodule.subset_span (by simp [B] : f ∈ (B : Set Space))
    exact V.sub_mem (V.add_mem (V.smul_mem a e') (V.smul_mem b f'))
      (V.add_mem (V.smul_mem R e') (V.smul_mem _ f'))
  have bound : B.card ≤ 2 := by simpa using Finset.card_insert_le e ({f} : Finset Space)
  exact coplanar_iff_finrank_le_two.mpr ((Submodule.finrank_mono sub).trans
    ((finrank_span_finset_le_card (R := ℝ) B).trans bound))

theorem circle_shape (h : IsCircle S) : Concyclic S := by
  obtain ⟨o,e,f,R,pos,he,hf,orth,rfl⟩ := h
  exact ⟨⟨o,R,fun _ hx => (sq_eq_sq₀ dist_nonneg pos.le).mp (sphere he hf orth hx)⟩,plane⟩

theorem not_line_of_sphere (inf : S.Infinite) (hs : Cospherical S) : ¬Collinear ℝ S := by
  obtain ⟨a,ha,b,hb,ab⟩ := inf.nontrivial
  obtain ⟨c,hc,miss⟩ := inf.exists_notMem_finite ((finite_singleton b).insert a)
  have ca : c ≠ a := fun h => miss (.inl h)
  have cb : c ≠ b := fun h => miss (.inr h)
  have ai := hs.affineIndependent_of_mem_of_ne hc ha hb ca cb ab
  exact fun line => affineIndependent_iff_not_collinear_set.mp ai (line.subset
    (by simp [insert_subset_iff,ha,hb,hc]))

private theorem circle_maximal (h : IsCircle S) (ht : Concyclic T) (sub : S ⊆ T) : S = T := by
  have nl := not_line_of_sphere (circle_infinite h) (circle_shape h).Cospherical
  have le : finrank ℝ (vectorSpan ℝ T) ≤ finrank ℝ (vectorSpan ℝ S) :=
    ht.Coplanar.finrank_le_two.trans (Nat.lt_of_not_ge fun r =>
      nl (collinear_iff_finrank_le_one.mpr r))
  have span := affineSpan_mono ℝ sub
  have eq := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le span)
      (le_antisymm (Submodule.finrank_mono (AffineSubspace.direction_le span)) (by
        rwa [direction_affineSpan,direction_affineSpan]))) ((circle_infinite h).nonempty.affineSpan ℝ)
    span
  refine Subset.antisymm sub fun x hx => ?_
  have mem := subset_affineSpan ℝ T hx
  rw [← eq] at mem
  obtain ⟨o,e,f,R,_,he,hf,orth,rfl⟩ := h
  obtain ⟨c,r,rad⟩ := ht.Cospherical
  have fit : dist x o ^ 2 - dist x c ^ 2 = R^2 - r^2 := by
    have affine (z : Space) : dist z o ^ 2 - dist z c ^ 2 =
        ‖o‖^2-‖c‖^2+2*⟪z,c-o⟫ := by
      rw [dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,inner_sub_right]
      ring
    rw [affine]
    refine affineSpan_induction (p := fun z => ‖o‖^2-‖c‖^2+2*⟪z,c-o⟫ = R^2-r^2) mem ?_ ?_
    · intro z hz
      rw [← affine,sphere he hf orth hz,rad _ (sub hz)]
    · intro a u v w hu hv hw
      rw [vadd_eq_add,vsub_eq_sub,inner_add_left,real_inner_smul_left,inner_sub_left]
      linear_combination a * hu - a * hv + hw
  have coord : ∃ a b : ℝ, x = o + (a • e + b • f) := by
    refine affineSpan_induction (p := fun z => ∃ a b : ℝ, z = o + (a • e + b • f)) mem ?_ ?_
    · rintro _ ⟨a,b,_,rfl⟩
      exact ⟨a,b,rfl⟩
    · rintro a _ _ _ ⟨r,s,rfl⟩ ⟨t,u,rfl⟩ ⟨v,w,rfl⟩
      exact ⟨a*(r-t)+v,a*(s-u)+w,by rw [vadd_eq_add,vsub_eq_sub]; module⟩
  obtain ⟨a,b,rfl⟩ := coord
  rw [rad _ hx,dist_eq_norm,add_sub_cancel_left,length_sq he hf orth] at fit
  exact ⟨a,b,sub_left_inj.mp fit,rfl⟩

theorem maximal (hs : IsLine S ∨ IsCircle S) (ht : IsLine T ∨ IsCircle T)
    (sub : S ⊆ T) : S = T := by
  rcases hs with l|c <;> rcases ht with m|d
  · exact line_maximal l (line_shape m) sub
  · exact False.elim (not_line_of_sphere l.infinite ((circle_shape d).Cospherical.subset sub)
      (line_shape l))
  · exact False.elim (not_line_of_sphere (circle_infinite c) (circle_shape c).Cospherical
      ((line_shape m).subset sub))
  exact circle_maximal c (circle_shape d) sub

end
end Max.Hypotheses.PolyMax.MarkedSite.Components
