import Max.Hypotheses.PolyMax.Splitting.Planar.CircleSites.Axial
import Max.Hypotheses.PolyMax.Splitting.Planar.Hit
import Max.Hypotheses.PolyMax.Splitting.RegularSection

/-! # Regular hits in an axial plane

The ambient homogeneous field hits every target line. For a target
in the plane that is not parallel to the axis, the rotation identity
places every preimage in the same plane. Sard's lemma on that plane
makes almost every such target regular.
-/

namespace Max.Hypotheses.PolyMax.CircleSites

open Filter MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x d m : Space} {k : ℕ}

open PlaneTarget

variable {E : Submodule ℝ Space}

theorem Rotation.hits (rot : Rotation H m d) (a : Principal f x H k)
    (plane : E = (ℝ ∙ m)ᗮ) (hm : ‖m‖ = 1) (hd : d ≠ 0) (orth : ⟪m,d⟫ = 0) :
    ∀ᵐ b : E, b ≠ 0 → PlanarHit E H b := by
  have mem (y) : y ∈ E ↔ ⟪m,y⟫ = 0 := by
    rw [plane,Submodule.mem_orthogonal_singleton_iff_inner_right]
  let L := (innerSL ℝ d).toLinearMap.comp E.subtype
  have proper : L.ker ≠ ⊤ := by
    intro eq
    have hd' : (⟨d,(mem d).mpr orth⟩ : E) ∈ L.ker := by rw [eq]; exact Submodule.mem_top
    exact inner_self_ne_zero.mpr hd (LinearMap.mem_ker.mp hd')
  let G (v : E) := E.orthogonalProjectionOnto (H v)
  have good : ∀ᵐ b : E, ∀ y, G y = b → Function.Bijective (fderiv ℝ G y) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (Parametric.critical_image volume G)]
      with b outside y hit
    have diff : DifferentiableAt ℝ G y := E.orthogonalProjectionOnto.differentiableAt.comp y
      ((a.analytic y).differentiableAt.comp y E.subtypeL.differentiableAt)
    have inj : Function.Injective (fderiv ℝ G y) := fun _ _ eq =>
      by_contra fun ne => outside ⟨y,⟨diff,fun hi => ne (hi eq)⟩,hit⟩
    exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  filter_upwards [good,ae_neg good,measure_eq_zero_iff_ae_notMem.mp
    (Measure.addHaar_submodule volume L.ker proper)] with b pos neg not_axis hb
  have radial : ⟪d,(b : Space)⟫ ≠ 0 := fun h => not_axis (LinearMap.mem_ker.mpr h)
  obtain ⟨u,_,hit⟩ := normalized_hit a (rot.nonzero a hm hd orth)
    (show (b : Space) ≠ 0 from fun h => hb (Subtype.ext h))
  have hu : u ∈ E := by
    have eq := rot u
    have inner := (mem b).mp b.property
    rw [mem]
    rcases hit with h | h
    · rw [h,inner,mul_zero] at eq
      exact (mul_eq_zero.mp eq).resolve_right radial
    · rw [h,inner_neg_right,inner_neg_right,inner,neg_zero,mul_zero] at eq
      exact (mul_eq_zero.mp eq).resolve_right (neg_ne_zero.mpr radial)
  refine ⟨⟨u,hu⟩,hit,?_⟩
  rcases hit with h | h
  · exact pos _ (by simp [G,h])
  · exact neg _ (by simp [G,h])

end
end Max.Hypotheses.PolyMax.CircleSites
