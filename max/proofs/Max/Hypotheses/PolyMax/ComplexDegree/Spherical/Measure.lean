import Max.Hypotheses.PolyMax.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Rotationally invariant averaging on the unit sphere -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open scoped Pointwise
open Set

abbrev UnitSphere := sphere (0 : Space) 1

def area : Measure UnitSphere := (volume : Measure Space).toSphere

instance : IsFiniteMeasure area := by unfold area; infer_instance

instance : NeZero area := ⟨Measure.toSphere_ne_zero _⟩

theorem unit (w : UnitSphere) : ‖(w : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property

theorem integrable (f : C(UnitSphere, ℝ)) : Integrable f area :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private def total : C(UnitSphere, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ w, f w ∂area
  map_add' f g := integral_add (integrable f) (integrable g)
  map_smul' r f := integral_smul r f

/-- Surface integral normalized to give the constant one mass one. -/
def mean : C(UnitSphere, ℝ) →L[ℝ] ℝ :=
  (area.real univ)⁻¹ • total.mkContinuous (area.real univ) fun f =>
    (norm_integral_le_of_norm_le_const (Eventually.of_forall f.norm_coe_le_norm)).trans_eq
      (mul_comm _ _)

theorem mean_eq (f : C(UnitSphere, ℝ)) :
    mean f = (area.real univ)⁻¹ * ∫ w, f w ∂area := rfl

@[simp] theorem mean_one : mean 1 = 1 := by
  rw [mean_eq]
  simp [measureReal_univ_pos (μ := area) |>.ne']

theorem mean_nonneg {f : C(UnitSphere, ℝ)} (hf : ∀ w, 0 ≤ f w) : 0 ≤ mean f := by
  rw [mean_eq]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg hf)

def act (g : Space ≃ₗᵢ[ℝ] Space) (w : UnitSphere) : UnitSphere :=
  ⟨g w,mem_sphere_zero_iff_norm.mpr ((g.norm_map _).trans (unit w))⟩

theorem preserves (g : Space ≃ₗᵢ[ℝ] Space) : MeasurePreserving (act g) area area := by
  have hm : Measurable (act g) :=
    (g.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,area,Measure.toSphere_apply' _ (hm hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  let cone (s : Set UnitSphere) := Ioo (0:ℝ) 1 • (Subtype.val '' s)
  have eq : cone (act g ⁻¹' s) = g ⁻¹' cone s := by
    ext x
    constructor
    · rintro ⟨r,hr,_,⟨w,hw,rfl⟩,rfl⟩
      show g (r • (w:Space)) ∈ cone s
      rw [map_smul]
      exact ⟨r,hr,g w,⟨act g w,hw,rfl⟩,rfl⟩
    intro hx
    obtain ⟨r,hr,_,⟨w,hw,rfl⟩,eq⟩ := (show g x ∈ cone s from hx)
    refine ⟨r,hr,g.symm w,⟨act g.symm w,?_,rfl⟩,?_⟩
    · have back : act g (act g.symm w) = w := Subtype.ext (g.apply_symm_apply _)
      exact (mem_preimage.mpr (back.symm ▸ hw))
    apply g.injective
    rw [map_smul,g.apply_symm_apply]
    exact eq
  change volume (cone _) = volume (cone s)
  rw [eq]
  exact g.measurePreserving.measure_preimage_emb g.toHomeomorph.measurableEmbedding _

theorem mean_invariant (g : Space ≃ₗᵢ[ℝ] Space) (f h : C(UnitSphere, ℝ))
    (eq : ∀ w, f w = h (act g w)) : mean f = mean h := by
  rw [mean_eq,mean_eq]
  congr 1
  calc
    _ = ∫ w, h (act g w) ∂area := integral_congr_ae (Eventually.of_forall eq)
    _ = ∫ w, h w ∂area.map (act g) :=
      (integral_map (preserves g).measurable.aemeasurable
        h.continuous.aestronglyMeasurable).symm
    _ = _ := by rw [(preserves g).map_eq]

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical
