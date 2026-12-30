import Max.Hypotheses.PolyMax.Splitting.Section
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Coordinates in a plane and projection parallel to a transverse line -/

namespace Max.Hypotheses.PolyMax.Singular

open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {v b : Space}

theorem plane (hv : v ≠ 0) :
    ∃ E : ℂ →ₗᵢ[ℝ] Space, ∀ z, ⟪E z,v⟫ = 0 := by
  let L := (ℝ ∙ v)ᗮ
  have dim : Module.finrank ℝ L = 2 := by
    have d := (ℝ ∙ v).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hv] at d
    change 1 + Module.finrank ℝ L = Module.finrank ℝ Space at d
    rw [show Module.finrank ℝ Space = 3 by simp [Space]] at d
    omega
  let e := Complex.isometryOfOrthonormal ((stdOrthonormalBasis ℝ L).reindex (finCongr dim))
  exact ⟨L.subtypeₗᵢ.comp e.toLinearIsometry,
    fun z => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (e z).property⟩

variable {E : ℂ →ₗᵢ[ℝ] Space}

theorem chart (orth : ∀ z, ⟪E z,v⟫ = 0) (hb : ⟪b,v⟫ ≠ 0) :
    ∃ C : (ℝ × ℂ) ≃L[ℝ] Space, ∀ t z, C (t,z) = t • b + E z := by
  let L := (ContinuousLinearMap.toSpanSingleton ℝ b).coprod E.toContinuousLinearMap
  have ker : L.toLinearMap.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨t,z⟩ (h : t • b + E z = 0)
    have e : ⟪t • b + E z,v⟫ = 0 := by rw [h,inner_zero_left]
    rw [inner_add_left,orth,add_zero,real_inner_smul_left] at e
    have ht := (mul_eq_zero.mp e).resolve_right hb
    rw [ht,zero_smul,zero_add] at h
    exact Prod.ext ht (E.injective (h.trans E.map_zero.symm))
  have dim : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ Space := by
    simp [Space,Module.finrank_prod,Complex.finrank_real_complex]
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp
    (LinearMap.ker_eq_bot.mp ker)
  exact ⟨ContinuousLinearEquiv.ofBijective L ker (LinearMap.range_eq_top.mpr surj),fun _ _ => rfl⟩

theorem projection (orth : ∀ z, ⟪E z,v⟫ = 0) (hb : ⟪b,v⟫ ≠ 0) :
    ∃ P : Space →L[ℝ] ℂ, (∀ y, P y = 0 ↔ ∃ t : ℝ, y = t • b) ∧
      ∀ y, ⟪y,v⟫ = 0 → E (P y) = y := by
  obtain ⟨C,eq⟩ := chart orth hb
  let P := (ContinuousLinearMap.snd ℝ ℝ ℂ).comp C.symm.toContinuousLinearMap
  have pc (t : ℝ) (z : ℂ) : P (C (t,z)) = z := by
    change (C.symm (C (t,z))).2 = z
    rw [C.symm_apply_apply]
  refine ⟨P, fun y => ?_, fun y => ?_⟩
  · constructor
    · obtain ⟨⟨t,z⟩,rfl⟩ := C.surjective y
      rw [pc]
      intro h
      exact ⟨t,by rw [eq,h,map_zero,add_zero]⟩
    · rintro ⟨t,rfl⟩
      simpa only [eq,map_zero,add_zero] using pc t 0
  · obtain ⟨⟨t,z⟩,rfl⟩ := C.surjective y
    rw [pc,eq,inner_add_left,orth,add_zero,real_inner_smul_left]
    intro h
    rw [(mul_eq_zero.mp h).resolve_right hb,zero_smul,zero_add]

end
end Max.Hypotheses.PolyMax.Singular
