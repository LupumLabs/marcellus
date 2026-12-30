import Max.Hypotheses.PolyMax.Splitting.Leading
import Max.Hypotheses.PolyMax.Splitting.RegularSection
import Max.Hypotheses.PolyMax.Splitting.Singular

/-! # Transverse sections for almost every displacement direction -/

namespace Max.Hypotheses.PolyMax

open Filter Topology MeasureTheory Set

set_option autoImplicit false

/-- If the principal field vanishes at a nonzero vector, one such axis
suffices. Only the plane of targets orthogonal to that axis is discarded. -/
theorem Principal.ae_section {f H : Space → Space} {x : Space} {k : ℕ}
    (a : Principal f x H k) (A : Space ≃L[ℝ] Space) :
    ∀ᵐ e ∂volume, Nonempty (PowerSection H (A.symm e)) := by
  by_cases h : ∀ v, v ≠ 0 → H v ≠ 0
  · exact ae_regular_section a h A
  push Not at h
  obtain ⟨v,hv,zero⟩ := h
  have nonzero : ∃ᶠ y in 𝓝 v, H y ≠ 0 := by
    by_contra! hz
    have ha : AnalyticOnNhd ℝ H univ := fun y _ => a.analytic y
    obtain ⟨y,hy⟩ := a.nontrivial
    exact hy (ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (mem_univ v) hz (mem_univ y))
  obtain ⟨K,l,b⟩ := exists_principal (a.analytic v) zero nonzero
    (Eventually.of_forall a.symm) (Eventually.of_forall a.trace)
  let L := (innerSL ℝ v).toLinearMap.comp A.symm.toLinearEquiv.toLinearMap
  have proper : L.ker ≠ ⊤ := by
    intro e
    have h : L (A v) = 0 := LinearMap.mem_ker.mp (e ▸ Submodule.mem_top)
    change inner ℝ v (A.symm (A v)) = 0 at h
    rw [A.symm_apply_apply] at h
    exact inner_self_ne_zero.mpr hv h
  refine ae_iff.mpr (measure_mono_null ?_ (Measure.addHaar_submodule volume L.ker proper))
  intro e he
  apply LinearMap.mem_ker.mpr
  change inner ℝ v (A.symm e) = 0
  rw [real_inner_comm]
  exact by_contra fun ne => he (singular_section a hv b ne)

end Max.Hypotheses.PolyMax
