import Max.Hypotheses.PolyMax.Annulus.Contact
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Harmonic supports for logarithms and finite maxima -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

namespace SupportedAt

variable {u v : ℂ → ℝ} {w : ℂ}

theorem const (c : ℝ) (w : ℂ) : SupportedAt (fun _ => c) w :=
  ⟨continuousAt_const,fun _ => c,analyticAt_const,rfl,Eventually.of_forall fun _ => le_rfl⟩

theorem scale (a : SupportedAt u w) {c : ℝ} (hc : 0 ≤ c) :
    SupportedAt (fun z => c * u z) w := by
  obtain ⟨f,hf,eq,le⟩ := a.touch
  refine ⟨continuousAt_const.mul a.continuous,fun z => (c:ℂ) * f z,analyticAt_const.mul hf,?_,?_⟩
  · rw [Complex.re_ofReal_mul,eq]
  filter_upwards [le] with z hz
  rw [Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left hz hc

theorem max (a : SupportedAt u w) (b : SupportedAt v w) :
    SupportedAt (fun z => max (u z) (v z)) w := by
  refine ⟨a.continuous.max b.continuous,?_⟩
  rcases le_total (u w) (v w) with h|h
  · obtain ⟨f,hf,eq,le⟩ := b.touch
    exact ⟨f,hf,eq.trans (max_eq_right h).symm,le.mono fun _ hx => hx.trans (le_max_right ..)⟩
  obtain ⟨f,hf,eq,le⟩ := a.touch
  exact ⟨f,hf,eq.trans (max_eq_left h).symm,le.mono fun _ hx => hx.trans (le_max_left ..)⟩

theorem sup' {ι : Type*} {s : Finset ι} (ne : s.Nonempty) {f : ι → ℂ → ℝ}
    (h : ∀ i ∈ s, SupportedAt (f i) w) :
    SupportedAt (fun z => s.sup' ne fun i => f i z) w := by
  obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup' ne (fun i => f i w)
  obtain ⟨g,hg,ge,le⟩ := (h i hi).touch
  exact ⟨ContinuousAt.finset_sup'_apply ne (fun j hj => (h j hj).continuous),g,hg,ge.trans eq.symm,
    le.mono fun z hz => hz.trans (Finset.le_sup' (fun j => f j z) hi)⟩

/-- Rotating to the positive axis avoids a branch-cut hypothesis. -/
theorem log_norm {f : ℂ → ℂ} (h : AnalyticAt ℂ f w) (nz : f w ≠ 0) :
    SupportedAt (fun z => Real.log ‖f z‖) w := by
  let g (z : ℂ) := Complex.log (f z / f w) + (Real.log ‖f w‖ : ℂ)
  have an : AnalyticAt ℂ g w :=
    ((h.div analyticAt_const nz).clog (by simp [nz])).add analyticAt_const
  have eq : (fun z => (g z).re) =ᶠ[𝓝 w] fun z => Real.log ‖f z‖ := by
    filter_upwards [h.continuousAt.eventually_ne nz] with z hz
    simp only [g,Complex.add_re,Complex.log_re,Complex.ofReal_re,norm_div,
      Real.log_div (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr nz),sub_add_cancel]
  exact ⟨(Complex.continuous_re.continuousAt.comp an.continuousAt).congr eq,
    g,an,eq.self_of_nhds,eq.mono fun _ e => e.le⟩

end SupportedAt

end
end Max.Hypotheses.PolyMax.Annulus
