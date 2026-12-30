import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Topology

/-! # Null zero sets off finitely many poles

Almost every line through a point where the function is nonzero avoids
the poles. The identity theorem on these lines and Fubini give the result
in space. No condition is imposed on the values at the poles.
-/

namespace Max.Hypotheses.PolyMax

open Filter Topology Set MeasureTheory

set_option autoImplicit false

private theorem ae_line_avoids {a : Space} {s : Set Space} (hs : s.Finite)
    (ha : a ∉ s) : ∀ᵐ v ∂volume, ∀ t : ℝ, a + t • v ∉ s := by
  have avoid : ∀ᵐ v ∂volume, ∀ p ∈ s, v ∉ ℝ ∙ (p - a) := by
    refine (ae_ball_iff hs.countable).mpr fun p hp => ?_
    have proper : ℝ ∙ (p - a) ≠ ⊤ := by
      have ne : p - a ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hp ha)
      have dim := finrank_span_singleton (K := ℝ) ne
      intro eq
      rw [eq] at dim
      simp [Space] at dim
    exact measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_submodule volume _ proper)
  filter_upwards [avoid] with v hv t ht
  have nz : t ≠ 0 := fun e => ha (by simpa [e] using ht)
  apply hv _ ht
  exact Submodule.mem_span_singleton.mpr ⟨t⁻¹,by rw [add_sub_cancel_left, inv_smul_smul₀ nz]⟩

/-- A real analytic scalar function off finitely many points has null zero
set provided that it is nonzero at one point of its analytic domain. -/
theorem ae_ne_zero_of_analytic {f : Space → ℝ} {s : Set Space} (hs : s.Finite)
    (analytic : ∀ x ∉ s, AnalyticAt ℝ f x) {a : Space} (ha : a ∉ s) (nz : f a ≠ 0) :
    ∀ᵐ x ∂volume, f x ≠ 0 := by
  let U := {x | x ∉ s ∧ f x ≠ 0}
  have op : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    exact inter_mem (hs.isClosed.isOpen_compl.mem_nhds hx.1)
      ((analytic x hx.1).continuousAt.eventually_ne hx.2)
  have measurable : MeasurableSet {p : Space × ℝ | a + p.2 • p.1 ∈ U} :=
    (op.preimage (show Continuous (fun p : Space × ℝ => a + p.2 • p.1) by fun_prop)).measurableSet
  have lines : ∀ᵐ v ∂volume, ∀ᵐ t : ℝ ∂volume, a + t • v ∈ U := by
    filter_upwards [ae_line_avoids hs ha] with v hv
    let g (t : ℝ) := f (a + t • v)
    have ag : AnalyticOnNhd ℝ g univ := by
      intro t _
      exact (analytic _ (hv t)).comp (f := fun r : ℝ => a + r • v)
        (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
    have nonzero := (ag.eqOn_zero_or_eventually_ne_zero_of_preconnected
      isPreconnected_univ).resolve_left (fun eq => nz (by simpa [g] using eq (mem_univ 0)))
    have bound : ae (volume : Measure ℝ) ≤ codiscreteWithin (univ : Set ℝ) := by
      simpa using (ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ)
    exact (nonzero.filter_mono bound).mono fun t ht => ⟨hv t,ht⟩
  have slices : ∀ᵐ t : ℝ ∂volume, ∀ᵐ v ∂volume, a + t • v ∈ U :=
    (Measure.ae_ae_comm (p := fun v t => a + t • v ∈ U) measurable).mp lines
  obtain ⟨t,ht,h⟩ := ((volume.ae_ne (0 : ℝ)).and slices).exists
  have inv := (volume.quasiMeasurePreserving_smul (inv_ne_zero ht)).comp
    (quasiMeasurePreserving_add_left volume (-a))
  filter_upwards [inv.ae h] with x hx
  simpa only [Function.comp_apply, smul_inv_smul₀ ht, add_neg_cancel_left] using hx.2

end Max.Hypotheses.PolyMax
