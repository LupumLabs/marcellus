import Max.Hypotheses.PolyMax.ComplexRoots.Removal
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville

/-! # Removing a possible simple pole by reflection -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology

set_option autoImplicit false
noncomputable section

variable {f : ℂ → ℂ} {A : ℂ → ℝ} {R L : ℝ}

private theorem extend (good : ∀ᶠ z in cofinite, AnalyticAt ℂ f z)
    (cont : Continuous A) (bound : ∀ᶠ z in cofinite, ‖f z‖ ≤ A z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, ContinuousAt f z → g z = f z := by
  refine ⟨ComplexRoots.Removal.fill f,fun z => ?_,fun _ h => ComplexRoots.Removal.fill_eq h⟩
  have window : ∀ᶠ w in 𝓝[≠] z, ‖f w‖ ≤ A z + 1 := by
    filter_upwards [bound.filter_mono (nhdsNE_le_cofinite z),
      (cont.continuousAt.eventually (gt_mem_nhds (lt_add_one (A z)))).filter_mono
        nhdsWithin_le_nhds] with w hw lt using hw.trans lt.le
  exact (ComplexRoots.Removal.remove (good.filter_mono (nhdsNE_le_cofinite z))
    window).1.differentiableAt

theorem bounded_constant (good : ∀ᶠ z in cofinite, AnalyticAt ℂ f z)
    (bound : ∀ᶠ z in cofinite, ‖f z‖ ≤ L)
    {u v : ℂ} (hu : ContinuousAt f u) (hv : ContinuousAt f v) : f u = f v := by
  obtain ⟨g,dg,same⟩ := extend good continuous_const bound
  have le : Bornology.IsBounded (Set.range g) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨L,?_⟩
    rintro _ ⟨x,rfl⟩
    apply le_of_tendsto ((dg.continuous.norm.continuousAt (x := x)).continuousWithinAt.tendsto
      (s := {x}ᶜ))
    filter_upwards [(good.and bound).filter_mono (nhdsNE_le_cofinite x)] with w hw
    rw [same w hw.1.continuousAt]
    exact hw.2
  rw [← same _ hu,← same _ hv]
  exact dg.apply_eq_apply_of_bounded le _ _

/-- The total has at most a simple pole. Its odd part grows at most
as an inverse square root, so the residue is zero. -/
structure Reflected (f : ℂ → ℂ) : Prop where
  regular : ∀ᶠ z in cofinite, AnalyticAt ℂ f z
  majorant : ∃ A B : ℂ → ℝ, Continuous A ∧ Continuous B ∧
    ∀ᶠ z in cofinite, ‖f z * z‖ ≤ A z ∧ ‖(f z - f (-z)) * z‖^2 ≤ B z * ‖z‖

theorem Reflected.entire (h : Reflected f) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z ≠ 0, ContinuousAt f z → g z = f z := by
  obtain ⟨A,B,ca,cb,le⟩ := h.majorant
  obtain ⟨g,dg,agree⟩ := extend (f := fun z => f z * z)
    (h.regular.mono fun _ hz => hz.mul analyticAt_id) ca (le.mono fun _ hz => hz.1)
  have zero : g 0 = 0 := by
    have ne : ∀ᶠ z in cofinite, AnalyticAt ℂ f (-z) :=
      (show Function.Injective (fun z : ℂ => -z) from neg_injective).tendsto_cofinite.eventually h.regular
    have ct : Continuous (fun z => ‖g z + g (-z)‖^2) := by
      have := dg.continuous
      fun_prop
    have l := (nhdsNE_le_cofinite (0:ℂ))
    have small : ‖g 0 + g (-0)‖^2 ≤ B 0 * ‖(0:ℂ)‖ := by
      apply le_of_tendsto_of_tendsto
        (ct.continuousAt.continuousWithinAt.tendsto (s := {(0:ℂ)}ᶜ))
        ((cb.mul continuous_norm).continuousAt.continuousWithinAt.tendsto)
      filter_upwards [le.filter_mono l,ne.filter_mono l,h.regular.filter_mono l] with z hz hm hp
      change ‖g z + g (-z)‖^2 ≤ B z * ‖z‖
      rw [agree z (hp.continuousAt.mul continuousAt_id),
        agree (-z) (hm.continuousAt.mul continuousAt_id),mul_neg,← sub_eq_add_neg,← sub_mul]
      exact hz.2
    simpa [← two_mul] using (sq_nonneg _).antisymm' (by simpa using small : ‖g 0+g 0‖^2 ≤ 0)
  refine ⟨dslope g 0,differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope univ_mem).mpr dg.differentiableOn),?_⟩
  intro z hz hf
  rw [dslope_of_ne _ hz,slope_def_field,zero,sub_zero,sub_zero,
    agree z (hf.mul continuousAt_id),mul_div_cancel_right₀ _ hz]

theorem Reflected.inside (h : Reflected f) (hr : 0 < R)
    (bound : ∀ᶠ z in cofinite, R ≤ ‖z‖ → ‖z‖ ≤ 2*R → ‖f z‖ ≤ L)
    {v : ℂ} (hv : v ≠ 0) (cv : ContinuousAt f v) (small : ‖v‖ ≤ R) :
    ‖f v‖ ≤ L := by
  obtain ⟨g,dg,same⟩ := h.entire
  rw [← same _ hv cv]
  have rad : 0 < 3*R/2 := by linarith
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball 0 (3*R/2))
    Metric.isBounded_ball ⟨dg.differentiableOn,dg.continuous.continuousOn⟩ ?_
    (subset_closure (by rw [Metric.mem_ball,dist_zero_right]; linarith))
  intro z hz
  rw [frontier_ball _ rad.ne',Metric.mem_sphere,dist_zero_right] at hz
  have l := nhdsNE_le_cofinite z
  apply le_of_tendsto ((dg.continuous.norm.continuousAt (x := z)).continuousWithinAt.tendsto
    (s := {z}ᶜ))
  have lt : ∀ᶠ w in 𝓝 z, R < ‖w‖ ∧ ‖w‖ < 2*R :=
    (continuous_norm.continuousAt (x := z)).eventually
      (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [h.regular.filter_mono l,bound.filter_mono l,
    lt.filter_mono nhdsWithin_le_nhds] with w hw b ⟨lo,hi⟩
  rw [same _ (norm_pos_iff.mp (hr.trans lo)) hw.continuousAt]
  exact b lo.le hi.le

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
