import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Simultaneously separating the coordinate projections

A half turn about a generic axis separates every pair of sites in every
coordinate. Clearing the denominator in the reflection formula gives one
nonzero quadratic form per pair and coordinate.
-/

namespace Max.Hypotheses.PolyMax.Packing.Rotation

open Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private def form (d : Space) (k : Fin 3) (w : Space) : ℝ :=
  2 * ⟪w,d⟫ * w k - ⟪w,w⟫ * d k

private theorem form_analytic (d : Space) (k : Fin 3) :
    AnalyticOnNhd ℝ (form d k) Set.univ := by
  intro w _
  apply ContDiffAt.analyticAt
  unfold form
  have proj : ContDiffAt ℝ ⊤ (fun z : Space => z k) w :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) k).contDiff.contDiffAt
  exact ((contDiffAt_const.mul (contDiffAt_id.inner ℝ contDiffAt_const)).mul proj).sub
    ((contDiffAt_id.inner ℝ contDiffAt_id).mul contDiffAt_const)

private theorem form_dense {d : Space} (hd : d ≠ 0) (k : Fin 3) :
    Dense {w | form d k w ≠ 0} := by
  have nz : ∃ w, form d k w ≠ 0 := by
    have pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
    by_cases zero : d k = 0
    · refine ⟨d + EuclideanSpace.single k 1, ?_⟩
      simp [form, zero, inner_add_left, EuclideanSpace.inner_single_left, pos.ne']
    refine ⟨d, ?_⟩
    rw [form, real_inner_self_eq_norm_sq]
    convert mul_ne_zero pos.ne' zero using 1
    ring
  intro w
  rw [mem_closure_iff_frequently]
  intro h
  have ev : form d k =ᶠ[𝓝 w] fun _ => 0 := h.mono fun _ a => not_not.mp a
  obtain ⟨z, hz⟩ := nz
  exact hz (congrFun ((form_analytic d k).eq_of_eventuallyEq analyticOnNhd_const ev) z)

/-- A single orthogonal change of frame works for all coordinate lines. -/
theorem exists_frame {ι : Type*} [Countable ι] {p : ι → Space} (hp : Function.Injective p) :
    ∃ R : Space ≃ₗᵢ[ℝ] Space, ∀ k, Function.Injective (fun i => R (p i) k) := by
  let A := {a : ι × ι // a.1 ≠ a.2} × Fin 3
  let d (a : A) := p a.1.val.1 - p a.1.val.2
  let U (a : A) := {w | form (d a) a.2 w ≠ 0}
  have dense : Dense (⋂ a, U a) := by
    refine dense_iInter_of_isOpen (fun a => isOpen_ne_fun ?_ continuous_const)
      (fun a => form_dense (sub_ne_zero.mpr (hp.ne a.1.property)) _)
    exact continuous_iff_continuousAt.mpr fun w => (form_analytic _ _ w trivial).continuousAt
  obtain ⟨w, hw⟩ := dense.nonempty
  refine ⟨(ℝ ∙ w).reflection, fun k i j he => ?_⟩
  by_contra ne
  have nz : form (p i - p j) k w ≠ 0 :=
    Set.mem_iInter.mp hw (⟨(i,j), ne⟩, k)
  have nonzero : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (by
    rintro rfl
    simp [form] at nz)
  have zero : (ℝ ∙ w).reflection (p i - p j) k = 0 := by
    rw [map_sub, PiLp.sub_apply, sub_eq_zero]
    exact he
  rw [Submodule.reflection_singleton_apply, two_smul] at zero
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    RCLike.ofReal_real_eq_id, id_eq] at zero
  apply nz
  rw [form, real_inner_self_eq_norm_sq, PiLp.sub_apply]
  field_simp at zero
  linarith only [zero]

end
end Max.Hypotheses.PolyMax.Packing.Rotation
