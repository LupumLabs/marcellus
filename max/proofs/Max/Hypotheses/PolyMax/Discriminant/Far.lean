import Max.Hypotheses.PolyMax.Discrete.Dilation
import Max.Hypotheses.PolyMax.Discriminant.ThroughSite
import Max.Hypotheses.PolyMax.Splitting.Coulomb

/-! # The critical locus at infinity

The rescaled determinant converges uniformly over directions. For
nonzero total strength the critical locus cannot escape to infinity.
-/

namespace Max.Hypotheses.PolyMax.Discriminant

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem far_limit (p : Fin n → Space) (q : Fin n → ℝ) :
    Tendsto (fun x => ‖x‖ ^ 9 * (fderiv ℝ (field p q) x).det)
      (cocompact Space) (𝓝 (-2 * (∑ i, q i) ^ 3)) := by
  refine tendsto_def.mpr fun S hs => ?_
  have small : ∀ᶠ t : ℝ in 𝓝 0, ∀ u ∈ Metric.sphere (0:Space) 1,
      (jacobian (t • p) q u).det ∈ S := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro u hu
    have one : ‖u‖ = 1 := by simpa using hu
    have c := ContinuousLinearMap.continuous_det.continuousAt.comp
      (scaled_jacobian_continuousAt p q one)
    apply c.eventually
    rwa [← collapsed_det p q one] at hs
  have away : ∀ᶠ x in cocompact Space, ∀ i, x ≠ p i :=
    mem_cocompact.mpr ⟨Set.range p, (Set.finite_range p).isCompact,
      fun _ h i e => h ⟨i, e.symm⟩⟩
  have large := (tendsto_norm_cocompact_atTop (E := Space))
  filter_upwards [away, large.eventually (eventually_gt_atTop 0),
    large.inv_tendsto_atTop.eventually small] with x off pos h
  change 0 < ‖x‖ at pos
  let u := ‖x‖⁻¹ • x
  have hu : u ∈ Metric.sphere (0:Space) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ pos.ne']
  have eq : ‖x‖ ^ 3 • fderiv ℝ (field p q) x = jacobian (‖x‖⁻¹ • p) q u := by
    rw [fderiv_field off, ← unscale_jacobian p q x (inv_pos.mpr pos), smul_smul,
      inv_pow, mul_inv_cancel₀ (pow_ne_zero _ pos.ne'), one_smul]
  have hit : (jacobian (‖x‖⁻¹ • p) q u).det ∈ S := h u hu
  rw [← eq] at hit
  change LinearMap.det (‖x‖ ^ 3 • (fderiv ℝ (field p q) x).toLinearMap) ∈ S at hit
  rw [LinearMap.det_smul, show Module.finrank ℝ Space = 3 by simp [Space], ← pow_mul] at hit
  exact hit

theorem critical_closed (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    IsClosed {x | critical p q x} := by
  apply isClosed_iff_frequently.mpr
  intro x hx
  have off (i) : x ≠ p i := by
    rintro rfl
    exact hx (excludes_pole hp i (hq i))
  refine ⟨off, ?_⟩
  have c := ContinuousLinearMap.continuous_det.continuousAt.comp
    (analyticAt_field off q).fderiv.continuousAt
  by_contra nz
  obtain ⟨y, hy, ne⟩ := (hx.and_eventually (c.eventually_ne nz)).exists
  exact ne hy.2

theorem critical_compact (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) :
    IsCompact {x | critical p q x} := by
  have nz : -2 * (∑ i, q i) ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ mass)
  obtain ⟨K, compact, off⟩ := mem_cocompact.mp ((far_limit p q).eventually_ne nz)
  refine compact.of_isClosed_subset (critical_closed hp hq) ?_
  intro x hx
  by_contra h
  exact off h (by rw [hx.2, mul_zero])

end
end Max.Hypotheses.PolyMax.Discriminant
