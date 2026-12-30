import Max.Hypotheses.PolyMax.Energy.Curvature.Normal
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Divergence of the logarithmic level map

The third derivatives of the Coulomb potential contribute the derivative
of the identically zero trace. The remaining quadratic expression is
twice the Gaussian curvature.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Filter Topology Curvature
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

private theorem trace_deriv (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) (v : Space) :
    tr (fderiv ℝ (fderiv ℝ (field p q)) x v).toLinearMap = 0 := by
  let T : (Space →L[ℝ] Space) →ₗ[ℝ] ℝ := tr.comp (ContinuousLinearMap.coeLM ℝ)
  let L : (Space →L[ℝ] Space) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap T
  have h := L.hasFDerivAt.comp x (analyticAt_field away q).fderiv.differentiableAt.hasFDerivAt
  have eq : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x] L ∘ fderiv ℝ (field p q) := by
    filter_upwards [eventually_all.mpr fun i => eventually_ne_nhds (away i)] with y hy
    exact (trace_fderiv_field hy q).symm
  exact DFunLike.congr_fun ((h.congr_of_eventuallyEq eq).unique
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x)) v

theorem level_derivative_formula (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0) :
    (fderiv ℝ (level p q) x).toLinearMap =
      (2 : ℝ) • (innerₗ Space (level p q x)).smulRight (level p q x) -
        (normalized p q x ^ 2 + (‖field p q x‖ ^ 2)⁻¹ •
          (fderiv ℝ (fderiv ℝ (field p q)) x (field p q x)).toLinearMap) := by
  have an := analyticAt_field away q
  have da := an.fderiv.differentiableAt.hasFDerivAt.clm_apply an.differentiableAt.hasFDerivAt
  have dg := (level_gradient away nz).hasFDerivAt.exp.pow 2
  have d := (dg.fun_smul da).neg
  have eq : level p q =ᶠ[𝓝 x] fun y =>
      -(Real.exp (-Real.log ‖field p q y‖) ^ 2 • fderiv ℝ (field p q) y (field p q y)) := by
    filter_upwards [an.continuousAt.eventually_ne nz,
      eventually_all.mpr fun i => eventually_ne_nhds (away i)] with y hy off
    rw [level, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hy), inv_pow, neg_smul, fderiv_field off]
  have val : level p q x = -((‖field p q x‖ ^ 2)⁻¹ • fderiv ℝ (field p q) x (field p q x)) := by
    rw [level, neg_smul, fderiv_field away]
  rw [(d.congr_of_eventuallyEq eq).fderiv]
  apply LinearMap.ext
  intro v
  have sym := an.contDiffAt.isSymmSndFDerivAt_of_omega.eq v (field p q x)
  simp only [normalized, ContinuousLinearMap.coe_coe, neg_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, InnerProductSpace.toDual_apply_apply, sym, Real.exp_neg,
    Real.exp_log (norm_pos_iff.mpr nz), LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, LinearMap.add_apply, sq, Module.End.mul_apply, map_smul,
    Nat.reduceSub, pow_one, two_smul, smul_eq_mul, mul_inv_rev,
    show ∀ u v : Space, innerₗ Space u v = ⟪u, v⟫ from fun _ _ => rfl, val]
  module

/-- At every regular point of the potential, div(−∇ log ‖F‖) = 2K. -/
theorem divergence_level (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0) :
    LinearMap.trace ℝ Space (fderiv ℝ (level p q) x).toLinearMap = 2 * gaussian p q x := by
  rw [level_derivative_formula away nz, map_sub, map_smul, LinearMap.trace_smulRight,
    map_add, map_smul, trace_deriv q away, smul_zero, add_zero, smul_eq_mul]
  change 2 * ⟪level p q x, level p q x⟫ - tr (normalized p q x ^ 2) = _
  rw [real_inner_self_eq_norm_sq, level_eq_normalized q away, norm_neg, gaussian, shape,
    second_compress (normal_unit nz) (normalized_symm q away) (normalized_trace q away)]

end
end Max.Hypotheses.PolyMax.Energy
