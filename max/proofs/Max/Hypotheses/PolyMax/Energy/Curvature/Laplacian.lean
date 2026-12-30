import Max.Hypotheses.PolyMax.Energy.Curvature.Divergence
import Max.Hypotheses.PolyMax.Energy.Derivative
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # Laplacians of powers of the field magnitude -/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Filter Topology Curvature Laplacian
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

theorem laplacian_gradient {f : Space → ℝ} {g : Space → Space}
    (hg : ∀ᶠ y in 𝓝 x, HasGradientAt f (g y) y) (diff : DifferentiableAt ℝ g x) :
    (Δ f) x = tr (fderiv ℝ g x).toLinearMap := by
  have eq : fderiv ℝ f =ᶠ[𝓝 x] (innerSL ℝ) ∘ g :=
    hg.mono fun _ h => h.hasFDerivAt.fderiv
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f e,
    LinearMap.trace_eq_sum_inner _ e]
  refine Finset.sum_congr rfl fun i _ => ?_
  have d := (innerSL ℝ (E := Space)).hasFDerivAt.comp x diff.hasFDerivAt
  rw [iteratedFDeriv_two_apply, (d.congr_of_eventuallyEq eq).fderiv]
  change ⟪fderiv ℝ g x (e i), e i⟫ = ⟪e i, fderiv ℝ g x (e i)⟫
  rw [real_inner_comm]

private theorem regular_near (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0) :
    ∀ᶠ y in 𝓝 x, (∀ i, y ≠ p i) ∧ field p q y ≠ 0 :=
  (eventually_all.mpr fun i => eventually_ne_nhds (away i)).and
    ((analyticAt_field away q).continuousAt.eventually_ne nz)

theorem laplacian_neg_log (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0) :
    (Δ fun y => -Real.log ‖field p q y‖) x = 2 * gaussian p q x := by
  rw [laplacian_gradient ((regular_near away nz).mono (fun _ h => level_gradient h.1 h.2))
    (diff_level away nz), divergence_level away nz]

theorem gradient_norm_rpow (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0) (a : ℝ) :
    HasGradientAt (fun y => ‖field p q y‖ ^ a) ((-a * ‖field p q x‖ ^ a) • level p q x) x := by
  have eq : (fun y => ‖field p q y‖ ^ a) =ᶠ[𝓝 x]
      fun y => Real.exp (-a * -Real.log ‖field p q y‖) := by
    filter_upwards [(analyticAt_field away q).continuousAt.eventually_ne nz] with y hy
    rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hy), neg_mul_neg, mul_comm]
  have h := ((level_gradient away nz).hasFDerivAt.const_mul (-a)).exp.congr_of_eventuallyEq eq
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul,
    neg_mul_neg, Real.rpow_def_of_pos (norm_pos_iff.mpr nz)]
  rw [mul_comm a]
  ring

theorem laplacian_norm_rpow (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0) (a : ℝ) :
    (Δ fun y => ‖field p q y‖ ^ a) x =
      a * ‖field p q x‖ ^ a * (a * ‖level p q x‖ ^ 2 - 2 * gaussian p q x) := by
  have d := ((gradient_norm_rpow away nz a).hasFDerivAt.const_mul (-a)).fun_smul
    (diff_level away nz).hasFDerivAt
  rw [laplacian_gradient ((regular_near away nz).mono (fun _ h => gradient_norm_rpow h.1 h.2 a))
    d.differentiableAt, d.fderiv]
  let b := -a * ‖field p q x‖ ^ a
  change tr (b • (fderiv ℝ (level p q) x).toLinearMap +
    ((-a) • (innerₗ Space (b • level p q x))).smulRight (level p q x)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight, LinearMap.smul_apply,
    divergence_level away nz, smul_eq_mul, smul_eq_mul]
  change b * (2 * gaussian p q x) + -a * ⟪b • level p q x, level p q x⟫ = _
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  unfold b
  ring

end
end Max.Hypotheses.PolyMax.Energy
