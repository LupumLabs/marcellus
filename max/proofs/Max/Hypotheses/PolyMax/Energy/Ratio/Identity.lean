import Max.Hypotheses.PolyMax.Energy.Curvature

/-! # The field magnitude divided by the potential

Where the potential V and field F are nonzero, the derivative of
ρ = ‖F‖ / V is ρ times F/V − L. Taking the divergence and completing
the square gives the sharp pointwise identity.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Filter Topology Laplacian
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

def ratio (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℝ :=
  ‖field p q x‖ / Kelvin.potential p q x

def defect (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℝ :=
  ‖level p q x‖ ^ 2 - 4 * gaussian p q x

theorem potential_pos [NeZero n] (hq : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    0 < Kelvin.potential p q x :=
  Finset.sum_pos (fun i _ => div_pos (hq i) (dist_pos.mpr (away i))) Finset.univ_nonempty

theorem ratio_nonneg (p : Fin n → Space) (hq : ∀ i, 0 < q i) (x : Space) :
    0 ≤ ratio p q x :=
  div_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => div_nonneg (hq i).le dist_nonneg)

theorem defect_nonneg (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0) :
    0 ≤ defect p q x := by
  unfold defect
  linarith [gaussian_le away nz]

theorem ratio_continuousAt (away : ∀ i, x ≠ p i) (hv : Kelvin.potential p q x ≠ 0) :
    ContinuousAt (ratio p q) x :=
  (analyticAt_field away q).continuousAt.norm.div
    (potential_gradient q away).differentiableAt.continuousAt hv

namespace Ratio

def slope (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Space :=
  (Kelvin.potential p q x)⁻¹ • field p q x - level p q x

theorem trace_smul {f : Space → ℝ} {v : Space} {g : Space → Space}
    (hf : HasGradientAt f v x) (hg : DifferentiableAt ℝ g x) :
    Curvature.tr (fderiv ℝ (fun y => f y • g y) x).toLinearMap =
      f x * Curvature.tr (fderiv ℝ g x).toLinearMap + ⟪v,g x⟫ := by
  rw [(hf.hasFDerivAt.fun_smul hg.hasFDerivAt).fderiv]
  change Curvature.tr (f x • (fderiv ℝ g x).toLinearMap + (innerₗ Space v).smulRight (g x)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight]
  rfl

private theorem inverse_gradient (away : ∀ i, x ≠ p i) (hv : Kelvin.potential p q x ≠ 0) :
    HasGradientAt (fun y => (Kelvin.potential p q y)⁻¹)
      (((Kelvin.potential p q x)⁻¹)^2 • field p q x) x := by
  have d := (hasDerivAt_inv hv).comp_hasFDerivAt x (potential_gradient q away).hasFDerivAt
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! d using 1
  ext v
  simp

theorem gradient (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0) (hv : Kelvin.potential p q x ≠ 0) :
    HasGradientAt (ratio p q) (ratio p q x • slope p q x) x := by
  have hn := gradient_norm_rpow away nz 1
  simp only [Real.rpow_one] at hn
  have d := hn.hasFDerivAt.fun_mul (inverse_gradient away hv).hasFDerivAt
  apply hasGradientAt_iff_hasFDerivAt.mpr
  simp only [ratio, div_eq_mul_inv]
  convert! d using 1
  ext v
  simp only [slope, real_inner_smul_left, InnerProductSpace.toDual_apply_apply,
    inner_sub_left, add_apply, smul_apply, smul_eq_mul]
  ring

theorem diff_slope (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0)
    (hv : Kelvin.potential p q x ≠ 0) : DifferentiableAt ℝ (slope p q) x :=
  ((inverse_gradient away hv).differentiableAt.smul (analyticAt_field away q).differentiableAt).sub
    (diff_level away nz)

private theorem trace_slope (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0)
    (hv : Kelvin.potential p q x ≠ 0) :
    Curvature.tr (fderiv ℝ (slope p q) x).toLinearMap =
      ((Kelvin.potential p q x)⁻¹)^2 * ‖field p q x‖^2 - 2 * gaussian p q x := by
  have df := (analyticAt_field away q).differentiableAt
  have inv := inverse_gradient away hv
  have D : DifferentiableAt ℝ (fun y => (Kelvin.potential p q y)⁻¹ • field p q y) x :=
    inv.differentiableAt.smul df
  unfold slope
  rw [(D.hasFDerivAt.fun_sub (diff_level away nz).hasFDerivAt).fderiv,
    ContinuousLinearMap.toLinearMap_sub, map_sub, divergence_level away nz,
    trace_smul inv df, trace_fderiv_field away q, mul_zero, zero_add,
    real_inner_smul_left, real_inner_self_eq_norm_sq]

theorem regular_near (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0)
    (hv : Kelvin.potential p q x ≠ 0) :
    ∀ᶠ y in 𝓝 x, domain p q y ∧ Kelvin.potential p q y ≠ 0 :=
  Eventually.and ((domain_open p q).mem_nhds ⟨away,nz⟩)
    ((potential_gradient q away).differentiableAt.continuousAt.eventually_ne hv)

end Ratio

theorem laplacian_ratio (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0)
    (hv : Kelvin.potential p q x ≠ 0) :
    (Δ (ratio p q)) x = ratio p q x *
      (defect p q x + ‖level p q x - (2 / Kelvin.potential p q x) • field p q x‖^2) / 2 := by
  have hg := Ratio.gradient away nz hv
  have hd := Ratio.diff_slope away nz hv
  rw [laplacian_gradient ((Ratio.regular_near away nz hv).mono
    (fun _ h => Ratio.gradient h.1.1 h.1.2 h.2)) (hg.differentiableAt.smul hd),
    Ratio.trace_smul hg hd, Ratio.trace_slope away nz hv, real_inner_smul_left,
    real_inner_self_eq_norm_sq, Ratio.slope, defect, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm (level p q x) (field p q x)]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_eq_mul_inv]
  ring

theorem ratio_defect_le_laplacian (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0)
    (hv : 0 < Kelvin.potential p q x) :
    ratio p q x * defect p q x / 2 ≤ (Δ (ratio p q)) x := by
  rw [laplacian_ratio away nz hv.ne']
  have pos : 0 ≤ ratio p q x := div_nonneg (norm_nonneg _) hv.le
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) pos) (by norm_num)

theorem laplacian_ratio_nonneg (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0)
    (hv : 0 < Kelvin.potential p q x) : 0 ≤ (Δ (ratio p q)) x :=
  le_trans (div_nonneg (mul_nonneg (div_nonneg (norm_nonneg _) hv.le)
    (defect_nonneg away nz)) (by norm_num)) (ratio_defect_le_laplacian away nz hv)

end
end Max.Hypotheses.PolyMax.Energy
