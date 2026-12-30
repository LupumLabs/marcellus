import Max.Hypotheses.PolyMax.Energy.Curvature.Shape
import Max.Hypotheses.PolyMax.Energy.Gradient
import Max.Hypotheses.Electrostatics.Kelvin

/-! # The unit field as normal to a Coulomb equipotential -/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Filter Topology Curvature
open scoped RealInnerProductSpace Gradient

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- Use the normal pointing in the direction of decreasing potential. -/
def normal (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Space :=
  ‖field p q x‖⁻¹ • field p q x

def normalized (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : End :=
  ‖field p q x‖⁻¹ • (fderiv ℝ (field p q) x).toLinearMap

/-- Ambient extension of the differential of the unit normal on tangent vectors. -/
def shape (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : End :=
  compress (normal p q x) (normalized p q x)

/-- Gaussian curvature, expressed as the determinant on the tangent plane. -/
def gaussian (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℝ :=
  second (shape p q x)

theorem potential_gradient (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    HasGradientAt (Kelvin.potential p q) (-(field p q x)) x := by
  have term (i : Fin n) :
      HasFDerivAt (fun y => q i / dist y (p i))
        (innerSL ℝ (-(weight p q x i • (x - p i)))) x := by
    have ne := (dist_pos.mpr (away i)).ne'
    have d := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (p i)).norm_sq
    have r := d.sqrt (by simpa [id_eq, ← dist_eq_norm] using pow_ne_zero 2 ne)
    simp only [id_eq, Real.sqrt_sq dist_nonneg, ← dist_eq_norm] at r
    have h := (hasDerivAt_const (dist x (p i)) (q i)).div (hasDerivAt_id' _) ne
    convert! h.comp_hasFDerivAt x r using 1
    apply ContinuousLinearMap.ext
    intro v
    simp [weight]
    field_simp
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => term i) using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [field]

theorem normal_unit (nz : field p q x ≠ 0) : ‖normal p q x‖ = 1 := by
  simp [normal, norm_smul, nz]

theorem normalized_symm (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    (normalized p q x).IsSymmetric := by
  have h : (fderiv ℝ (field p q) x).toLinearMap.IsSymmetric := symmetric_fderiv_field away q
  exact h.smul (by simp)

theorem normalized_trace (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    tr (normalized p q x) = 0 := by
  rw [normalized, map_smul, trace_fderiv_field away, smul_zero]

theorem level_eq_normalized (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    level p q x = -normalized p q x (normal p q x) := by
  simp only [level, normalized, normal, fderiv_field away, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, map_smul, smul_smul, mul_inv_rev, sq, neg_smul]

theorem normal_deriv (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0) :
    (fderiv ℝ (normal p q) x).toLinearMap = tangent (normal p q x) * normalized p q x := by
  have d := (level_gradient away nz).hasFDerivAt.exp.fun_smul
    (analyticAt_field away q).differentiableAt.hasFDerivAt
  have eq : normal p q =ᶠ[𝓝 x] fun y => Real.exp (-Real.log ‖field p q y‖) • field p q y := by
    filter_upwards [(analyticAt_field away q).continuousAt.eventually_ne nz] with y hy
    rw [normal, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hy)]
  rw [(d.congr_of_eventuallyEq eq).fderiv]
  apply LinearMap.ext
  intro v
  rw [Module.End.mul_apply, tangent_apply, ← normalized_symm q away, ← neg_eq_iff_eq_neg.mpr
    (level_eq_normalized q away), inner_neg_left, neg_smul, sub_neg_eq_add]
  simp only [ContinuousLinearMap.coe_coe, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr nz),
    InnerProductSpace.toDual_apply_apply, normalized, normal, LinearMap.smul_apply, smul_smul, smul_eq_mul]
  rw [mul_comm]

theorem shape_self (nz : field p q x ≠ 0) : shape p q x (normal p q x) = 0 :=
  compress_self (normal_unit nz) _

theorem shape_symm (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    (shape p q x).IsSymmetric := compress_symm _ (normalized_symm q away)

theorem shape_apply (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0)
    {w : Space} (hw : ⟪normal p q x, w⟫ = 0) :
    shape p q x w = fderiv ℝ (normal p q) x w := by
  change _ = (fderiv ℝ (normal p q) x).toLinearMap w
  rw [normal_deriv away nz, shape, compress, Module.End.mul_apply, tangent_eq hw]

theorem gaussian_eq_det (nz : field p q x ≠ 0) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (he : e 2 = normal p q x) :
    gaussian p q x = ⟪e 0, shape p q x (e 0)⟫ * ⟪e 1, shape p q x (e 1)⟫ -
      ⟪e 0, shape p q x (e 1)⟫ * ⟪e 1, shape p q x (e 0)⟫ :=
  second_eq_det e (by rw [he, shape_self nz])

end
end Max.Hypotheses.PolyMax.Energy
