import Max.Hypotheses.PolyMax.Energy.Scale.Basic

/-! # First derivatives of inverse distance moments

The vector moment divided by the scalar moment is the normalized
negative logarithmic derivative, after removing the order factor.
Its divergence will determine both Laplacians.
-/

namespace Max.Hypotheses.PolyMax.Energy.Scale

open Electrostatics MeasureTheory Filter Metric Topology Laplacian
open scoped Real RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {R : ℝ}

/-- The radial vector moment at inverse distance order `k`. -/
def radial (k : ℕ) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Space :=
  ∑ i, (q i / dist x (p i) ^ (k+2)) • (x - p i)

/-- Average of the inverse radial vectors with weights of order `k`. -/
def axis (k : ℕ) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Space :=
  (moment k p q x)⁻¹ • radial k p q x

private theorem term_grad (k : ℕ) (a : ℝ) (ne : x ≠ y) :
    HasGradientAt (fun z => a / dist z y ^ k)
      ((-(k : ℝ) * (a / dist x y ^ (k+2))) • (x - y)) x := by
  have h := dist_ne_zero.mpr ne
  have d := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq
  have r := d.sqrt (by simpa [id_eq, ← dist_eq_norm] using pow_ne_zero 2 h)
  simp only [id_eq, Real.sqrt_sq dist_nonneg, ← dist_eq_norm] at r
  have b := (hasDerivAt_const (dist x y) a).div (hasDerivAt_pow k _) (pow_ne_zero _ h)
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! b.comp_hasFDerivAt x r using 1
  apply ContinuousLinearMap.ext
  intro v
  cases k with
  | zero => simp
  | succ k =>
    simp [pow_succ]
    field_simp
    ring

theorem moment_grad (k : ℕ) (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    HasGradientAt (moment k p q) ((-(k : ℝ)) • radial k p q x) x := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (term_grad k (q i) (away i)).hasFDerivAt) using 1
  simp only [radial, Finset.smul_sum, smul_smul, map_sum]

theorem radial_diff (k : ℕ) (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    DifferentiableAt ℝ (radial k p q) x := by
  apply DifferentiableAt.fun_sum
  exact fun i _ => (term_grad (k+2) (q i) (away i)).differentiableAt.smul
    (differentiableAt_id.sub_const _)

theorem radial_div (k : ℕ) (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    Curvature.tr (fderiv ℝ (radial k p q) x).toLinearMap =
      (1 - k : ℝ) * moment (k+2) p q x := by
  have b (i) : DifferentiableAt ℝ (fun z => z - p i) x :=
    differentiableAt_id.sub_const _
  have hg (i) := term_grad (k+2) (q i) (away i)
  unfold radial moment
  rw [fderiv_fun_sum (A := fun i z => (q i / dist z (p i) ^ (k+2)) • (z - p i))
    (fun i _ => (hg i).differentiableAt.smul (b i)),
    ContinuousLinearMap.toLinearMap_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : Curvature.tr (fderiv ℝ (fun z => z - p i) x).toLinearMap = 3 := by
    have d := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const (p i)
    simp only [id_eq] at d
    rw [d.fderiv]
    change LinearMap.trace ℝ Space LinearMap.id = 3
    simp [LinearMap.trace_id, Space]
  rw [Ratio.trace_smul (hg i) (b i), e, real_inner_smul_left,
    real_inner_self_eq_norm_sq, ← dist_eq_norm, pow_add _ (k+2) 2]
  have := dist_ne_zero.mpr (away i)
  push_cast
  field_simp
  ring

variable [NeZero n]

theorem axis_diff (k : ℕ) (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    DifferentiableAt ℝ (axis k p q) x :=
  ((moment_grad k q away).differentiableAt.inv (moment_pos k pos away).ne').smul
    (radial_diff k q away)

theorem axis_div (k : ℕ) (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    Curvature.tr (fderiv ℝ (axis k p q) x).toLinearMap =
      (1 - k : ℝ) * (moment (k+2) p q x / moment k p q x) +
      k * ‖axis k p q x‖^2 := by
  have grad : HasGradientAt (fun y => (moment k p q y)⁻¹)
      ((-((moment k p q x) ^ 2)⁻¹) • ((-(k : ℝ)) • radial k p q x)) x := by
    simpa only [inv_pow, Function.comp_def] using
      Ratio.compose_gradient (hasDerivAt_inv (moment_pos k pos away).ne') (moment_grad k q away)
  unfold axis
  rw [Ratio.trace_smul grad (radial_diff k q away), radial_div k q away,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [div_eq_mul_inv, inv_pow]
  ring

end
end Max.Hypotheses.PolyMax.Energy.Scale
