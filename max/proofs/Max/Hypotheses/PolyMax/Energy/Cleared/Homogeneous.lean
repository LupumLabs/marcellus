import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Removing a homogeneous singularity

A positively homogeneous map of degree n+1, smooth to order n off
the origin and zero at the origin, is smooth to order n everywhere.
Differentiating the scaling law lowers both degrees by one.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Filter Topology Asymptotics

set_option autoImplicit false
noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : Space → F} {n : ℕ}

private theorem homogeneous_bound (zero : f 0 = 0)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t ^ n • f x)
    (off : ∀ x ≠ 0, ContinuousAt f x) :
    f =O[𝓝 0] (fun x : Space => ‖x‖ ^ n) := by
  have h : ContinuousOn f (Metric.sphere 0 1) := by
    intro x hx
    exact (off x (by rintro rfl; simp at hx)).continuousWithinAt
  obtain ⟨C, bound⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn h
  refine IsBigO.of_bound |C| (Eventually.of_forall fun x => ?_)
  by_cases hx : x = 0
  · rw [hx, zero, norm_zero]
    positivity
  have p := norm_pos_iff.mpr hx
  have b := bound (‖x‖⁻¹ • x) (by simp [norm_smul, p.ne'])
  have e := hom ‖x‖ p (‖x‖⁻¹ • x)
  rw [smul_inv_smul₀ p.ne'] at e
  calc
    ‖f x‖ = ‖‖x‖ ^ n • f (‖x‖⁻¹ • x)‖ := congrArg norm e
    _ = ‖f (‖x‖⁻¹ • x)‖ * ‖‖x‖ ^ n‖ := by rw [norm_smul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (b.trans (le_abs_self C)) (norm_nonneg _)

theorem homogeneous_deriv_zero (zero : f 0 = 0)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t ^ n • f x)
    (off : ∀ x ≠ 0, ContinuousAt f x) (hn : 1 < n) :
    HasFDerivAt f (0 : Space →L[ℝ] F) 0 := by
  apply HasFDerivAt.of_isLittleO
  simp only [zero, zero_apply, sub_zero]
  rw [← isLittleO_norm_right]
  simpa only [pow_one] using
    (homogeneous_bound zero hom off).trans_isLittleO (isLittleO_norm_pow_norm_pow hn)

private theorem homogeneous_deriv (diff : Differentiable ℝ f)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t ^ (n + 1) • f x)
    (t : ℝ) (ht : 0 < t) (x : Space) :
    fderiv ℝ f (t • x) = t ^ n • fderiv ℝ f x := by
  have lhs := (diff (t • x)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).fun_const_smul t)
  have rhs := (diff x).hasFDerivAt.fun_const_smul (t ^ (n+1))
  rw [show f ∘ (fun y : Space => t • y) = (fun y => t ^ (n+1) • f y) from funext (hom t ht)] at lhs
  ext y
  have e := DFunLike.congr_fun (lhs.unique rhs) y
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, pow_succ', mul_smul] at e
  exact smul_right_injective _ ht.ne' e

/-- Continuous differentiability up to one less than the degree of homogeneity. -/
theorem contDiff_homogeneous (zero : f 0 = 0)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t ^ (n + 1) • f x)
    (off : ∀ x ≠ 0, ContDiffAt ℝ n f x) : ContDiff ℝ n f := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst x
      rw [ContinuousAt, zero]
      apply (homogeneous_bound zero hom (fun y hy => (off y hy).continuousAt)).trans_tendsto
      simpa using (continuous_norm.tendsto (0 : Space))
    exact (off x hx).continuousAt
  | succ n ih =>
    have d := homogeneous_deriv_zero zero hom (fun y hy => (off y hy).continuousAt) (by omega)
    have diff : Differentiable ℝ f := by
      intro x
      by_cases hx : x = 0
      · subst x
        exact d.differentiableAt
      exact (off x hx).differentiableAt (by simp)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    exact ⟨diff, by simp, ih d.fderiv (homogeneous_deriv diff hom)
      (fun x hx => (off x hx).fderiv_right (by simp))⟩

end
end Max.Hypotheses.PolyMax.Energy
