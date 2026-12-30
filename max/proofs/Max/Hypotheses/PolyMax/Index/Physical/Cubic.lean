import Mathlib.Analysis.InnerProductSpace.NormPow

/-! # Twice continuous differentiability of the distance cube

At the origin the first derivative of the norm cube factors through
`x ↦ ‖x‖ • x`. Its differential tends to zero by the Lipschitz bound for
the norm.
-/

namespace Max.Hypotheses.PolyMax.Index

open Asymptotics Filter Topology

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem radial_zero :
    HasFDerivAt (fun x : V => ‖x‖ • x) (0 : V →L[ℝ] V) 0 := by
  apply HasFDerivAt.of_isLittleO
  have h : (fun x : V => ‖x‖) =o[𝓝 0] (fun _ => (1 : ℝ)) :=
    (isLittleO_const_iff one_ne_zero).mpr (by simpa using (continuous_norm.tendsto (0 : V)))
  simpa using h.smul_isBigO (isBigO_refl (fun x : V => x) (𝓝 0))

private theorem radial_bound (x : V) :
    ‖fderiv ℝ (fun y : V => ‖y‖ • y) x‖ ≤ ‖x‖ + ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, (radial_zero (V := V)).fderiv]
  have hd : DifferentiableAt ℝ (norm : V → ℝ) x := differentiableAt_id.norm ℝ hx
  change ‖fderiv ℝ (fun y : V => ‖y‖ • id y) x‖ ≤ _
  rw [fderiv_fun_smul hd differentiableAt_id, fderiv_id]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_norm, ContinuousLinearMap.norm_smulRight_apply]
  have hl : ‖fderiv ℝ (norm : V → ℝ) x‖ ≤ 1 :=
    by simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) lipschitzWith_one_norm
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)
    (mul_le_of_le_one_left (norm_nonneg _) hl)

private theorem contDiff_radial : ContDiff ℝ 1 (fun x : V => ‖x‖ • x) := by
  have off (x : V) (h : x ≠ 0) : ContDiffAt ℝ 1 (fun y : V => ‖y‖ • y) x :=
    (contDiffAt_norm ℝ h).smul contDiffAt_id
  rw [contDiff_one_iff_fderiv, continuous_iff_continuousAt]
  constructor
  · intro x
    by_cases hx : x = 0
    · subst x
      exact radial_zero.differentiableAt
    exact (off x hx).differentiableAt one_ne_zero
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt, (radial_zero (V := V)).fderiv, tendsto_zero_iff_norm_tendsto_zero]
    have h : Tendsto (fun y : V => ‖y‖ + ‖y‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.fun_add continuous_norm).tendsto (0 : V)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => norm_nonneg _) radial_bound
  exact (off x hx).continuousAt_fderiv one_ne_zero

theorem hasFDerivAt_norm_cube (x : V) :
    HasFDerivAt (fun y : V => ‖y‖ ^ 3) ((3 : ℝ) • innerSL ℝ (‖x‖ • x)) x := by
  simpa [show (3 : ℝ) - 2 = 1 by norm_num, mul_smul] using
    hasFDerivAt_norm_rpow x (p := (3 : ℝ)) (by norm_num)

theorem contDiff_norm_cube : ContDiff ℝ 2 (fun x : V => ‖x‖ ^ 3) := by
  apply (contDiff_succ_iff_fderiv (n := 1)).mpr
  refine ⟨fun x => (hasFDerivAt_norm_cube x).differentiableAt, by simp, ?_⟩
  rw [show fderiv ℝ (fun x : V => ‖x‖ ^ 3) = fun x => (3 : ℝ) • innerSL ℝ (‖x‖ • x)
    from funext fun x => (hasFDerivAt_norm_cube x).fderiv]
  exact (contDiff_const (c := (3 : ℝ))).smul ((innerSL ℝ (E := V)).contDiff.comp contDiff_radial)

theorem contDiff_dist_cube (a : V) : ContDiff ℝ 2 (fun x : V => dist x a ^ 3) := by
  simp_rw [dist_eq_norm]
  exact contDiff_norm_cube.comp (contDiff_id.sub contDiff_const)

theorem hasFDerivAt_dist_cube (a : V) :
    HasFDerivAt (fun x : V => dist x a ^ 3) (0 : V →L[ℝ] ℝ) a := by
  simpa [Function.comp_def, dist_eq_norm] using
    (hasFDerivAt_norm_cube (a - a)).comp (f := fun x => x - a) a
      ((hasFDerivAt_id (𝕜 := ℝ) a).sub_const a)

end
end Max.Hypotheses.PolyMax.Index
