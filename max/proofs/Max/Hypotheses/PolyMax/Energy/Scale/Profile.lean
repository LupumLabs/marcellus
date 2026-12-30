import Max.Hypotheses.PolyMax.Energy.Scale.Moments

/-! # The Laplacian of a product of powers of the two moments -/

namespace Max.Hypotheses.PolyMax.Energy.Scale

open Electrostatics MeasureTheory Filter Metric Topology Laplacian
open scoped Real RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {R : ℝ}

variable [NeZero n]

def profile (s t : ℝ) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℝ :=
  Real.exp (s * Real.log (moment 3 p q x) + t * Real.log (moment 1 p q x))

def slope (s t : ℝ) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Space :=
  (-3*s) • axis 3 p q x - t • axis 1 p q x

theorem profile_W (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    W p q x = profile (1/2) (-1/2) p q x := by
  have v := potential_pos pos away
  have s := moment_pos 3 pos away
  change √(moment 3 p q x / Kelvin.potential p q x) = _
  rw [profile, moment_one, ← Real.exp_log (Real.sqrt_pos.mpr (div_pos s v)),
    Real.log_sqrt (div_pos s v).le, Real.log_div s.ne' v.ne']
  congr 1
  ring

theorem profile_U (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    U p q x = profile (1/4) (-3/4) p q x := by
  have v := potential_pos pos away
  have w := W_pos pos away
  rw [U_eq q away, ← Real.exp_log (Real.sqrt_pos.mpr (div_pos w v)),
    Real.log_sqrt (div_pos w v).le, Real.log_div w.ne' v.ne', profile_W pos away,
    profile, Real.log_exp, profile, moment_one]
  congr 1
  ring

private theorem log_grad (k : ℕ) (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    HasGradientAt (fun y => Real.log (moment k p q y)) ((-(k:ℝ)) • axis k p q x) x := by
  have g := Ratio.compose_gradient (Real.hasDerivAt_log (moment_pos k pos away).ne')
    (moment_grad k q away)
  simpa only [Function.comp_def, axis, smul_smul, mul_comm] using g

theorem profile_grad (s t : ℝ) (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    HasGradientAt (profile s t p q) (profile s t p q x • slope s t p q x) x := by
  have a := (log_grad 3 pos away).hasFDerivAt.const_mul s
  have b := (log_grad 1 pos away).hasFDerivAt.const_mul t
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! (a.fun_add b).exp using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [profile, slope, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    inner_sub_left, smul_apply, add_apply, smul_eq_mul]
  push_cast
  ring

theorem slope_diff (s t : ℝ) (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    DifferentiableAt ℝ (slope s t p q) x :=
  ((axis_diff 3 pos away).const_smul (-3*s)).sub ((axis_diff 1 pos away).const_smul t)

theorem profile_laplacian (s t : ℝ) (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    (Δ (profile s t p q)) x / profile s t p q x =
      (-3*s) * (-2 * (moment 5 p q x / moment 3 p q x) + 3 * ‖axis 3 p q x‖^2) -
      t * ‖axis 1 p q x‖^2 + ‖slope s t p q x‖^2 := by
  have d := slope_diff s t pos away
  have g := profile_grad s t pos away
  have c : Curvature.tr (fderiv ℝ (slope s t p q) x).toLinearMap =
      (-3*s) * (-2 * (moment 5 p q x / moment 3 p q x) + 3 * ‖axis 3 p q x‖^2) -
      t * ‖axis 1 p q x‖^2 := by
    unfold slope
    have a := axis_diff 3 pos away
    have b := axis_diff 1 pos away
    rw [fderiv_fun_sub (f := fun z => (-3*s) • axis 3 p q z)
      (g := fun z => t • axis 1 p q z) (a.const_smul (-3*s)) (b.const_smul t),
      fderiv_fun_const_smul a, fderiv_fun_const_smul b,
      ContinuousLinearMap.toLinearMap_sub, map_sub,
      ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_smul,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, axis_div 3 pos away, axis_div 1 pos away]
    norm_num
  have near := (off_near away).mono fun _ a => profile_grad s t pos a
  rw [laplacian_gradient near (g.differentiableAt.smul d), Ratio.trace_smul g d,
    c, real_inner_smul_left, real_inner_self_eq_norm_sq, ← mul_add]
  exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'

theorem U_grad (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    HasGradientAt (U p q) ((3 / 4 * U p q x) • (axis 1 p q x - axis 3 p q x)) x := by
  have h := (profile_grad (1/4) (-3/4) pos away).congr_of_eventuallyEq
    ((off_near away).mono fun _ a => profile_U pos a)
  rw [← profile_U pos away, slope] at h
  convert h using 1
  module

end
end Max.Hypotheses.PolyMax.Energy.Scale
