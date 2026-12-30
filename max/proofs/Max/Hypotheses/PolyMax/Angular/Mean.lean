import Max.Hypotheses.PolyMax.Doubling
import Mathlib.Analysis.Complex.MeanValue

/-! # Differentiated geometric kernels and their circular means -/

namespace Max.Hypotheses.PolyMax.Angular

open Complex Filter Topology Metric Real

set_option autoImplicit false
noncomputable section

abbrev mean (f : ℂ → ℂ) := circleAverage f 0 1

theorem norm_mean_le {f : ℂ → ℂ} {B : ℝ} (h : ∀ z, ‖z‖ = 1 → ‖f z‖ ≤ B) :
    ‖mean f‖ ≤ B := by
  rw [mean, circleAverage, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2 * π) (f := fun t => f (circleMap 0 1 t))
    (C := B) (fun t _ => h _ (by simp))
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hh
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2 * π)⁻¹)).trans_eq (by
    field_simp)

theorem mean_eq {f : ℂ → ℂ} (h : ∀ z, ‖z‖ ≤ 1 → DifferentiableAt ℂ f z) :
    mean f = f 0 := by
  apply DiffContOnCl.circleAverage
  apply DifferentiableOn.diffContOnCl
  rw [abs_one, closure_ball _ one_ne_zero]
  exact fun z hz => (h _ (by simpa using hz)).differentiableWithinAt

variable {x : Space} {a w : Space → ℂ}

theorem kernel_diff (ha : DifferentiableAt ℝ a x) (hw : DifferentiableAt ℝ w x)
    (h : ‖w x‖ < 1) : DifferentiableAt ℝ (fun y => a y / (1 - w y)) x := by
  simp only [div_eq_mul_inv]
  exact ha.fun_mul (((differentiableAt_const 1).fun_sub hw).fun_inv
    (isUnit_one_sub_of_norm_lt_one h).ne_zero)

theorem kernel_deriv (ha : DifferentiableAt ℝ a x) (hw : DifferentiableAt ℝ w x)
    (h : ‖w x‖ < 1) (b : Space) :
    fderiv ℝ (fun y => a y / (1 - w y)) x b =
      fderiv ℝ a x b / (1-w x) + a x * fderiv ℝ w x b / (1-w x)^2 := by
  have ne := (isUnit_one_sub_of_norm_lt_one h).ne_zero
  have ev : (fun y => a y / (1-w y) * (1-w y)) =ᶠ[𝓝 x] a :=
    ((continuousAt_const.sub hw.continuousAt).eventually_ne ne).mono fun _ hy =>
      div_mul_cancel₀ _ hy
  have eq := congrArg (fun L : Space →L[ℝ] ℂ => L b) (ev.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_fun_mul (kernel_diff ha hw h) ((differentiableAt_const 1).fun_sub hw),
    fderiv_const_sub] at eq
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul] at eq
  rw [← eq]
  field_simp
  ring

private theorem derivative_geom {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (n : ℂ) * z ^ (n-1)) ((1-z)^2)⁻¹ := by
  rw [← hasSum_nat_add_iff' 1]
  convert! hasSum_choose_mul_geometric_of_norm_lt_one 1 hz using 1
  · funext i
    simp
  · simp

theorem derivative_series (ha : DifferentiableAt ℝ a x) (hw : DifferentiableAt ℝ w x)
    (h : ‖w x‖ < 1) (b : Space) :
    HasSum (fun k : ℕ => fderiv ℝ (fun y => a y * w y ^ k) x b)
      (fderiv ℝ (fun y => a y / (1-w y)) x b) := by
  rw [kernel_deriv ha hw h, div_eq_mul_inv, div_eq_mul_inv]
  apply (((hasSum_geometric_of_norm_lt_one h).mul_left _).add
    ((derivative_geom h).mul_left _)).congr_fun
  intro k
  rw [fderiv_fun_mul ha (hw.fun_pow k), fderiv_fun_pow k hw]
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul]
  ring

private theorem disk_mul {u z : ℂ} (hu : ‖u‖ < 1) (hz : ‖z‖ ≤ 1) : ‖u*z‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hu

def first (a w : Space → ℂ) (x b : Space) (z : ℂ) : ℂ :=
  fderiv ℝ (fun y => a y / (1-w y*z)) x b

theorem first_holo (ha : DifferentiableAt ℝ a x) (hw : DifferentiableAt ℝ w x)
    (h : ‖w x‖ < 1) (b : Space) :
    ∀ z, ‖z‖ ≤ 1 → DifferentiableAt ℂ (first a w x b) z := by
  intro z hz
  have near : ∀ᶠ s in 𝓝 z, ‖w x * s‖ < 1 :=
    (continuous_const.mul continuous_id).norm.continuousAt.eventually
      (gt_mem_nhds (disk_mul h hz))
  have ev : first a w x b =ᶠ[𝓝 z] fun s =>
      fderiv ℝ a x b / (1-w x*s) + a x * (s * fderiv ℝ w x b) / (1-w x*s)^2 := by
    filter_upwards [near] with s hs
    rw [first, kernel_deriv ha (hw.mul_const s) hs, fderiv_mul_const hw s]
    rfl
  have ne : 1 - w x * z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (disk_mul h hz)).ne_zero
  apply DifferentiableAt.congr_of_eventuallyEq _ ev
  fun_prop (disch := simp [ne])

theorem first_mean (ha : DifferentiableAt ℝ a x) (hw : DifferentiableAt ℝ w x)
    (h : ‖w x‖ < 1) (b : Space) :
    mean (first a w x b) = fderiv ℝ a x b := by
  rw [mean_eq (first_holo ha hw h b)]
  simp [first]

theorem unit_inv {z : ℂ} (hz : ‖z‖ = 1) : ‖z⁻¹‖ = 1 := by simp [hz]

theorem sphere_norm {z : ℂ} (hz : z ∈ sphere (0 : ℂ) |(1:ℝ)|) : ‖z‖ = 1 := by
  simpa using hz

/-- Split the integrand before taking the derivative. Both pieces have
a holomorphic parameter on the unit disk, after one circle inversion. -/
theorem mean_split {w' : Space → ℂ} {K : Space → ℂ → ℂ}
    (ha : DifferentiableAt ℝ a x) (hw : DifferentiableAt ℝ w x)
    (hw' : DifferentiableAt ℝ w' x) (h : ‖w x‖ < 1) (h' : ‖w' x‖ < 1)
    (eq : ∀ z : ℂ, ‖z‖ = 1 → ∀ᶠ y in 𝓝 x,
      K y z = a y / (1-w y*z) + a y / (1-w' y*z⁻¹) - a y) (b : Space) :
    mean (fun z => fderiv ℝ (fun y => K y z) x b) = fderiv ℝ a x b ∧
    ContinuousOn (fun z => fderiv ℝ (fun y => K y z) x b) (sphere 0 1) := by
  let F := first a w x b
  let G := first a w' x b
  have ea : Set.EqOn (fun z => fderiv ℝ (fun y => K y z) x b)
      (fun z => F z + G z⁻¹ - fderiv ℝ a x b) (sphere (0 : ℂ) 1) := by
    intro z hz
    have hn : ‖z‖ = 1 := by simpa using hz
    have d := kernel_diff ha (hw.mul_const z) (disk_mul h hn.le)
    have d' := kernel_diff ha (hw'.mul_const z⁻¹) (disk_mul h' (unit_inv hn).le)
    have ev : (fun y => K y z) =ᶠ[𝓝 x] fun y =>
        a y / (1-w y*z) + a y / (1-w' y*z⁻¹) - a y := eq z hn
    dsimp only
    rw [ev.fderiv_eq, fderiv_fun_sub (d.fun_add d') ha, fderiv_fun_add d d']
    rfl
  have cf : ContinuousOn F (sphere (0 : ℂ) 1) := fun z hz =>
    (first_holo ha hw h b z (by simp_all only [mem_sphere_zero_iff_norm, le_refl])).continuousAt.continuousWithinAt
  have cg : ContinuousOn (fun z => G z⁻¹) (sphere (0 : ℂ) 1) := by
    intro z hz
    have hn : ‖z‖ = 1 := by simpa using hz
    have ne : z ≠ 0 := norm_ne_zero_iff.mp (by simp [hn])
    exact ((first_holo ha hw' h' b _ (unit_inv hn).le).continuousAt.comp
      (continuousAt_id.inv₀ ne)).continuousWithinAt
  have cc : ContinuousOn (fun z => F z + G z⁻¹) (sphere (0 : ℂ) 1) := cf.add cg
  refine ⟨?_,(cc.sub continuousOn_const).congr ea⟩
  unfold mean
  rw [circleAverage_congr_sphere (by simpa only [abs_one] using ea),
    circleAverage_fun_sub (cc.circleIntegrable zero_le_one) (circleIntegrable_const ..),
    circleAverage_fun_add (cf.circleIntegrable zero_le_one) (cg.circleIntegrable zero_le_one),
    circleAverage_zero_one_congr_inv, circleAverage_const]
  change mean F + mean G - _ = _
  rw [first_mean ha hw h b, first_mean ha hw' h' b, add_sub_cancel_right]

end
end Max.Hypotheses.PolyMax.Angular
