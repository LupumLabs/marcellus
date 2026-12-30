import Max.Hypotheses.PolyMax.Energy.Newton.Kernel
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Mass and integrability of the smooth Newton source

The radial mass inside radius R, divided by 4π, is
(R / √(R² + ε²))³. Its limit is one for every positive smoothing scale.
-/

namespace Max.Hypotheses.PolyMax.Energy.Newton

open MeasureTheory Filter Topology Laplacian
open scoped Real

set_option autoImplicit false
noncomputable section

variable {ε : ℝ} {f : Space → ℝ}

private def primitive (ε r : ℝ) : ℝ := (r / Real.sqrt (r^2 + ε^2))^3

private def radial (ε r : ℝ) : ℝ := 3 * ε^2 / (Real.sqrt (r^2 + ε^2))^5

private theorem primitive_deriv (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (primitive ε) (r^2 * radial ε r) r := by
  have h : 0 < Real.sqrt (r^2 + ε^2) := by positivity
  have der := (((hasDerivAt_pow 2 r).add_const (ε^2)).sqrt (by positivity))
  convert! ((hasDerivAt_id' r).fun_div der h.ne').pow 3 using 1
  norm_num [radial]
  field_simp
  nlinarith [congrArg (fun a : ℝ => r^2 * a)
    (Real.sq_sqrt (show 0 ≤ r^2 + ε^2 by positivity))]

private theorem primitive_limit (ε : ℝ) : Tendsto (primitive ε) atTop (𝓝 1) := by
  have id : Tendsto (fun r : ℝ => r) atTop atTop := tendsto_id
  have h := (((id.const_div_atTop ε).pow 2).const_add 1).sqrt
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one] at h
  have d := (h.inv₀ one_ne_zero).pow 3
  rw [inv_one, one_pow] at d
  apply d.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  change (Real.sqrt (1 + (ε/r)^2))⁻¹ ^ 3 = _
  rw [primitive, show 1 + (ε/r)^2 = (r^2 + ε^2)/r^2 by field_simp,
    Real.sqrt_div (by positivity), Real.sqrt_sq hr.le, inv_div]

def source (x : Space) (ε : ℝ) (y : Space) : ℝ :=
  3 * ε^2 / (Real.sqrt (‖y-x‖^2 + ε^2))^5

theorem source_nonneg (x : Space) (ε : ℝ) (y : Space) : 0 ≤ source x ε y := by
  unfold source
  positivity

theorem laplacian_eq (x : Space) (hε : 0 < ε) (y : Space) :
    (Δ (kernel x ε)) y = -source x ε y := by
  rw [laplacian_kernel x hε, source, neg_mul, neg_div]

theorem source_mass (x : Space) (hε : 0 < ε) :
    Integrable (source x ε) ∧ (∫ y, source x ε y) = 4 * π := by
  have int := integrableOn_Ioi_deriv_of_nonneg' (a := 0)
    (fun r _ => primitive_deriv hε r) (fun r _ => by unfold radial; positivity)
    (primitive_limit ε)
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => primitive_deriv hε r)
    int (primitive_limit ε)
  simp [primitive] at eq
  let g (y : Space) := radial ε ‖y‖
  have ig : Integrable g := by
    rw [show g = fun y : Space => radial ε ‖y‖ from rfl, integrable_fun_norm_addHaar,
      finrank_euclideanSpace_fin]
    exact int
  refine ⟨ig.comp_sub_right x, (integral_sub_right_eq_self g x).trans ?_⟩
  unfold g
  rw [integral_fun_norm_addHaar, finrank_euclideanSpace_fin]
  simp only [Nat.reduceSub, smul_eq_mul, eq]
  norm_num [Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  ring

theorem integrable_source_of_bound (loc : LocallyIntegrable f)
    {C : ℝ} (b : ∀ᶠ y in cocompact Space, ‖f y‖ ≤ C) (x : Space) (hε : 0 < ε) :
    Integrable (fun y => f y * source x ε y) := by
  obtain ⟨K, k, bound⟩ := mem_cocompact.mp b
  have ct : Continuous (source x ε) := by
    unfold source
    fun_prop (disch := intros; positivity)
  have onK := (loc.integrableOn_isCompact k).mul_continuousOn ct.continuousOn k
  have out : IntegrableOn (fun y => f y * source x ε y) Kᶜ := by
    apply ((source_mass x hε).1.integrableOn (s := Kᶜ)).bdd_mul
      loc.aestronglyMeasurable.restrict (c := C)
    filter_upwards [ae_restrict_mem k.measurableSet.compl] with y hy using bound hy
  simpa using onK.union out

theorem bounded_tail (lim : Tendsto f (cocompact Space) (𝓝 0)) :
    ∀ᶠ y in cocompact Space, ‖f y‖ ≤ 1 :=
  lim.norm.eventually (ge_mem_nhds (show ‖(0:ℝ)‖ < 1 by simp))

theorem integrable_source (loc : LocallyIntegrable f)
    (lim : Tendsto f (cocompact Space) (𝓝 0)) (x : Space) (hε : 0 < ε) :
    Integrable (fun y => f y * source x ε y) :=
  integrable_source_of_bound loc (bounded_tail lim) x hε

theorem integrable_laplacian_of_bound (loc : LocallyIntegrable f)
    {C : ℝ} (b : ∀ᶠ y in cocompact Space, ‖f y‖ ≤ C) (x : Space) (hε : 0 < ε) :
    Integrable (fun y => f y * (Δ (kernel x ε)) y) := by
  simp_rw [laplacian_eq x hε, mul_neg]
  exact (integrable_source_of_bound loc b x hε).neg

theorem integrable_laplacian (loc : LocallyIntegrable f)
    (lim : Tendsto f (cocompact Space) (𝓝 0)) (x : Space) (hε : 0 < ε) :
    Integrable (fun y => f y * (Δ (kernel x ε)) y) :=
  integrable_laplacian_of_bound loc (bounded_tail lim) x hε

end
end Max.Hypotheses.PolyMax.Energy.Newton
