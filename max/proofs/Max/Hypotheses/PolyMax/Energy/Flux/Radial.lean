import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # A normalized cutoff for the three-dimensional Newton kernel

Use a smooth function of the squared radius. Its Laplacian times the
radial density of the Newton kernel has an elementary primitive.
-/

namespace Max.Hypotheses.PolyMax.Energy.Flux

open MeasureTheory Filter Topology Laplacian
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private theorem diff_sq (x : Space) :
    HasFDerivAt (fun y : Space => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  simpa [two_smul] using (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq

private theorem radial_deriv {f : ℝ → ℝ} (h : Differentiable ℝ f) :
    fderiv ℝ (fun y : Space => f (‖y‖ ^ 2)) =
      fun x => (2 * deriv f (‖x‖ ^ 2)) • innerSL ℝ x := by
  funext x
  rw [show (fun y : Space => f (‖y‖ ^ 2)) = f ∘ (fun y => ‖y‖ ^ 2) from rfl,
    ((h _).hasDerivAt.comp_hasFDerivAt x (diff_sq x)).fderiv, smul_smul, mul_comm]

/-- The formula includes the origin since the input is the squared radius. -/
theorem laplacian_radial {f : ℝ → ℝ} (h : ContDiff ℝ 2 f) (x : Space) :
    (Δ fun y : Space => f (‖y‖ ^ 2)) x =
      6 * deriv f (‖x‖ ^ 2) + 4 * ‖x‖ ^ 2 * deriv (deriv f) (‖x‖ ^ 2) := by
  have h' : ContDiff ℝ 1 (deriv f) := h.deriv'
  have df := (h'.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x (diff_sq x)
  have d := (df.const_mul 2).fun_smul (innerSL ℝ (E := Space)).hasFDerivAt
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have term (i : Fin 3) :
      iteratedFDeriv ℝ 2 (fun y : Space => f (‖y‖ ^ 2)) x ![e i, e i] =
        2 * deriv f (‖x‖ ^ 2) + 4 * deriv (deriv f) (‖x‖ ^ 2) * ⟪x, e i⟫ ^ 2 := by
    rw [iteratedFDeriv_two_apply, radial_deriv (h.differentiable (by norm_num))]
    erw [d.fderiv]
    simp
    change 2 * deriv f (‖x‖ ^ 2) * ⟪e i,e i⟫ +
      2 * (deriv (deriv f) (‖x‖ ^ 2) * (2 * ⟪x,e i⟫)) * ⟪x,e i⟫ = _
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1]
    ring
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp only [term, Finset.sum_add_distrib, ← Finset.mul_sum, e.sum_sq_inner_left,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

private def primitive (r : ℝ) : ℝ := bump (r^2) + 2 * r^2 * deriv bump (r^2)

private def density (r : ℝ) : ℝ :=
  r * (6 * deriv bump (r^2) + 4 * r^2 * deriv (deriv bump) (r^2))

private theorem primitive_deriv (r : ℝ) : HasDerivAt primitive (density r) r := by
  have h : ContDiff ℝ 2 bump := bump.contDiff
  have h' : ContDiff ℝ 1 (deriv bump) := h.deriv'
  have d := hasDerivAt_pow 2 r
  have b := (h.differentiable (by norm_num) _).hasDerivAt.comp r d
  have b' := (h'.differentiable one_ne_zero _).hasDerivAt.comp r d
  convert! b.add ((d.const_mul 2).mul b') using 1
  simp [density]
  ring

private theorem primitive_zero {r : ℝ} (h : 2 < r ^ 2) : primitive r = 0 := by
  have eq : (bump : ℝ → ℝ) =ᶠ[𝓝 (r^2)] fun _ => 0 := by
    filter_upwards [lt_mem_nhds h] with y hy
    apply bump.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs]
    exact hy.le.trans (le_abs_self _)
  rw [primitive, eq.deriv_eq, eq.eq_of_nhds, deriv_const]
  ring

private theorem radial_integral : ∫ r : ℝ in Set.Ioi 0, density r = -1 := by
  have cp : HasCompactSupport primitive := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -2) (b := 2)) fun r hr => ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr
    apply primitive_zero
    rcases hr with h | h <;> nlinarith
  have h : ContDiff ℝ 2 bump := bump.contDiff
  have h' : ContDiff ℝ 1 (deriv bump) := h.deriv'
  have h'' : Continuous (deriv (deriv bump)) := contDiff_zero.mp h'.deriv'
  have dc : Continuous density := by
    unfold density
    have hc := h'.continuous
    fun_prop
  have dp : HasCompactSupport density := by
    rw [show density = deriv primitive from funext fun r => (primitive_deriv r).deriv.symm]
    exact cp.deriv
  have lim : Tendsto primitive atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 2] with r hr
    exact (primitive_zero (by nlinarith)).symm
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => primitive_deriv r)
    (dc.integrable_of_hasCompactSupport dp).integrableOn lim]
  have e : bump 0 = 1 := bump.eventuallyEq_one.eq_of_nhds
  simp [primitive, e]

private def cutoff (x : Space) := bump (‖x‖ ^ 2)

private theorem cutoff_integral :
    (∫ x : Space, ‖x‖⁻¹ * (Δ cutoff) x) = -4 * Real.pi := by
  let g (r : ℝ) := r⁻¹ * (6 * deriv bump (r^2) + 4 * r^2 * deriv (deriv bump) (r^2))
  have h : ContDiff ℝ 2 bump := bump.contDiff
  have eq (x : Space) : ‖x‖⁻¹ * (Δ cutoff) x = g ‖x‖ := by
    unfold cutoff
    rw [laplacian_radial h]
  have e (r : ℝ) : r ^ 2 • g r = density r := by
    by_cases hr : r = 0
    · simp [hr, density]
    rw [smul_eq_mul]
    unfold g density
    field_simp
  simp_rw [eq]
  rw [integral_fun_norm_addHaar, finrank_euclideanSpace_fin]
  simp only [Nat.reduceSub, e, radial_integral]
  norm_num [Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

/-- A fixed test function detecting the mass of an inverse-distance pole. -/
theorem exists_radial :
    ∃ ψ : Space → ℝ, ContDiff ℝ 2 ψ ∧ (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧
      (∀ᶠ x in 𝓝 (0 : Space), ψ x = 1) ∧ HasCompactSupport ψ ∧
      (∫ x : Space, ‖x‖⁻¹ * (Δ ψ) x) = -4 * Real.pi := by
  refine ⟨cutoff, bump.contDiff.comp (contDiff_norm_sq ℝ), fun _ => bump.nonneg,
    fun _ => bump.le_one, ?_, ?_, cutoff_integral⟩
  · have lim : Tendsto (fun x : Space => ‖x‖ ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.pow 2).tendsto (0 : Space)
    exact lim.eventually bump.eventuallyEq_one
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) 2) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    apply bump.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change 2 ≤ ‖x‖ ^ 2
    nlinarith

end
end Max.Hypotheses.PolyMax.Energy.Flux
