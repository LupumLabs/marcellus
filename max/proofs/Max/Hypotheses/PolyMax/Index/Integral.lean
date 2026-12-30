import Max.Hypotheses.PolyMax.Index.Integral.Null
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Product test functions for the signed Jacobian

Taking a primitive of a one-dimensional bump in each coordinate turns
the weighted determinant into an ordinary three-row Jacobian.
-/

namespace Max.Hypotheses.PolyMax.Index

open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable (b : ContDiffBump (0 : ℝ))

def test (x : Space) := b (x 0) * b (x 1) * b (x 2)

private def primitive (t : ℝ) := ∫ s in (0 : ℝ)..t, b s

private theorem deriv_primitive (t : ℝ) : HasDerivAt (primitive b) (b t) t :=
  intervalIntegral.integral_hasDerivAt_right (b.continuous.intervalIntegrable _ _)
    (b.continuous.stronglyMeasurableAtFilter _ _) b.continuous.continuousAt

private theorem smooth_primitive : ContDiff ℝ 2 (primitive b) := by
  have eq : deriv (primitive b) = b := funext fun t => (deriv_primitive b t).deriv
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, eq]
  exact ⟨fun t => (deriv_primitive b t).differentiableAt, by simp, b.contDiff⟩

private theorem test_continuous : Continuous (test b) := by
  have c (i : Fin 3) : Continuous (fun x : Space => b (x i)) :=
    b.continuous.comp (EuclideanSpace.proj i).continuous
  exact ((c 0).mul (c 1)).mul (c 2)

private theorem test_support :
    Function.support (test b) ⊆ Metric.ball 0 (2 * b.rOut) := by
  intro x hx
  change b (x 0) * b (x 1) * b (x 2) ≠ 0 at hx
  have bound (i : Fin 3) (h : b (x i) ≠ 0) : ‖x i‖ ^ 2 < b.rOut ^ 2 := by
    have lt : ‖x i‖ < b.rOut := by
      by_contra! he
      exact h (b.zero_of_le_dist (by rw [dist_zero_right]; exact he))
    exact pow_lt_pow_left₀ lt (norm_nonneg _) (by decide)
  have x0 := bound 0 (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
  have x1 := bound 1 (right_ne_zero_of_mul (left_ne_zero_of_mul hx))
  have x2 := bound 2 (right_ne_zero_of_mul hx)
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three,
    Real.sqrt_lt (by positivity) (mul_pos (by norm_num) b.rOut_pos).le]
  nlinarith

theorem test_integrable : Integrable (test b) :=
  (test_continuous b).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((test_support b).trans Metric.ball_subset_closedBall))

theorem test_positive : 0 < ∫ x, test b x := by
  have cs : HasCompactSupport (test b) :=
    .of_support_subset_isCompact (isCompact_closedBall _ _)
      ((test_support b).trans Metric.ball_subset_closedBall)
  have one : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  exact (test_continuous b).integral_pos_of_hasCompactSupport_nonneg_nonzero cs
    (fun _ => mul_nonneg (mul_nonneg b.nonneg b.nonneg) b.nonneg)
    (x := 0) (by simp [test, one])

theorem test_near {U : Set Space} (hu : U ∈ 𝓝 0) :
    ∃ b : ContDiffBump (0 : ℝ), Function.support (test b) ⊆ U := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hu
  let b : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  exact ⟨b, (test_support b).trans ((Metric.ball_subset_ball (by change 2 * (r/2) ≤ r; linarith)).trans sub)⟩

private def row (F : Space → Space) (i : Fin 3) : Space → ℝ :=
  primitive b ∘ ((EuclideanSpace.proj i : Space →L[ℝ] ℝ) ∘ F)

private theorem smooth_row {F : Space → Space} (h : ContDiff ℝ 2 F) (i : Fin 3) :
    ContDiff ℝ 2 (row b F i) :=
  (smooth_primitive b).comp ((EuclideanSpace.proj i).contDiff.comp h)

private theorem row_deriv {F : Space → Space} (h : ContDiff ℝ 2 F) (i : Fin 3)
    (u x : Space) : directional (row b F i) u x = b (F x i) * fderiv ℝ F x u i := by
  let π : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have d := π.hasFDerivAt.comp x (h.differentiable (by norm_num) x).hasFDerivAt
  have e := (deriv_primitive b ((π ∘ F) x)).comp_hasFDerivAt x d
  exact congrArg (fun L : Space →L[ℝ] ℝ => L u) e.fderiv

private def e := PiLp.basisFun 2 ℝ (Fin 3)

private theorem rows_jacobian {F : Space → Space} (h : ContDiff ℝ 2 F) :
    triple (e 0) (e 1) (e 2) (row b F 0) (row b F 1) (row b F 2) =
      fun x => (fderiv ℝ F x).det * test b (F x) := by
  funext x
  change _ = LinearMap.det (fderiv ℝ F x).toLinearMap * _
  rw [← LinearMap.det_toMatrix e, Matrix.det_fin_three]
  simp only [triple, minor, Pi.mul_apply, Pi.sub_apply, row_deriv b h, test,
    LinearMap.toMatrix_apply, e, PiLp.basisFun_repr]
  ring!

private theorem identity_rows :
    triple (e 0) (e 1) (e 2) (row b id 0) (row b id 1) (row b id 2) = test b := by
  rw [rows_jacobian b contDiff_id]
  funext x
  rw [fderiv_id]
  change LinearMap.det (LinearMap.id : Space →ₗ[ℝ] Space) * test b x = test b x
  rw [LinearMap.det_id, one_mul]

/-- The integral of a product test pulled back with the signed Jacobian
is unchanged by any compactly supported perturbation of the identity. -/
theorem integral_test {F : Space → Space} (smooth : ContDiff ℝ 2 F)
    (compact : HasCompactSupport (F - id)) :
    Integrable (fun x => (fderiv ℝ F x).det * test b (F x)) ∧
      ∫ x, (fderiv ℝ F x).det * test b (F x) = ∫ x, test b x := by
  have cs (i : Fin 3) : HasCompactSupport (row b F i - row b id i) := by
    refine compact.mono ?_
    intro x hx
    apply mt _ hx
    intro eq
    have e : F x = x := sub_eq_zero.mp eq
    exact sub_eq_zero.mpr (by simp [row, e])
  have int : Integrable (triple (e 0) (e 1) (e 2) (row b id 0) (row b id 1) (row b id 2)) :=
    (identity_rows b).symm ▸ test_integrable b
  have out := triple_invariant (e 0) (e 1) (e 2) (smooth_row b smooth 0)
    (smooth_row b smooth 1) (smooth_row b smooth 2) (smooth_row b contDiff_id 0)
    (smooth_row b contDiff_id 1) (smooth_row b contDiff_id 2) (cs 0) (cs 1) (cs 2) int
  rw [identity_rows, rows_jacobian b smooth] at out
  exact out

end
end Max.Hypotheses.PolyMax.Index
