import Max.Hypotheses.PolyMax.Index.Integral.Null
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # Testing a Laplacian on a compact support

Integration by parts in each coordinate only needs the other function
to be C² near the support of the test function. This allows poles
anywhere outside that support.
-/

namespace Max.Hypotheses.PolyMax.Energy.Ratio

open MeasureTheory Filter Topology Laplacian Index

set_option autoImplicit false
noncomputable section

variable {x : Space} {φ f : Space → ℝ}

theorem laplacian_continuousAt (h : ContDiffAt ℝ 2 f x) : ContinuousAt (Δ f) x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f e,
    iteratedFDeriv_two_apply]
  have c := (h.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
  exact tendsto_finsetSum (f := fun i y => fderiv ℝ (fderiv ℝ f) y (e i) (e i))
    (a := fun i => fderiv ℝ (fderiv ℝ f) x (e i) (e i)) _ fun _ _ =>
      ((c.clm_apply continuousAt_const).clm_apply continuousAt_const).tendsto

theorem laplacian_support (f : Space → ℝ) : tsupport (Δ f) ⊆ tsupport f := by
  intro y
  contrapose
  rw [notMem_tsupport_iff_eventuallyEq, notMem_tsupport_iff_eventuallyEq]
  intro h
  have e := InnerProductSpace.laplacian_congr_nhds (f₂ := fun _ => (0:ℝ)) h
  rwa [InnerProductSpace.laplacian_const] at e

theorem integrable_test_mul (compact : HasCompactSupport φ) (ct : Continuous φ)
    (loc : ∀ x ∈ tsupport φ, ContinuousAt f x) : Integrable (fun x => φ x * f x) := by
  have c : Continuous (fun x => φ x * f x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact ct.continuousAt.mul (loc x hx)
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [show φ y = 0 from hy]
  exact c.integrable_of_hasCompactSupport compact.mul_right

theorem integrable_mul_laplacian (smooth : ContDiff ℝ 2 φ) (compact : HasCompactSupport φ)
    (loc : ∀ x ∈ tsupport φ, ContinuousAt f x) :
    Integrable (fun x => f x * (Δ φ) x) := by
  have hc : HasCompactSupport (Δ φ) :=
    IsCompact.of_isClosed_subset compact (isClosed_tsupport _) (laplacian_support φ)
  have ct : Continuous (Δ φ) :=
    continuous_iff_continuousAt.mpr fun _ => laplacian_continuousAt smooth.contDiffAt
  simpa only [mul_comm] using integrable_test_mul (f := f) hc ct
    (fun x hx => loc x (laplacian_support φ hx))

private theorem integrate_once (compact : HasCompactSupport φ) (smooth : ContDiff ℝ 1 φ)
    (loc : ∀ x ∈ tsupport φ, ContDiffAt ℝ 1 f x) (v : Space) :
    ∫ x, φ x * directional f v x = - ∫ x, directional φ v x * f x := by
  have cd : Continuous (directional φ v) :=
    (smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := φ) (g := f) (v := v)
  · exact integrable_test_mul (compact.fderiv_apply ℝ v) cd
      (fun x hx => (loc _ (tsupport_fderiv_apply_subset ℝ v hx)).continuousAt)
  · exact integrable_test_mul compact smooth.continuous
      (fun x hx => ((loc x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
  · exact integrable_test_mul compact smooth.continuous (fun x hx => (loc x hx).continuousAt)
  · exact fun x _ => smooth.differentiable one_ne_zero x
  exact fun x hx => (loc x hx).differentiableAt one_ne_zero

theorem directional_twice (v : Space) (h : ContDiffAt ℝ 2 f x) :
    directional (directional f v) v x = fderiv ℝ (fderiv ℝ f) x v v := by
  have df := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold directional
  simp only [fderiv_clm_apply df (differentiableAt_const _), fderiv_const_apply, add_apply,
    ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]

private theorem integrate_twice (smooth : ContDiff ℝ 2 φ) (compact : HasCompactSupport φ)
    (loc : ∀ x ∈ tsupport φ, ContDiffAt ℝ 2 f x) (v : Space) :
    ∫ x, φ x * fderiv ℝ (fderiv ℝ f) x v v = ∫ x, f x * fderiv ℝ (fderiv ℝ φ) x v v := by
  have step (x) (hx : x ∈ tsupport φ) : ContDiffAt ℝ 1 (directional f v) x :=
    ((loc x hx).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have test : ContDiff ℝ 1 (directional φ v) :=
    (smooth.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have eq := integrate_once compact (smooth.of_le (by norm_num)) step v
  have eq' := integrate_once (φ := directional φ v) (compact.fderiv_apply ℝ v) test (f := f)
    (fun x hx => (loc x (tsupport_fderiv_apply_subset ℝ v hx)).of_le (by norm_num)) v
  rw [eq',neg_neg] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · rw [directional_twice v (loc x hx)]
    simp [image_eq_zero_of_notMem_tsupport hx]
  apply integral_congr_ae
  filter_upwards with x
  rw [directional_twice v (smooth.contDiffAt), mul_comm]

private theorem second_cont (v : Space) (h : ContDiffAt ℝ 2 f x) :
    ContinuousAt (fun z => fderiv ℝ (fderiv ℝ f) z v v) x :=
  (((h.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero).clm_apply
    continuousAt_const).clm_apply continuousAt_const

private theorem second_int (smooth : ContDiff ℝ 2 φ) (compact : HasCompactSupport φ)
    (loc : ∀ x ∈ tsupport φ, ContDiffAt ℝ 2 f x) (v : Space) :
    Integrable (fun x => f x * fderiv ℝ (fderiv ℝ φ) x v v) := by
  let ψ (x) := fderiv ℝ (fderiv ℝ φ) x v v
  have sub : tsupport ψ ⊆ tsupport φ := by
    have h := (tsupport_fderiv_apply_subset ℝ (f := fderiv ℝ φ) v).trans
      (tsupport_fderiv_subset ℝ (f := φ))
    exact (tsupport_comp_subset (g := fun L : Space →L[ℝ] ℝ => L v) rfl _).trans h
  have hc : HasCompactSupport ψ := IsCompact.of_isClosed_subset compact (isClosed_tsupport _) sub
  have ct : Continuous ψ := continuous_iff_continuousAt.mpr fun _ => second_cont v smooth.contDiffAt
  simpa only [mul_comm] using integrable_test_mul (f := f) hc ct
    (fun _ hx => (loc _ (sub hx)).continuousAt)

/-- Green's identity when only the test function is compactly supported. -/
theorem integral_test (smooth : ContDiff ℝ 2 φ) (compact : HasCompactSupport φ)
    (loc : ∀ x ∈ tsupport φ, ContDiffAt ℝ 2 f x) :
    ∫ x, φ x * (Δ f) x = ∫ x, f x * (Δ φ) x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,
    iteratedFDeriv_two_apply, Finset.mul_sum]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integrate_twice smooth compact loc (e i)
  · exact fun i _ => second_int smooth compact loc (e i)
  intro i _
  exact integrable_test_mul compact smooth.continuous fun _ hx => second_cont (e i) (loc _ hx)

end
end Max.Hypotheses.PolyMax.Energy.Ratio
