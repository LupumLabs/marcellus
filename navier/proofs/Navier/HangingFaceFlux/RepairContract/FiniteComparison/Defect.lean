import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Isomorphisms

/-! A finite-dimensional estimate from a detected kernel. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison

noncomputable section

section Linear

variable {V E F : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite detector bounds a linear defect exactly when its kernel vanishes under
that defect. The estimate uses the norm of the detector's image space. -/
theorem exists_defect_bound_iff [FiniteDimensional ℝ V] (defect : V →ₗ[ℝ] E)
    (detector : V →ₗ[ℝ] F) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖defect v‖ ≤ C * ‖detector v‖) ↔
      LinearMap.ker detector ≤ LinearMap.ker defect := by
  constructor
  · rintro ⟨C, _, bound⟩ v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have h := bound v
    rw [hv, norm_zero, mul_zero, norm_le_zero_iff] at h
    exact h
  · intro h
    let factor : LinearMap.range detector →ₗ[ℝ] E :=
      ((LinearMap.ker detector).liftQ defect h).comp detector.quotKerEquivRange.symm.toLinearMap
    let bounded := LinearMap.toContinuousLinearMap factor
    refine ⟨‖bounded‖, norm_nonneg _, fun v => ?_⟩
    let image : LinearMap.range detector := ⟨detector v, LinearMap.mem_range_self _ _⟩
    have hfactor : bounded image = defect v := by
      simp [bounded, factor, image, LinearMap.quotKerEquivRange_symm_apply_image]
    rw [← hfactor]
    exact bounded.le_opNorm image

end Linear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A coarsening residual is bounded by the distance to every candidate gradient,
provided the tested modes are orthogonal to gradients and every invisible represented
field is fixed by coarsening. The constant is for the given finite-dimensional space. -/
theorem coarsening_le_of_test_kernel (V G X : Submodule ℝ E)
    [FiniteDimensional ℝ V] [X.HasOrthogonalProjection]
    (L : V →ₗ[ℝ] E) (horth : G ≤ Xᗮ)
    (fixes : ∀ w : V, X.starProjection (w : E) = 0 → L w = (w : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : V) (g : E), g ∈ G →
      ‖(w : E) - L w‖ ≤ C * ‖(w : E) - g‖ := by
  let defect := V.subtype - L
  let detector := X.starProjection.toLinearMap.comp V.subtype
  have hker : LinearMap.ker detector ≤ LinearMap.ker defect := by
    intro w hw
    have hf := fixes w (LinearMap.mem_ker.mp hw)
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr hf.symm)
  obtain ⟨C, hC, bound⟩ := (exists_defect_bound_iff defect detector).mpr hker
  refine ⟨C, hC, fun w g hg => (bound w).trans ?_⟩
  have hz : X.starProjection g = 0 := LinearMap.mem_ker.mp (X.ker_starProjection ▸ horth hg)
  have hp : detector w = X.starProjection ((w : E) - g) := by
    rw [map_sub, hz, sub_zero]
    rfl
  rw [hp]
  exact mul_le_mul_of_nonneg_left (X.norm_starProjection_apply_le _) hC

/-- Only the span of the test functionals on the finite trial space matters.
Choose a finite subfamily of actual tests and use their physical projection norm. -/
theorem exists_finite_pairing_bound {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (embed defect : V →ₗ[ℝ] E) (tests : Set E)
    (detect : ∀ v, (∀ z ∈ tests, inner ℝ z (embed v) = 0) → defect v = 0) :
    ∃ (n : ℕ) (test : Fin n → E), (∀ i, test i ∈ tests) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ v (g : E), (∀ i, inner ℝ (test i) g = 0) →
        ‖defect v‖ ≤ C * ‖embed v - g‖ := by
  let pairing (z : E) : Module.Dual ℝ V := (innerSL ℝ z).toLinearMap.comp embed
  obtain ⟨generators, hmem, hspan, _⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℝ (pairing '' tests)
  choose test htest hpairing using hmem
  let X := Submodule.span ℝ (Set.range test)
  letI : FiniteDimensional ℝ X := FiniteDimensional.span_of_finite ℝ (Set.finite_range test)
  let detector := X.starProjection.toLinearMap.comp embed
  have hker : LinearMap.ker detector ≤ LinearMap.ker defect := by
    intro v hv
    have hx : embed v ∈ Xᗮ := by
      rw [← X.ker_starProjection]
      exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hv)
    have hvanish : Submodule.span ℝ (Set.range generators) ≤
        LinearMap.ker (Module.Dual.eval ℝ V v) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [← hpairing i]
      exact LinearMap.mem_ker.mpr (Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self i)) hx)
    refine LinearMap.mem_ker.mpr (detect v fun z hz => ?_)
    change Module.Dual.eval ℝ V v (pairing z) = 0
    apply LinearMap.mem_ker.mp
    apply hvanish
    rw [hspan]
    exact Submodule.subset_span ⟨z, hz, rfl⟩
  obtain ⟨C, hC, bound⟩ := (exists_defect_bound_iff defect detector).mpr hker
  refine ⟨_, test, htest, C, hC, fun v g hg => (bound v).trans ?_⟩
  have hgX : g ∈ Xᗮ := by
    apply (X.mem_orthogonal' g).2
    have h : X ≤ LinearMap.ker (innerSL ℝ g).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_ker.mpr (by simpa [real_inner_comm] using hg i)
    exact fun z hz => LinearMap.mem_ker.mp (h hz)
  have hz : X.starProjection g = 0 := LinearMap.mem_ker.mp (X.ker_starProjection ▸ hgX)
  have hp : detector v = X.starProjection (embed v - g) := by
    rw [map_sub, hz, sub_zero]
    rfl
  rw [hp]
  exact mul_le_mul_of_nonneg_left (X.norm_starProjection_apply_le _) hC

/-- The coarsened fresh field is an old competitor. Its correction bound controls
the minimum with the exterior frozen at the old optimum, including zero fresh error. -/
theorem frozen_competitive_of_old_candidate (old fresh frozen : Submodule ℝ E)
    [old.HasOrthogonalProjection] [fresh.HasOrthogonalProjection] [frozen.HasOrthogonalProjection]
    (hold : old ≤ fresh) (hfrozen : frozen ≤ fresh)
    {a q s : E} {C : ℝ} (hC : 0 ≤ C) (hs : s - a ∈ old)
    (correction : ‖affineMinimizer fresh a q - s‖ ≤ C * minimumError fresh a q) :
    let tH := affineMinimizer old a q
    minimumError fresh a q ≤ minimumError frozen tH q ∧
      minimumError frozen tH q ≤ minimumError old a q ∧
      minimumError old a q ≤ Real.sqrt (1 + C ^ 2) * minimumError fresh a q := by
  let tH := affineMinimizer old a q
  let tF := affineMinimizer frozen tH q
  have hF : tF - a ∈ fresh := by
    rw [← sub_add_sub_cancel tF tH a]
    exact fresh.add_mem (hfrozen (affineMinimizer_feasible frozen tH q))
      (hold (affineMinimizer_feasible old a q))
  change minimumError fresh a q ≤ minimumError frozen tH q ∧
    minimumError frozen tH q ≤ ‖q - tH‖ ∧
    minimumError old a q ≤ Real.sqrt (1 + C ^ 2) * minimumError fresh a q
  refine ⟨minimumError_le fresh hF, minimumError_le frozen (by simp), ?_⟩
  refine (minimumError_le old hs).trans ?_
  have hE : 0 ≤ minimumError fresh a q := norm_nonneg _
  have hS : 0 ≤ 1 + C ^ 2 := by positivity
  have hcorr := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC hE)).mpr correction
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hE)).mp
  rw [feasible_error_sq fresh (hold hs), mul_pow, Real.sq_sqrt hS]
  rw [mul_pow] at hcorr
  nlinarith only [hcorr]

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison
