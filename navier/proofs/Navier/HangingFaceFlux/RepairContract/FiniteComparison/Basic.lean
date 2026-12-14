import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! An affine repair shares an inherited feasible point with its continuous relaxation.
Finite tests bound the discrete residual after the homogeneous directions have been removed. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The nearest point in the affine repair space anchored at `a` with directions `Z`. -/
def affineMinimizer (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] (a q : E) : E :=
  a + Z.starProjection (q - a)

/-- The norm error attained by the nearest affine repair. -/
def minimumError (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] (a q : E) : ℝ :=
  ‖q - affineMinimizer Z a q‖

theorem affineMinimizer_feasible (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] (a q : E) :
    affineMinimizer Z a q - a ∈ Z := by
  rw [affineMinimizer, add_sub_cancel_left]
  exact Z.starProjection_apply_mem _

theorem affineMinimizer_residual (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] (a q : E) :
    q - affineMinimizer Z a q = (q - a) - Z.starProjection (q - a) := by
  unfold affineMinimizer
  abel

/-- This identity certifies optimality and gives the error of every feasible iterate. -/
theorem feasible_error_sq (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] {a q t : E}
    (ht : t - a ∈ Z) :
    ‖q - t‖ ^ 2 = minimumError Z a q ^ 2 + ‖affineMinimizer Z a q - t‖ ^ 2 := by
  have hdir : affineMinimizer Z a q - t ∈ Z := by
    rw [← sub_sub_sub_cancel_right (affineMinimizer Z a q) t a]
    exact Z.sub_mem (affineMinimizer_feasible Z a q) ht
  have hres : q - affineMinimizer Z a q ∈ Zᗮ := by
    rw [affineMinimizer_residual]
    exact Z.sub_starProjection_mem_orthogonal _
  unfold minimumError
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (Submodule.inner_left_of_mem_orthogonal hdir hres)
  simpa only [sub_add_sub_cancel, pow_two] using h

theorem minimumError_le (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] {a q t : E}
    (ht : t - a ∈ Z) : minimumError Z a q ≤ ‖q - t‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [feasible_error_sq Z ht]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem minimumError_eq_zero_iff (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] {a q : E} :
    minimumError Z a q = 0 ↔ q - a ∈ Z := by
  unfold minimumError
  rw [affineMinimizer_residual, norm_eq_zero, sub_eq_zero, eq_comm,
    Z.starProjection_eq_self_iff]

/-- The optimum is 1-Lipschitz with respect to the target for fixed affine data. -/
theorem minimumError_lipschitz (Z : Submodule ℝ E) [Z.HasOrthogonalProjection]
    (a q q' : E) : |minimumError Z a q - minimumError Z a q'| ≤ ‖q - q'‖ := by
  have h (x : E) : minimumError Z a x = ‖Zᗮ.starProjection (x - a)‖ := by
    rw [minimumError, affineMinimizer_residual, Submodule.starProjection_orthogonal_val]
  rw [h q, h q']
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← map_sub, sub_sub_sub_cancel_right]
  exact Zᗮ.norm_starProjection_apply_le _

/-- An additive target allowance extends any comparison evaluated at a represented target. -/
theorem comparison_with_target_error (Zd Zc : Submodule ℝ E)
    [Zd.HasOrthogonalProjection] [Zc.HasOrthogonalProjection]
    {a q qRep : E} {C d : ℝ} (hC : 0 ≤ C) (htarget : ‖q - qRep‖ ≤ d)
    (hcompare : minimumError Zd a qRep ≤ C * minimumError Zc a qRep) :
    minimumError Zd a q ≤ C * minimumError Zc a q + (C + 1) * d := by
  have hD := (abs_le.mp ((minimumError_lipschitz Zd a q qRep).trans htarget)).2
  have hC' := (abs_le.mp ((minimumError_lipschitz Zc a q qRep).trans htarget)).1
  have hmul := mul_le_mul_of_nonneg_left (show minimumError Zc a qRep ≤ minimumError Zc a q + d
    by linarith only [hC']) hC
  linarith only [hD, hcompare, hmul]

/-- A continuous repair difference that annihilates each named gradient is orthogonal to their
span. The inherited repair supplies the reference values for the tests. -/
theorem annihilates_span_of_agrees {ι : Type*} (grad : ι → E) (Z : Submodule ℝ E) (a : E)
    (agrees : ∀ t : E, t - a ∈ Z → ∀ i, inner ℝ (grad i) t = inner ℝ (grad i) a) :
    Z ≤ (Submodule.span ℝ (Set.range grad))ᗮ := by
  apply (Submodule.orthogonal_gc ℝ E _ Z).mpr
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  refine (Z.mem_orthogonal' _).mpr fun z hz => ?_
  have hm : z + a - a ∈ Z := by simpa using hz
  have he := agrees (z + a) hm i
  rw [inner_add_right] at he
  linarith

/-- Finite detection suffices for multiplicative comparison on the broken target space.
Both optima are attained at `affineMinimizer`. -/
theorem finite_comparison (V Zd Zc X : Submodule ℝ E)
    [Zd.HasOrthogonalProjection] [Zc.HasOrthogonalProjection] [X.HasOrthogonalProjection]
    (hZdV : Zd ≤ V) (hZdZc : Zd ≤ Zc) (hmatch : Zc ≤ Xᗮ)
    {a q : E} (htarget : q - a ∈ V) {C : ℝ} (hC : 0 ≤ C)
    (detect : ∀ r ∈ V ⊓ Zdᗮ, ‖r‖ ^ 2 ≤ C ^ 2 * ‖X.starProjection r‖ ^ 2) :
    minimumError Zd a q ≤ C * minimumError Zc a q ∧
      (minimumError Zd a q = 0 ↔ minimumError Zc a q = 0) := by
  let rd := q - affineMinimizer Zd a q
  let rc := q - affineMinimizer Zc a q
  have hrd : rd ∈ V ⊓ Zdᗮ := by
    change q - affineMinimizer Zd a q ∈ V ⊓ Zdᗮ
    rw [affineMinimizer_residual]
    exact ⟨V.sub_mem htarget (hZdV (Zd.starProjection_apply_mem _)),
      Zd.sub_starProjection_mem_orthogonal _⟩
  have hproj : X.starProjection rd = X.starProjection rc := by
    have hp (t : E) (ht : t - a ∈ Zc) : X.starProjection (t - a) = 0 := by
      exact LinearMap.mem_ker.mp (X.ker_starProjection ▸ hmatch ht)
    have hpd := hp _ (hZdZc (affineMinimizer_feasible Zd a q))
    have hpc := hp _ (affineMinimizer_feasible Zc a q)
    simpa [rd, rc, map_sub] using hpd.trans hpc.symm
  have hrc : ‖X.starProjection rd‖ ≤ ‖rc‖ := by
    rw [hproj]
    exact X.norm_starProjection_apply_le rc
  have hbound : minimumError Zd a q ≤ C * minimumError Zc a q := by
    change ‖rd‖ ≤ C * ‖rc‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    calc
      ‖rd‖ ^ 2 ≤ C ^ 2 * ‖X.starProjection rd‖ ^ 2 := detect rd hrd
      _ ≤ (C * ‖rc‖) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hrc)
          (sq_nonneg C)
  refine ⟨hbound, ⟨?_, ?_⟩⟩
  · intro h
    rw [minimumError_eq_zero_iff] at h ⊢
    exact hZdZc h
  · intro h
    rw [h, mul_zero] at hbound
    exact le_antisymm hbound (norm_nonneg _)

/-- A nonzero homogeneous-orthogonal residual invisible to the named tests rules out every
finite detection constant on the broken space. -/
theorem no_detection_of_invisible_residual (V Zd X : Submodule ℝ E) [X.HasOrthogonalProjection]
    {r : E} (hr : r ∈ V ⊓ Zdᗮ) (hinvisible : r ∈ Xᗮ) (hne : r ≠ 0) (C : ℝ) :
    ¬ ∀ w ∈ V ⊓ Zdᗮ, ‖w‖ ^ 2 ≤ C ^ 2 * ‖X.starProjection w‖ ^ 2 := by
  intro detect
  have hp : X.starProjection r = 0 := LinearMap.mem_ker.mp (X.ker_starProjection ▸ hinvisible)
  have h := detect r hr
  rw [hp, norm_zero, zero_pow two_ne_zero, mul_zero] at h
  exact (not_le_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hne))) h

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison
