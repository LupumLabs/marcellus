import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Basic

/-! Projection accounting across nested affine repair spaces. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Z W : Submodule ℝ E} [Z.HasOrthogonalProjection] [W.HasOrthogonalProjection]

/-- Testing an affine inclusion requires both the homogeneous directions and one anchor. -/
theorem affine_fiber_subset_iff (Z W : Submodule ℝ E) (a b : E) :
    (∀ t : E, t - a ∈ Z → t - b ∈ W) ↔ Z ≤ W ∧ a - b ∈ W := by
  constructor
  · intro subset
    have inherited : a - b ∈ W := subset a (by simp)
    refine ⟨fun v hv => ?_, inherited⟩
    have next := subset (v + a) (by simpa using hv)
    rw [show v = (v + a - b) - (a - b) by abel]
    exact W.sub_mem next inherited
  · rintro ⟨nested, inherited⟩ t ht
    rw [← sub_add_sub_cancel t a b]
    exact W.add_mem (nested ht) inherited

/-- The new affine fiber contains the old one if it contains the old anchor and directions. -/
theorem nested_projection_error_sq (nested : Z ≤ W) {a b q : E} (inherited : a - b ∈ W) :
    minimumError Z a q ^ 2 =
      minimumError W b q ^ 2 + ‖affineMinimizer W b q - affineMinimizer Z a q‖ ^ 2 := by
  apply feasible_error_sq W
  exact (affine_fiber_subset_iff Z W a b).2 ⟨nested, inherited⟩ _ (affineMinimizer_feasible Z a q)

/-- A checked factorization of the new constraint rows certifies homogeneous inclusion. -/
theorem constraint_fiber_subset_of_factor {D F : Type*}
    [AddCommGroup D] [Module ℝ D] [AddCommGroup F] [Module ℝ F]
    (oldData : E →ₗ[ℝ] D) (newData : E →ₗ[ℝ] F) (factor : D →ₗ[ℝ] F)
    (rows : factor.comp oldData = newData) {a b : E} (inherited : newData a = newData b) :
    LinearMap.ker oldData ≤ LinearMap.ker newData ∧ a - b ∈ LinearMap.ker newData := by
  constructor
  · intro t ht
    rw [LinearMap.mem_ker] at ht ⊢
    rw [← rows, LinearMap.comp_apply, ht, map_zero]
  · rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact inherited

/-- A common target gives one squared-energy account for the entire nested history. -/
theorem nested_projection_telescope (spaces : ℕ → Submodule ℝ E)
    [∀ i, (spaces i).HasOrthogonalProjection] (anchor : ℕ → E)
    (nested : ∀ i, spaces i ≤ spaces (i + 1))
    (inherited : ∀ i, anchor i - anchor (i + 1) ∈ spaces (i + 1)) (q : E) (n : ℕ) :
    minimumError (spaces 0) (anchor 0) q ^ 2 = minimumError (spaces n) (anchor n) q ^ 2 +
      ∑ i ∈ Finset.range n,
        ‖affineMinimizer (spaces (i + 1)) (anchor (i + 1)) q -
          affineMinimizer (spaces i) (anchor i) q‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have step := nested_projection_error_sq (q := q) (nested n) (inherited n)
    linarith only [step, ih]

/-- Over a nested history the local squared changes add up to the squared endpoint change. -/
theorem nested_projection_displacement_sq (spaces : ℕ → Submodule ℝ E)
    [∀ i, (spaces i).HasOrthogonalProjection] (anchor : ℕ → E)
    (nested : ∀ i, spaces i ≤ spaces (i + 1))
    (inherited : ∀ i, anchor i - anchor (i + 1) ∈ spaces (i + 1)) (q : E) (n : ℕ) :
    ‖affineMinimizer (spaces n) (anchor n) q - affineMinimizer (spaces 0) (anchor 0) q‖ ^ 2 =
      ∑ i ∈ Finset.range n,
        ‖affineMinimizer (spaces (i + 1)) (anchor (i + 1)) q -
          affineMinimizer (spaces i) (anchor i) q‖ ^ 2 := by
  have fromStart : ∀ i, anchor 0 - anchor i ∈ spaces i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← sub_add_sub_cancel (anchor 0) (anchor i) (anchor (i + 1))]
      exact (spaces (i + 1)).add_mem (nested i ih) (inherited i)
  have endpoint := nested_projection_error_sq (q := q)
    (monotone_nat_of_le_succ nested (Nat.zero_le n)) (fromStart n)
  linarith only [endpoint, nested_projection_telescope spaces anchor nested inherited q n]

theorem affineMinimizer_target_drift (Z : Submodule ℝ E) [Z.HasOrthogonalProjection]
    (a q q' : E) :
    affineMinimizer Z a q' - affineMinimizer Z a q = Z.starProjection (q' - q) := by
  simp only [affineMinimizer, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]

/-- Target drift permits exact reuse precisely when it annihilates the homogeneous directions. -/
theorem affineMinimizer_reuse_iff (Z : Submodule ℝ E) [Z.HasOrthogonalProjection]
    (a q q' : E) : affineMinimizer Z a q' = affineMinimizer Z a q ↔ q' - q ∈ Zᗮ := by
  rw [← sub_eq_zero, affineMinimizer_target_drift, ← Z.ker_starProjection]
  exact LinearMap.mem_ker.symm

/-- A reused optimum has this exact excess squared error at the new target. -/
theorem stale_optimum_error_sq (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] (a q q' : E) :
    ‖q' - affineMinimizer Z a q‖ ^ 2 =
      minimumError Z a q' ^ 2 + ‖Z.starProjection (q' - q)‖ ^ 2 := by
  rw [feasible_error_sq Z (affineMinimizer_feasible Z a q), affineMinimizer_target_drift]

private theorem residual_mem_orthogonal (Z : Submodule ℝ E) [Z.HasOrthogonalProjection]
    (a q : E) : q - affineMinimizer Z a q ∈ Zᗮ := by
  rw [affineMinimizer_residual]
  exact Z.sub_starProjection_mem_orthogonal _

/-- For nested directions, enrichment at the new target is orthogonal to projected drift. -/
theorem refined_target_change_sq (nested : Z ≤ W) (a b q q' : E) :
    ‖affineMinimizer W b q' - affineMinimizer Z a q‖ ^ 2 =
      ‖affineMinimizer W b q' - affineMinimizer Z a q'‖ ^ 2 +
        ‖Z.starProjection (q' - q)‖ ^ 2 := by
  have step : affineMinimizer W b q' - affineMinimizer Z a q' ∈ Zᗮ := by
    rw [show affineMinimizer W b q' - affineMinimizer Z a q' =
      (q' - affineMinimizer Z a q') - (q' - affineMinimizer W b q') by abel]
    exact Zᗮ.sub_mem (residual_mem_orthogonal Z a q')
      (Submodule.orthogonal_le nested (residual_mem_orthogonal W b q'))
  have orth := Submodule.inner_left_of_mem_orthogonal (Z.starProjection_apply_mem (q' - q)) step
  have normSplit := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
  rw [← affineMinimizer_target_drift Z a q q', sub_add_sub_cancel] at normSplit
  simpa only [affineMinimizer_target_drift, pow_two] using normSplit

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison
