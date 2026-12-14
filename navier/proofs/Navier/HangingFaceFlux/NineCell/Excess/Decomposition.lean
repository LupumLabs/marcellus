import Navier.HangingFaceFlux.RepairContract.FiniteComparison.LocalGlobal.Basic

/-! A weighted stable decomposition into the declared patch spaces controls the
global squared error by the weighted sum of patch excesses, with the same constant. -/

namespace Navier.HangingFaceFlux.NineCell.Excess

open Navier.HangingFaceFlux.RepairContract.FiniteComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} (V : ι → Submodule ℝ E) [∀ i, (V i).HasOrthogonalProjection]

/-- An exact decomposition into `V i` with squared cost weighted by `1 / w i` gives the
detector bound with weights `w i` and the same constant `C`. -/
theorem norm_sq_le_of_weighted_stable_decomposition (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) {e : E} {part : ι → E}
    (hmem : ∀ i ∈ s, part i ∈ V i) (hsum : ∑ i ∈ s, part i = e) {C : ℝ}
    (hC : ∑ i ∈ s, ‖part i‖ ^ 2 / w i ≤ C * ‖e‖ ^ 2) :
    ‖e‖ ^ 2 ≤ C * ∑ i ∈ s, w i * ‖(V i).starProjection e‖ ^ 2 := by
  rcases eq_or_ne e 0 with rfl | he
  · simp
  have hdet : 0 ≤ ∑ i ∈ s, w i * ‖(V i).starProjection e‖ ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi).le (sq_nonneg _)
  have hcs : (‖e‖ ^ 2) ^ 2 ≤
      (∑ i ∈ s, ‖part i‖ ^ 2 / w i) * ∑ i ∈ s, w i * ‖(V i).starProjection e‖ ^ 2 := by
    rw [LocalGlobal.norm_sq_eq_sum_inner V s hmem hsum]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun i hi => div_nonneg (sq_nonneg _) (hw i hi).le)
      (fun i hi => mul_nonneg (hw i hi).le (sq_nonneg _)) ?_
    intro i hi
    calc
      (inner ℝ ((V i).starProjection e) (part i)) ^ 2
          = |inner ℝ ((V i).starProjection e) (part i)| ^ 2 := (sq_abs _).symm
      _ ≤ (‖(V i).starProjection e‖ * ‖part i‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = (‖part i‖ ^ 2 / w i) * (w i * ‖(V i).starProjection e‖ ^ 2) := by
        rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (hw i hi).ne', mul_comm]
  refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos (norm_pos_iff.mpr he))
  calc
    ‖e‖ ^ 2 * ‖e‖ ^ 2
        ≤ (∑ i ∈ s, ‖part i‖ ^ 2 / w i) * ∑ i ∈ s, w i * ‖(V i).starProjection e‖ ^ 2 := by
          simpa only [← pow_two] using hcs
    _ ≤ (C * ‖e‖ ^ 2) * ∑ i ∈ s, w i * ‖(V i).starProjection e‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hC hdet
    _ = (C * ∑ i ∈ s, w i * ‖(V i).starProjection e‖ ^ 2) * ‖e‖ ^ 2 :=
      mul_right_comm _ _ _

/-- A nonzero error invisible to every selected projection rules out each real constant. -/
theorem not_norm_sq_le_of_projections_zero (s : Finset ι) (w : ι → ℝ) {e : E}
    (he : e ≠ 0) (hzero : ∀ i ∈ s, (V i).starProjection e = 0) (C : ℝ) :
    ¬ ‖e‖ ^ 2 ≤ C * ∑ i ∈ s, w i * ‖(V i).starProjection e‖ ^ 2 := by
  rw [Finset.sum_eq_zero (fun i hi => by simp [hzero i hi]), mul_zero]
  exact not_le_of_gt (sq_pos_of_pos (norm_pos_iff.mpr he))

/-- The squared mismatch removed by the optimal patch repair is the squared projection of
the error relative to the global affine minimizer. -/
theorem local_excess_eq_projection_sq {W : Submodule ℝ E} {i : ι} (hVW : V i ≤ W)
    {q u ustar : E} (hmin : ∀ v ∈ W, ‖ustar - q‖ ≤ ‖ustar + v - q‖) :
    ‖u - q‖ ^ 2 - ‖LocalGlobal.localRepair V i q u - q‖ ^ 2 =
      ‖(V i).starProjection (u - ustar)‖ ^ 2 :=
  (LocalGlobal.norm_sq_sub_localRepair V i q u).trans (LocalGlobal.localGain_eq V hVW hmin)

/-- The weighted stable decomposition bound applied to the actual decreases in squared
mismatch under the individual patch repairs. -/
theorem excess_le_of_weighted_stable_decomposition (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) {W : Submodule ℝ E} (hVW : ∀ i ∈ s, V i ≤ W)
    {q u ustar : E} (hmin : ∀ v ∈ W, ‖ustar - q‖ ≤ ‖ustar + v - q‖)
    {part : ι → E} (hmem : ∀ i ∈ s, part i ∈ V i) (hsum : ∑ i ∈ s, part i = u - ustar)
    {C : ℝ} (hC : ∑ i ∈ s, ‖part i‖ ^ 2 / w i ≤ C * ‖u - ustar‖ ^ 2) :
    ‖u - q‖ ^ 2 - ‖ustar - q‖ ^ 2 ≤
      C * ∑ i ∈ s, w i * (‖u - q‖ ^ 2 - ‖LocalGlobal.localRepair V i q u - q‖ ^ 2) := by
  have hu : u - ustar ∈ W := hsum ▸ W.sum_mem fun i hi => hVW i hi (hmem i hi)
  rw [LocalGlobal.excess_eq hu hmin,
    Finset.sum_congr rfl (fun i hi =>
      congrArg (w i * ·) (local_excess_eq_projection_sq V (hVW i hi) hmin))]
  exact norm_sq_le_of_weighted_stable_decomposition V s w hw hmem hsum hC

end Navier.HangingFaceFlux.NineCell.Excess
