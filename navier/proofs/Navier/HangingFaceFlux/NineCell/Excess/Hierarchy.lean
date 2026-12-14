import Navier.HangingFaceFlux.NineCell.Excess.Gram
import Navier.HangingFaceFlux.NineCell.Excess.Hierarchy.NativeParent
import Navier.HangingFaceFlux.NineCell.Excess.Hierarchy.NativeFaceEnergy
import Navier.HangingFaceFlux.NineCell.Excess.Hierarchy.Trace
import Navier.HangingFaceFlux.NineCell.Excess.Hierarchy.Telescope

/-! Consequences of the historical refinement telescope for affine patch
repairs and their finite normal-equation detector matrices. -/

namespace Navier.HangingFaceFlux.NineCell.Excess.Hierarchy

open RepairContract.FiniteComparison
open scoped Matrix

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : ℕ → Type*} [∀ k, NormedAddCommGroup (L k)] [∀ k, InnerProductSpace ℝ (L k)]
  {κ : ℕ → Type*} (P : ∀ k, L k →ₗᵢ[ℝ] E) (patch : ∀ k, Finset (κ k))
  (V : ∀ k, κ k → Submodule ℝ E) [∀ k i, (V k i).HasOrthogonalProjection]

/-- The actual decreases in squared mismatch under the historical patch
repairs control the global excess above the affine minimizer. -/
theorem repair_excess_bound (root : ∀ x : L 0, x = 0) (D : ℕ)
    (steps : ∀ k, k < D → Step (P k) (P (k+1)) (patch k) (V k)) (e : L D)
    {W : Submodule ℝ E} {q u ustar : E} (he : P D e = u - ustar)
    (hW : u - ustar ∈ W) (hVW : ∀ k < D, ∀ i ∈ patch k, V k i ≤ W)
    (hmin : ∀ v ∈ W, ‖ustar - q‖ ≤ ‖ustar + v - q‖) :
    ‖u - q‖ ^ 2 - ‖ustar - q‖ ^ 2 ≤ detectorConstant D *
      ∑ k ∈ Finset.range D, ∑ i ∈ patch k,
        (‖u - q‖ ^ 2 - ‖LocalGlobal.localRepair (V k) i q u - q‖ ^ 2) := by
  rw [LocalGlobal.excess_eq hW hmin, ← he]
  refine (projection_bound P patch V root D steps e).trans_eq (congrArg (detectorConstant D * ·) ?_)
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun i hi => ?_
  rw [local_excess_eq_projection_sq (V k) (hVW k (Finset.mem_range.mp hk) i hi) hmin, he]

theorem detectorConstant_pos {D : ℕ} (hD : 0 < D) : 0 < detectorConstant D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  rw [detectorConstant_succ]
  linarith [detectorConstant_nonneg k]

/-- Given physical Gram pairings and the patch normal equations, the
coefficient detector has the evaluated floor on the range of the finest
native embedding. Positive depth avoids taking the reciprocal of the
zero-depth coefficient. -/
theorem gram_floor (root : ∀ x : L 0, x = 0) (D : ℕ) (hD : 0 < D)
    (steps : ∀ k, k < D → Step (P k) (P (k+1)) (patch k) (V k))
    {n : Type*} [Fintype n] {m : Sigma κ → Type*} [∀ j, Fintype (m j)]
    (Z : n → E) (globalSpan : Submodule.span ℝ (Set.range Z) = (P D).toLinearMap.range)
    (Zpatch : ∀ j, m j → E) (patchSpan : ∀ j ∈ (Finset.range D).sigma patch,
      Submodule.span ℝ (Set.range (Zpatch j)) = V j.1 j.2)
    (M : Matrix n n ℝ) (mass : ∀ j k, M j k = inner ℝ (Z j) (Z k))
    (A : ∀ j, Matrix (m j) (m j) ℝ) (B Y : ∀ j, Matrix (m j) n ℝ)
    (patchGram : ∀ j ∈ (Finset.range D).sigma patch, ∀ a b,
      A j a b = inner ℝ (Zpatch j a) (Zpatch j b))
    (coupling : ∀ j ∈ (Finset.range D).sigma patch, ∀ a b, B j a b = inner ℝ (Zpatch j a) (Z b))
    (solves : ∀ j ∈ (Finset.range D).sigma patch, A j * Y j = B j) (y : n → ℝ) :
    0 ≤ y ⬝ᵥ (((∑ j ∈ (Finset.range D).sigma patch, (B j)ᵀ * Y j) -
      (detectorConstant D)⁻¹ • M) *ᵥ y) := by
  let spaces (j : Sigma κ) := V j.1 j.2
  letI (j : Sigma κ) : (spaces j).HasOrthogonalProjection := inferInstanceAs
    (V j.1 j.2).HasOrthogonalProjection
  have hfloor : ∀ v ∈ (P D).toLinearMap.range, (detectorConstant D)⁻¹ * ‖v‖ ^ 2 ≤
      ∑ j ∈ (Finset.range D).sigma patch, (1 : ℝ) * ‖(spaces j).starProjection v‖ ^ 2 := by
    rintro _ ⟨e, rfl⟩
    simp only [one_mul, Finset.sum_sigma, spaces, LinearIsometry.coe_toLinearMap]
    have h := mul_le_mul_of_nonneg_left (projection_bound P patch V root D steps e)
      (inv_nonneg.mpr (detectorConstant_nonneg D))
    rwa [← mul_assoc, inv_mul_cancel₀ (detectorConstant_pos hD).ne', one_mul] at h
  simpa only [one_smul] using
    (gram_form_nonneg_iff_projection_floor ((Finset.range D).sigma patch) (fun _ => 1)
      _ Z globalSpan spaces Zpatch patchSpan M mass A B Y patchGram coupling solves _).2 hfloor y

end
end Navier.HangingFaceFlux.NineCell.Excess.Hierarchy
