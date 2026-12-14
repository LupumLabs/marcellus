import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Floor

/-! Compression of a physical cutoff to the native quotient. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The commutator on the quotient retains the ambient commutator and both terms
from projecting back into the admissible space. -/
theorem projected_cutoff_commutator (U W : Submodule ℝ E)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] (χ : E →L[ℝ] E) (u : U) :
    let P := U.starProjection
    let A := W.starProjection
    P (A (P (χ u))) - P (χ (P (A u))) =
      P (A (χ u) - χ (A u)) - P (A (χ u - P (χ u))) + P (χ (A u - P (A u))) := by
  dsimp only
  simp only [map_sub]
  abel

/-- The ambient weak projection of an exact compressed eigenvector has squared mass
λ(1−λ)‖u‖² outside the native quotient. -/
theorem compressed_eigen_off_space_sq (U W : Submodule ℝ E)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] {u : E} (hu : u ∈ U) {b : ℝ}
    (heig : U.starProjection (W.starProjection u) = b • u) :
    ‖W.starProjection u - U.starProjection (W.starProjection u)‖ ^ 2 = b * (1 - b) * ‖u‖ ^ 2 := by
  have hinner : ‖W.starProjection u‖ ^ 2 = b * ‖u‖ ^ 2 := by
    calc
      _ = inner ℝ (W.starProjection u) u := by
        rw [← real_inner_self_eq_norm_sq, inner_projection_projection]
      _ = inner ℝ (U.starProjection (W.starProjection u)) u := by
        rw [U.inner_starProjection_left_eq_right, U.starProjection_eq_self_iff.mpr hu]
      _ = _ := by rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hsplit := U.norm_sq_eq_add_norm_sq_starProjection (W.starProjection u)
  rw [Submodule.starProjection_orthogonal_val, hinner] at hsplit
  rw [heig, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hsplit
  rw [heig]
  nlinarith only [hsplit]

/-- Interior eigenvalues leave nonzero off-space mass even for an exact eigenvector. -/
theorem compressed_eigen_off_space_pos (U W : Submodule ℝ E)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] {u : E} (hu : u ∈ U) (hzero : u ≠ 0)
    {b : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1)
    (heig : U.starProjection (W.starProjection u) = b • u) :
    0 < ‖W.starProjection u - U.starProjection (W.starProjection u)‖ ^ 2 := by
  rw [compressed_eigen_off_space_sq U W hu heig]
  exact mul_pos (mul_pos hb₀ (sub_pos.mpr hb₁)) (pow_pos (norm_pos_iff.mpr hzero) _)

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
