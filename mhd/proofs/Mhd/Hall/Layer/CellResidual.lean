import Mhd.Hall.Layer.CellLift

/-!
# Low-frequency residual of the cell-average lift

Moving the spectral cutoff to the test vector costs one power of the frequency.
The test lift has prescribed averages, so only the unresolved part of the load acts on it.
-/

noncomputable section

namespace Mhd.HallLayer.CellLift

open SpectralCut
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {B : E →ₗ[ℂ] E}
  {r : ℝ}

namespace Compression

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : E →ₗᵢ[ℂ] H} {P : H →ₗ[ℂ] E} {K : H →ₗ[ℂ] H} {δ : ℝ}
  (h : Compression J P K B δ)

include h

/-- A residual is paired against the lift correction, which has zero cell averages. -/
theorem residual_pairing (z : E) (f : H) :
    ⟪z, P f - B (P (K f))⟫_ℂ = ⟪J z - lift J K B z, f - J (P f)⟫_ℂ := by
  have cross : ⟪lift J K B z, f⟫_ℂ = ⟪z, B (P (K f))⟫_ℂ := by
    change ⟪K (J (B z)), f⟫_ℂ = _
    rw [h.hK.isSymmetric, h.adjoint, h.hB.isSymmetric]
  rw [inner_sub_right, inner_sub_right, h.adjoint_right, map_sub, h.average_const,
    h.average_lift, sub_self, inner_zero_left, sub_zero, inner_sub_left, h.adjoint, cross]

theorem residual_pairing_bound (z : E) (f : H) :
    ‖⟪z, P f - B (P (K f))⟫_ℂ‖ ≤ δ * √(energy B z) * ‖f - J (P f)‖ := by
  rw [h.residual_pairing]
  refine (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [norm_sub_rev]
  exact h.lift_error z

variable [FiniteDimensional ℂ E]

theorem inverse_eq : inverse h.hB = P.comp (K.comp J.toLinearMap) := by
  have inj := LinearMap.ker_eq_bot.mp h.ker_eq_bot
  ext z
  obtain ⟨w, rfl⟩ := LinearMap.surjective_of_injective inj z
  change inverse h.hB (B w) = P (K (J (B w)))
  rw [h.right_inv]
  exact inj (reinvert h.hB w)

/-- The low residual costs only one frequency and vanishes for cell-constant loads. -/
theorem low_residual (hr : 0 < r) (f : H) :
    ‖low h.hB r (P f - B (P (K f)))‖ ≤ δ * r * ‖f - J (P f)‖ := by
  let z := low h.hB r (P f - B (P (K f)))
  have hd := h.nonneg
  rcases (norm_nonneg z).eq_or_lt with hz | hz
  · exact hz.symm.trans_le (by positivity)
  have he : √(energy B (low h.hB r z)) ≤ r * ‖z‖ := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow]
    exact ⟨by positivity, low_energy h.hB r z⟩
  apply le_of_mul_le_mul_right _ hz
  calc
    _ = ‖⟪z, low h.hB r (P f - B (P (K f)))⟫_ℂ‖ := by
      change ‖z‖ * ‖z‖ = ‖⟪z, z⟫_ℂ‖
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq]
    _ ≤ δ * √(energy B (low h.hB r z)) * ‖f - J (P f)‖ := by
      rw [← low_symmetric h.hB r]
      exact h.residual_pairing_bound _ _
    _ ≤ δ * (r * ‖z‖) * ‖f - J (P f)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hd) (norm_nonneg _)
    _ = _ := by ring

end Compression

end Mhd.HallLayer.CellLift
