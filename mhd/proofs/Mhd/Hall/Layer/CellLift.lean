import Mhd.Hall.Layer.SpectralCut

/-!
# Energy projection by cell averages

Work on the mean-zero spaces. A load `f` has potential `K f` and physical energy
`energy K f`. The only approximation hypothesis is cell Poincaré on these potentials.
-/

noncomputable section

namespace Mhd.HallLayer.CellLift

open SpectralCut
open scoped InnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `J` reconstructs cell constants, `P` averages and `B` inverts the compressed inverse. -/
structure Compression (J : E →ₗᵢ[ℂ] H) (P : H →ₗ[ℂ] E) (K : H →ₗ[ℂ] H)
    (B : E →ₗ[ℂ] E) (δ : ℝ) : Prop where
  adjoint : ∀ z f, ⟪J z, f⟫_ℂ = ⟪z, P f⟫_ℂ
  hK : K.IsPositive
  hB : B.IsPositive
  right_inv : ∀ z, P (K (J (B z))) = z
  nonneg : 0 ≤ δ
  poincare : ∀ f, ‖K f - J (P (K f))‖ ≤ δ * √(energy K f)

/-- Potential of the cell load with prescribed averages. -/
def lift (J : E →ₗᵢ[ℂ] H) (K : H →ₗ[ℂ] H) (B : E →ₗ[ℂ] E) : E →ₗ[ℂ] H :=
  K.comp (J.toLinearMap.comp B)

namespace Compression

variable {J : E →ₗᵢ[ℂ] H} {P : H →ₗ[ℂ] E} {K : H →ₗ[ℂ] H} {B : E →ₗ[ℂ] E}
  {δ : ℝ} (h : Compression J P K B δ)

include h

theorem adjoint_right (f : H) (z : E) : ⟪f, J z⟫_ℂ = ⟪P f, z⟫_ℂ := by
  rw [← inner_conj_symm, h.adjoint, inner_conj_symm]

theorem average_const (z : E) : P (J z) = z := by
  apply ext_inner_left ℂ
  intro w
  rw [← h.adjoint, J.inner_map_map]

theorem average_lift (z : E) : P (lift J K B z) = z := h.right_inv z

theorem ker_eq_bot : B.ker = ⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  exact Function.LeftInverse.injective (g := fun z ↦ P (K (J z))) h.right_inv

theorem norm_split (f : H) : ‖f - J (P f)‖ ^ 2 + ‖P f‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), h.adjoint_right, inner_self_eq_norm_sq, J.norm_map]
  ring

theorem norm_P_le (f : H) : ‖P f‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← h.norm_split f]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem norm_sub_le (f : H) : ‖f - J (P f)‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← h.norm_split f]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The lift has the stiffness of the ideal generator. -/
theorem lift_energy (z : E) : energy K (J (B z)) = energy B z := by
  rw [energy, h.adjoint, h.right_inv, h.hB.isSymmetric, energy]

/-- The projection error has zero cell averages. -/
theorem average_error (f : H) : P (K f - lift J K B (P (K f))) = 0 := by
  rw [map_sub, h.average_lift, sub_self]

/-- Testing the projection error against any lifted potential in the stiffness form. -/
theorem orthogonal (f : H) (z : E) :
    ⟪J (B z), K f - lift J K B (P (K f))⟫_ℂ = 0 := by
  rw [h.adjoint, h.average_error, inner_zero_right]

/-- Test the error against its own load. The lifted part drops out. -/
theorem error_test (f : H) :
    energy K (f - J (B (P (K f)))) = (⟪f, K f - lift J K B (P (K f))⟫_ℂ).re := by
  rw [energy, map_sub]
  change (⟪f - J (B (P (K f))), K f - lift J K B (P (K f))⟫_ℂ).re = _
  rw [inner_sub_left, h.orthogonal, sub_zero]

theorem energy_split (f : H) :
    energy K (f - J (B (P (K f)))) + energy B (P (K f)) = energy K f := by
  have cross : ⟪f, lift J K B (P (K f))⟫_ℂ = ⟪P (K f), B (P (K f))⟫_ℂ := by
    change ⟪f, K (J (B (P (K f))))⟫_ℂ = _
    rw [← h.hK.isSymmetric, h.adjoint_right]
  rw [h.error_test, inner_sub_right, cross, Complex.sub_re, energy, energy, sub_add_cancel]

theorem energy_le (f : H) : energy B (P (K f)) ≤ energy K f := by
  rw [← h.energy_split f]
  exact le_add_of_nonneg_left (h.hK.re_inner_nonneg_right _)

/-- Among potentials with given cell averages the lift minimizes physical energy. -/
theorem minimizes (z : E) (f : H) (hz : P (K f) = z) :
    energy K (J (B z)) ≤ energy K f := by
  rw [h.lift_energy, ← hz]
  exact h.energy_le f

theorem mass_identity (v z : E) :
    ⟪lift J K B v, lift J K B z⟫_ℂ = ⟪v, z⟫_ℂ +
      ⟪lift J K B v - J v, lift J K B z - J z⟫_ℂ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h.adjoint_right, h.adjoint,
    J.inner_map_map, h.average_lift, h.average_lift]
  ring

theorem lift_error (z : E) : ‖lift J K B z - J z‖ ≤ δ * √(energy B z) := by
  have hp := h.poincare (J (B z))
  rw [h.right_inv, h.lift_energy] at hp
  exact hp

theorem mass_error (v z : E) :
    ‖⟪lift J K B v, lift J K B z⟫_ℂ - ⟪v, z⟫_ℂ‖ ≤
      δ ^ 2 * √(energy B v) * √(energy B z) := by
  rw [h.mass_identity, add_sub_cancel_left]
  refine (norm_inner_le_norm ..).trans ?_
  have hd := h.nonneg
  exact (mul_le_mul (h.lift_error v) (h.lift_error z) (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

/-- Poincaré applied to the error uses only the part of the energy discarded. -/
theorem projection_error (f : H) :
    ‖K f - lift J K B (P (K f))‖ ≤ δ * √(energy K (f - J (B (P (K f))))) := by
  have hp := h.poincare (f - J (B (P (K f))))
  rw [map_sub, map_sub, h.right_inv, sub_self, map_zero, sub_zero] at hp
  exact hp

theorem projection_first (f : H) :
    ‖K f - lift J K B (P (K f))‖ ≤ δ * √(energy K f) := by
  refine (h.projection_error f).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) h.nonneg)
  exact (le_add_of_nonneg_right (h.hB.re_inner_nonneg_right (P (K f)))).trans_eq
    (h.energy_split f)

theorem projection_second (f : H) :
    ‖K f - lift J K B (P (K f))‖ ≤ δ ^ 2 * ‖f‖ := by
  let e := K f - lift J K B (P (K f))
  rcases (norm_nonneg e).eq_or_lt with he | he
  · exact he.symm.trans_le (by positivity)
  apply le_of_mul_le_mul_right _ he
  rw [← sq, mul_assoc]
  have hd := h.nonneg
  refine (pow_le_pow_left₀ (norm_nonneg _) (h.projection_error f) 2).trans ?_
  have hp : 0 ≤ energy K (f - J (B (P (K f)))) := h.hK.re_inner_nonneg_right _
  rw [mul_pow, Real.sq_sqrt hp, h.error_test]
  exact mul_le_mul_of_nonneg_left (re_inner_le_norm (𝕜 := ℂ) f e) (sq_nonneg _)

end Compression

end Mhd.HallLayer.CellLift
