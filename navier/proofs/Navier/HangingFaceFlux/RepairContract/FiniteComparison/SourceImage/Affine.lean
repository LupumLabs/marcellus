import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! A homogeneous comparison on the translated affine image `Y - b` holds exactly
when it holds on the span of `Y` and `b`. Directions with zero anchor coefficient follow by a
direct scaling bound, without limits. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A comparison on every `s • y - b` gives the comparison on `y`. The defect grows linearly in
`s` while the translation stays bounded. -/
private theorem comparison_of_scaled (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    {y b : E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 < s → ‖s • y - b‖ ≤ c * ‖W.starProjection (s • y - b)‖) :
    ‖y‖ ≤ c * ‖W.starProjection y‖ := by
  refine le_of_not_gt fun hlt => ?_
  set δ := ‖y‖ - c * ‖W.starProjection y‖
  have hδ : 0 < δ := sub_pos.mpr hlt
  set K := ‖b‖ + c * ‖W.starProjection b‖
  have hK : 0 ≤ K := by positivity
  set s := (K + 1) / δ
  have hs : 0 < s := div_pos (by linarith) hδ
  have hsδ : s * δ = K + 1 := div_mul_cancel₀ _ hδ.ne'
  have hlow : s * ‖y‖ - ‖b‖ ≤ ‖s • y - b‖ := by
    have := norm_sub_norm_le (s • y) b
    rwa [norm_smul, Real.norm_of_nonneg hs.le] at this
  have hup : ‖W.starProjection (s • y - b)‖ ≤ s * ‖W.starProjection y‖ + ‖W.starProjection b‖ := by
    have := norm_sub_le (W.starProjection (s • y)) (W.starProjection b)
    rwa [← map_sub, map_smul, norm_smul, Real.norm_of_nonneg hs.le] at this
  have hmain := (hlow.trans (h s hs)).trans (mul_le_mul_of_nonneg_left hup hc)
  have : s * δ ≤ K := by
    simp only [δ, K]
    nlinarith
  linarith

/-- The comparison on the affine image `{y - b | y ∈ Y}` is the comparison on `Y ⊔ ℝ ∙ b`. No
sign condition on `c` is needed. -/
theorem comparison_affine_iff_span (W Y : Submodule ℝ E) [W.HasOrthogonalProjection] (b : E)
    (c : ℝ) :
    (∀ y ∈ Y, ‖y - b‖ ≤ c * ‖W.starProjection (y - b)‖) ↔
      ∀ v ∈ Y ⊔ ℝ ∙ b, ‖v‖ ≤ c * ‖W.starProjection v‖ := by
  constructor
  · intro h v hv
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rcases lt_or_ge c 0 with hc | hc
    · have hzero (x : E) (hx : ‖x‖ ≤ c * ‖W.starProjection x‖) : x = 0 := by
        have := norm_nonneg (W.starProjection x)
        exact norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg x))
      have hb : b = 0 := by
        have := hzero _ (h 0 Y.zero_mem)
        rwa [zero_sub, neg_eq_zero] at this
      have hy0 : y = 0 := by
        have := hzero _ (h y hy)
        rwa [hb, sub_zero] at this
      rw [hy0, hb, smul_zero, add_zero, map_zero, norm_zero, mul_zero]
    rcases eq_or_ne t 0 with rfl | ht
    · rw [zero_smul, add_zero]
      exact comparison_of_scaled W hc fun s _ => h _ (Y.smul_mem s hy)
    · have heq : y + t • b = (-t) • ((-t⁻¹) • y - b) := by
        rw [smul_sub, smul_smul, neg_mul_neg, mul_inv_cancel₀ ht, one_smul, neg_smul,
          sub_neg_eq_add]
      rw [heq, map_smul, norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h _ (Y.smul_mem _ hy)) (norm_nonneg _)
  · intro h y hy
    exact h _ (Submodule.sub_mem _ (Submodule.mem_sup_left hy)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)))

/-- A shift inside the image costs nothing: the affine and linear comparisons agree. -/
theorem comparison_affine_iff_of_mem (W Y : Submodule ℝ E) [W.HasOrthogonalProjection] {b : E}
    (hb : b ∈ Y) (c : ℝ) :
    (∀ y ∈ Y, ‖y - b‖ ≤ c * ‖W.starProjection (y - b)‖) ↔
      ∀ v ∈ Y, ‖v‖ ≤ c * ‖W.starProjection v‖ := by
  rw [comparison_affine_iff_span W Y b c,
    sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem b Y).mpr hb)]

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage
