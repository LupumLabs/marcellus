import Max.Hypotheses.PolyMax.Energy.Weighted.Limit

/-! # Comparing a weighted flux with an integrable source

Only a one-sided comparison is needed. The integrability of the
negative part of the weighted Laplacian is not assumed.
-/

namespace Max.Hypotheses.PolyMax.Energy.Flux

open Filter Topology MeasureTheory Laplacian
open scoped Real

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {m : Fin n → ℝ} {M b : ℝ} {f g φ : Space → ℝ}

theorem Law.upper {k : Space → ℝ} (h : Law p m M f g) (w : Weight p φ b)
    (ik : Integrable k) (bound : ∀ x, (∀ i, x ≠ p i) → f x * (Δ φ) x ≤ k x) :
    (∫ x, g x * φ x) ≤ (∫ x, k x) + 4 * π * ((∑ i, m i * φ (p i)) - M * b) := by
  obtain ⟨ψ, smooth, pos, le, one, comp, norm⟩ := exists_radial
  rw [← sub_le_iff_le_add]
  apply le_of_tendsto_of_tendsto (h.truncate_limit w smooth comp pos le one norm)
    (cutoff_integral_limit h.distinct ik smooth comp pos le one)
  filter_upwards [cutoff_good smooth comp pos le one h.distinct] with t ht
  obtain ⟨s, c, a, off⟩ := ht
  have i := h.integrable_truncation w s c off
  have j : Integrable (fun x => k x * cutoff ψ p t x) :=
    ik.locallyIntegrable.integrable_smul_right_of_hasCompactSupport s.continuous c
  apply integral_mono i j
  intro x
  by_cases hx : x ∈ tsupport (cutoff ψ p t)
  · exact mul_le_mul_of_nonneg_right (bound x (off x hx)) (a x)
  simp [image_eq_zero_of_notMem_tsupport hx]

end
end Max.Hypotheses.PolyMax.Energy.Flux
