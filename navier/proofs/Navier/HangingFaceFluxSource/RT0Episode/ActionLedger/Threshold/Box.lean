import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold.Transfer

/-! # Box threshold (I2), continuous version

On an open interval, continuous `H` and `0 ≤ w ≤ 1` such that no continuous same-mass
replacement `0 ≤ z ≤ 1` on a compact subinterval lowers `∫ H (z - w)`. Then `H` at a point with
`w > 0` is at most `H` at a point with `w < 1`, and a level `k` separates them: `H ≥ k` where
`w = 0`, `H = k` where `0 < w < 1`, `H ≤ k` where `w = 1`. In the saturated cases `w = 0`
throughout or `w = 1` throughout the level is any lower or upper bound of `H`; boundedness is
assumed only there.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold

/-- Donor below receiver: `w t₀ > 0` and `w t₁ < 1` give `H t₀ ≤ H t₁`. -/
theorem box_level_le {I : Set ℝ} {H w : ℝ → ℝ} (hI : IsOpen I) (hI' : I.OrdConnected)
    (hH : ContinuousOn H I) (hw : ContinuousOn w I) (hw01 : ∀ t ∈ I, 0 ≤ w t ∧ w t ≤ 1)
    (transfer : ∀ α β, α < β → Icc α β ⊆ I → ∀ z : ℝ → ℝ, ContinuousOn z (Icc α β) →
      (∀ t ∈ Icc α β, 0 ≤ z t ∧ z t ≤ 1) → ∫ t in α..β, z t = ∫ t in α..β, w t →
      0 ≤ ∫ t in α..β, H t * (z t - w t))
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ I) (h₁ : t₁ ∈ I) (hpos : 0 < w t₀) (hlt : w t₁ < 1) :
    H t₀ ≤ H t₁ :=
  level_le_of_transfer (u := fun _ => 1) hI hI' hH hw continuousOn_const
    (fun t ht => (hw01 t ht).1) (fun t ht => (hw01 t ht).2) transfer h₀ h₁ hpos hlt

/-- I2, saturated cases included. -/
theorem box_threshold {I : Set ℝ} {H w : ℝ → ℝ} (hI : IsOpen I) (hI' : I.OrdConnected)
    (hH : ContinuousOn H I) (hw : ContinuousOn w I) (hw01 : ∀ t ∈ I, 0 ≤ w t ∧ w t ≤ 1)
    (hlow : (∀ t ∈ I, w t = 0) → BddBelow (H '' I))
    (hhigh : (∀ t ∈ I, w t = 1) → BddAbove (H '' I))
    (transfer : ∀ α β, α < β → Icc α β ⊆ I → ∀ z : ℝ → ℝ, ContinuousOn z (Icc α β) →
      (∀ t ∈ Icc α β, 0 ≤ z t ∧ z t ≤ 1) → ∫ t in α..β, z t = ∫ t in α..β, w t →
      0 ≤ ∫ t in α..β, H t * (z t - w t)) :
    ∃ k : ℝ, (∀ t ∈ I, w t = 0 → k ≤ H t) ∧ (∀ t ∈ I, 0 < w t → w t < 1 → H t = k) ∧
      ∀ t ∈ I, w t = 1 → H t ≤ k := by
  have lev := fun {t₀ t₁ : ℝ} => box_level_le (t₀ := t₀) (t₁ := t₁) hI hI' hH hw hw01 transfer
  by_cases h0 : ∃ t ∈ I, 0 < w t
  · by_cases h1 : ∃ t ∈ I, w t < 1
    · obtain ⟨t₁, ht₁, hlt⟩ := h1
      obtain ⟨t₀, ht₀, hpos⟩ := h0
      set S := H '' {t | t ∈ I ∧ 0 < w t}
      have ne : S.Nonempty := ⟨H t₀, t₀, ⟨ht₀, hpos⟩, rfl⟩
      have bdd : BddAbove S := by
        refine ⟨H t₁, ?_⟩
        rintro _ ⟨t, ⟨ht, hp⟩, rfl⟩
        exact lev ht ht₁ hp hlt
      have below : ∀ t ∈ I, w t < 1 → sSup S ≤ H t := fun t ht hl => by
        refine csSup_le ne ?_
        rintro _ ⟨s, ⟨hs, hp⟩, rfl⟩
        exact lev hs ht hp hl
      refine ⟨sSup S, fun t ht hz => below t ht (by rw [hz]; norm_num),
        fun t ht hp hl => le_antisymm (le_csSup bdd ⟨t, ⟨ht, hp⟩, rfl⟩) (below t ht hl),
        fun t ht ho => le_csSup bdd ⟨t, ⟨ht, by rw [ho]; norm_num⟩, rfl⟩⟩
    · simp only [not_exists, not_and, not_lt] at h1
      have one : ∀ t ∈ I, w t = 1 := fun t ht => le_antisymm (hw01 t ht).2 (h1 t ht)
      obtain ⟨k, hk⟩ := hhigh one
      refine ⟨k, fun t ht hz => ?_, fun t ht _ hl => ?_, fun t ht _ => hk ⟨t, ht, rfl⟩⟩
      · rw [one t ht] at hz; norm_num at hz
      · rw [one t ht] at hl; exact absurd hl (lt_irrefl 1)
  · simp only [not_exists, not_and, not_lt] at h0
    have zero : ∀ t ∈ I, w t = 0 := fun t ht => le_antisymm (h0 t ht) (hw01 t ht).1
    obtain ⟨k, hk⟩ := hlow zero
    refine ⟨k, fun t ht _ => hk ⟨t, ht, rfl⟩, fun t ht hp _ => ?_, fun t ht ho => ?_⟩
    · rw [zero t ht] at hp; exact absurd hp (lt_irrefl 0)
    · rw [zero t ht] at ho; norm_num at ho

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold
