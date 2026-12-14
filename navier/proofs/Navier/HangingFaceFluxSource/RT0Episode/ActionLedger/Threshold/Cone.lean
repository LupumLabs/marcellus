import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold.Transfer

/-! # Cone threshold (I1)

On an open interval, continuous `H` and `v ≥ 0` such that no continuous nonnegative same-mass
replacement of `v` on a compact subinterval lowers `∫ H (z - v)`. If `v > 0` somewhere, `H`
takes its least value at every point with `v > 0`: there is `k` with `H ≥ k` on the interval and
`H = k` where `v > 0`.
One constant serves the whole interval because a donor and a receiver always lie in one compact
subinterval. With `v = 0` throughout no donor exists and any lower bound of `H` is a level.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold

/-- A point with positive rate carries the least value of `H` on the interval. -/
theorem cone_level_le {I : Set ℝ} {H v : ℝ → ℝ} (hI : IsOpen I) (hI' : I.OrdConnected)
    (hH : ContinuousOn H I) (hv : ContinuousOn v I) (hv0 : ∀ t ∈ I, 0 ≤ v t)
    (transfer : ∀ α β, α < β → Icc α β ⊆ I → ∀ z : ℝ → ℝ, ContinuousOn z (Icc α β) →
      (∀ t ∈ Icc α β, 0 ≤ z t) → ∫ t in α..β, z t = ∫ t in α..β, v t →
      0 ≤ ∫ t in α..β, H t * (z t - v t))
    {t₀ t : ℝ} (h₀ : t₀ ∈ I) (ht : t ∈ I) (hpos : 0 < v t₀) : H t₀ ≤ H t :=
  level_le_of_transfer (u := fun s => v s + 1) hI hI' hH hv (hv.add continuousOn_const) hv0
    (fun s _ => by linarith) (fun α β hαβ hsub z hz hband hmass =>
      transfer α β hαβ hsub z hz (fun s hs => (hband s hs).1) hmass) h₀ ht hpos (by linarith)

/-- I1 at a point with positive rate: the level is `H t₀`, the least value of `H`. -/
theorem cone_threshold_of_pos {I : Set ℝ} {H v : ℝ → ℝ} (hI : IsOpen I) (hI' : I.OrdConnected)
    (hH : ContinuousOn H I) (hv : ContinuousOn v I) (hv0 : ∀ t ∈ I, 0 ≤ v t)
    (transfer : ∀ α β, α < β → Icc α β ⊆ I → ∀ z : ℝ → ℝ, ContinuousOn z (Icc α β) →
      (∀ t ∈ Icc α β, 0 ≤ z t) → ∫ t in α..β, z t = ∫ t in α..β, v t →
      0 ≤ ∫ t in α..β, H t * (z t - v t))
    {t₀ : ℝ} (h₀ : t₀ ∈ I) (hpos : 0 < v t₀) :
    (∀ t ∈ I, H t₀ ≤ H t) ∧ ∀ t ∈ I, 0 < v t → H t = H t₀ :=
  ⟨fun _ ht => cone_level_le hI hI' hH hv hv0 transfer h₀ ht hpos, fun _ ht hp =>
    le_antisymm (cone_level_le hI hI' hH hv hv0 transfer ht h₀ hp)
      (cone_level_le hI hI' hH hv hv0 transfer h₀ ht hpos)⟩

/-- With `v = 0` throughout, every lower bound of `H` is a level; no transfer is used. -/
theorem cone_threshold_zero {I : Set ℝ} {H v : ℝ → ℝ} (hv : ∀ t ∈ I, v t = 0) {k : ℝ}
    (hk : ∀ t ∈ I, k ≤ H t) : (∀ t ∈ I, k ≤ H t) ∧ ∀ t ∈ I, 0 < v t → H t = k :=
  ⟨hk, fun t ht hp => absurd hp (by rw [hv t ht]; exact lt_irrefl 0)⟩

/-- I1. `H` bounded below is assumed only for a rate vanishing on the whole interval. -/
theorem cone_threshold {I : Set ℝ} {H v : ℝ → ℝ} (hI : IsOpen I) (hI' : I.OrdConnected)
    (hH : ContinuousOn H I) (hv : ContinuousOn v I) (hv0 : ∀ t ∈ I, 0 ≤ v t)
    (hbdd : (∀ t ∈ I, v t = 0) → BddBelow (H '' I))
    (transfer : ∀ α β, α < β → Icc α β ⊆ I → ∀ z : ℝ → ℝ, ContinuousOn z (Icc α β) →
      (∀ t ∈ Icc α β, 0 ≤ z t) → ∫ t in α..β, z t = ∫ t in α..β, v t →
      0 ≤ ∫ t in α..β, H t * (z t - v t)) :
    ∃ k : ℝ, (∀ t ∈ I, k ≤ H t) ∧ ∀ t ∈ I, 0 < v t → H t = k := by
  by_cases h : ∃ t₀ ∈ I, 0 < v t₀
  · obtain ⟨t₀, h₀, hpos⟩ := h
    exact ⟨H t₀, cone_threshold_of_pos hI hI' hH hv hv0 transfer h₀ hpos⟩
  · simp only [not_exists, not_and, not_lt] at h
    have zero : ∀ t ∈ I, v t = 0 := fun t ht => le_antisymm (h t ht) (hv0 t ht)
    obtain ⟨k, hk⟩ := hbdd zero
    exact ⟨k, cone_threshold_zero zero fun t ht => hk ⟨t, ht, rfl⟩⟩

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold
