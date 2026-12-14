import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Family

/-! # Lipschitz `L²`-to-sup interpolation

Let `h > 0`, `D > 0`, `g : [0, h] → E`, `E` any normed group, be `2D`-Lipschitz, and `‖g t₀‖ = m`
for some `t₀ ∈ [0, h]`. Within distance `ρ = m/(4D)` of `t₀` the norm stays at least `m/2`,
and `[0, h]` contains a subinterval of length `min h ρ` inside that neighbourhood. Hence
`∫₀ʰ ‖g‖² ≥ (m²/4) min(h, m/(4D))`, the report's (8.3), or equivalently
`m ≤ max(2q/√h, (16 D q²)^(1/3))` with `q² = ∫₀ʰ ‖g‖²`. No Sobolev embedding is used and the
dimension does not enter.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

/-- S2 (eq. 8.3). -/
theorem interpolation {g : ℝ → E} {h D m t₀ : ℝ} (hh : 0 < h) (hD : 0 < D)
    (lip : ∀ x ∈ Icc 0 h, ∀ y ∈ Icc 0 h, ‖g x - g y‖ ≤ 2 * D * |x - y|)
    (ht₀ : t₀ ∈ Icc 0 h) (hm : ‖g t₀‖ = m) :
    m ^ 2 / 4 * min h (m / (4 * D)) ≤ ∫ t in (0 : ℝ)..h, ‖g t‖ ^ 2 := by
  have m0 : 0 ≤ m := hm ▸ norm_nonneg _
  set ρ := m / (4 * D) with hρ
  set ℓ := min h ρ with hℓ
  have ρ0 : 0 ≤ ρ := div_nonneg m0 (by positivity)
  have ℓ0 : 0 ≤ ℓ := le_min hh.le ρ0
  have ℓh : ℓ ≤ h := min_le_left _ _
  have ℓρ : ℓ ≤ ρ := min_le_right _ _
  have cont : ContinuousOn (fun t => ‖g t‖ ^ 2) (Icc 0 h) := by
    have : ContinuousOn g (Icc 0 h) :=
      (LipschitzOnWith.of_dist_le_mul (K := (2 * D).toNNReal) fun x hx y hy => by
        rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
        exact lip x hx y hy).continuousOn
    exact (continuous_norm.comp_continuousOn this).pow 2
  have int : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume 0 h :=
    (cont.mono (by rw [uIcc_of_le hh.le])).intervalIntegrable
  -- A subinterval `[α, α + ℓ]` of `[0, h]` within `ρ` of `t₀`.
  obtain ⟨α, α0, αh, near⟩ : ∃ α, 0 ≤ α ∧ α + ℓ ≤ h ∧
      ∀ t ∈ Icc α (α + ℓ), |t - t₀| ≤ ρ := by
    by_cases fits : t₀ + ℓ ≤ h
    · refine ⟨t₀, ht₀.1, fits, fun t ht => ?_⟩
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · push Not at fits
      refine ⟨h - ℓ, by linarith, by linarith, fun t ht => ?_⟩
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2, ht₀.2]
  have floor : ∀ t ∈ Icc α (α + ℓ), m ^ 2 / 4 ≤ ‖g t‖ ^ 2 := by
    intro t ht
    have mem : t ∈ Icc 0 h := ⟨α0.trans ht.1, ht.2.trans αh⟩
    have d := lip t mem t₀ ht₀
    have tri : ‖g t₀‖ ≤ ‖g t‖ + ‖g t - g t₀‖ := by
      calc ‖g t₀‖ = ‖g t - (g t - g t₀)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    have close : 2 * D * |t - t₀| ≤ m / 2 := by
      have := near t ht
      calc 2 * D * |t - t₀| ≤ 2 * D * ρ := by gcongr
        _ = m / 2 := by rw [hρ]; field_simp; ring
    have half : m / 2 ≤ ‖g t‖ := by linarith
    nlinarith [norm_nonneg (g t)]
  calc m ^ 2 / 4 * ℓ = ∫ _ in α..α + ℓ, m ^ 2 / 4 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
    _ ≤ ∫ t in α..α + ℓ, ‖g t‖ ^ 2 := by
        have sub : uIcc α (α + ℓ) ⊆ uIcc 0 h := by
          rw [uIcc_of_le (by linarith), uIcc_of_le hh.le]
          exact Icc_subset_Icc α0 αh
        exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (int.mono_set sub) floor
    _ ≤ ∫ t in (0 : ℝ)..h, ‖g t‖ ^ 2 :=
        intervalIntegral.integral_mono_interval α0 (by linarith) αh
          (.of_forall fun _ => sq_nonneg _) int

/-- S2, equivalent form: with `I = ∫₀ʰ ‖g‖²`, either `m ≤ 2√I/√h` or `m³ ≤ 16 D I`; so
`m ≤ max (2√I/√h) ((16 D I)^(1/3))`. -/
theorem interpolation_max {g : ℝ → E} {h D m t₀ : ℝ} (hh : 0 < h) (hD : 0 < D)
    (lip : ∀ x ∈ Icc 0 h, ∀ y ∈ Icc 0 h, ‖g x - g y‖ ≤ 2 * D * |x - y|)
    (ht₀ : t₀ ∈ Icc 0 h) (hm : ‖g t₀‖ = m) :
    m ≤ max (2 * Real.sqrt (∫ t in (0 : ℝ)..h, ‖g t‖ ^ 2) / Real.sqrt h)
      ((16 * D * ∫ t in (0 : ℝ)..h, ‖g t‖ ^ 2) ^ (1 / 3 : ℝ)) := by
  have main := interpolation hh hD lip ht₀ hm
  set I := ∫ t in (0 : ℝ)..h, ‖g t‖ ^ 2
  have m0 : 0 ≤ m := hm ▸ norm_nonneg _
  rcases le_total h (m / (4 * D)) with c | c
  · rw [min_eq_left c] at main
    refine le_max_of_le_left ?_
    have hs := Real.sqrt_pos.2 hh
    rw [le_div_iff₀ hs]
    have : m * Real.sqrt h = Real.sqrt (m ^ 2 * h) := by
      rw [Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq m0]
    rw [this, show 2 * Real.sqrt I = Real.sqrt (4 * I) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  · rw [min_eq_right c] at main
    refine le_max_of_le_right ?_
    have cube : m ^ 3 ≤ 16 * D * I := by
      have e : m ^ 2 / 4 * (m / (4 * D)) = m ^ 3 / (16 * D) := by field_simp; ring
      rw [e, div_le_iff₀ (by positivity)] at main
      linarith
    have : m = (m ^ 3) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul m0]
      norm_num
    rw [this]
    exact Real.rpow_le_rpow (by positivity) cube (by norm_num)

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability
