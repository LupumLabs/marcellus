import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Interpolation

/-! # Lipschitz `L¹`-to-sup interpolation

The `L¹` companion of `Interpolation`. Let `h > 0`, `D > 0`, `g : [0, h] → E` be
`2D`-Lipschitz with `‖g t₀‖ = m` for some `t₀ ∈ [0, h]`. Then
`∫₀ʰ ‖g‖ ≥ (m/2) min(h, m/(4D))` (`interpolation_l1`), or equivalently
`m ≤ max(2 q₁/h, √(8 D q₁))` with `q₁ = ∫₀ʰ ‖g‖` (`interpolation_l1_max`). And if `‖g‖ ≤ m` on
`[0, h]`, `h ≥ 0`, with `‖g‖` and `‖g‖²` interval integrable, then `∫₀ʰ ‖g‖² ≤ m ∫₀ʰ ‖g‖`
(`l2_sq_le_sup_mul_l1`).

Intended use, for a fixed horizon `h > 0` and a fixed `D`: a bound `q₁ ≤ C δ` on the `L¹` gap
of two velocities would give `m ≤ max(2 C δ / h, √(8 D C δ))` and then `q₂² ≤ m q₁`, that is
exponent one half in the sup norm and three quarters in `L²` for bounded `δ`, with no
displacement floor. The rates are not uniform in the horizon: the term `2 q₁ / h` stays
(`g = 1`, `h = δ` has `q₁ = δ` and `m = 1`). No such `L¹` bound is proved in this tree.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

/-- The `L¹` floor: `(m/2) min(h, m/(4D)) ≤ ∫₀ʰ ‖g‖`. -/
theorem interpolation_l1 {g : ℝ → E} {h D m t₀ : ℝ} (hh : 0 < h) (hD : 0 < D)
    (lip : ∀ x ∈ Icc 0 h, ∀ y ∈ Icc 0 h, ‖g x - g y‖ ≤ 2 * D * |x - y|)
    (ht₀ : t₀ ∈ Icc 0 h) (hm : ‖g t₀‖ = m) :
    m / 2 * min h (m / (4 * D)) ≤ ∫ t in (0 : ℝ)..h, ‖g t‖ := by
  have m0 : 0 ≤ m := hm ▸ norm_nonneg _
  set ρ := m / (4 * D) with hρ
  set ℓ := min h ρ with hℓ
  have ρ0 : 0 ≤ ρ := div_nonneg m0 (by positivity)
  have ℓ0 : 0 ≤ ℓ := le_min hh.le ρ0
  have ℓh : ℓ ≤ h := min_le_left _ _
  have ℓρ : ℓ ≤ ρ := min_le_right _ _
  have cont : ContinuousOn (fun t => ‖g t‖) (Icc 0 h) := by
    have : ContinuousOn g (Icc 0 h) :=
      (LipschitzOnWith.of_dist_le_mul (K := (2 * D).toNNReal) fun x hx y hy => by
        rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
        exact lip x hx y hy).continuousOn
    exact continuous_norm.comp_continuousOn this
  have int : IntervalIntegrable (fun t => ‖g t‖) volume 0 h :=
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
  have floor : ∀ t ∈ Icc α (α + ℓ), m / 2 ≤ ‖g t‖ := by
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
    linarith
  calc m / 2 * ℓ = ∫ _ in α..α + ℓ, m / 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
    _ ≤ ∫ t in α..α + ℓ, ‖g t‖ := by
        have sub : uIcc α (α + ℓ) ⊆ uIcc 0 h := by
          rw [uIcc_of_le (by linarith), uIcc_of_le hh.le]
          exact Icc_subset_Icc α0 αh
        exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (int.mono_set sub) floor
    _ ≤ ∫ t in (0 : ℝ)..h, ‖g t‖ :=
        intervalIntegral.integral_mono_interval α0 (by linarith) αh
          (.of_forall fun _ => norm_nonneg _) int

/-- With `q₁ = ∫₀ʰ ‖g‖`: `m ≤ max (2 q₁ / h) (√(8 D q₁))`. -/
theorem interpolation_l1_max {g : ℝ → E} {h D m t₀ : ℝ} (hh : 0 < h) (hD : 0 < D)
    (lip : ∀ x ∈ Icc 0 h, ∀ y ∈ Icc 0 h, ‖g x - g y‖ ≤ 2 * D * |x - y|)
    (ht₀ : t₀ ∈ Icc 0 h) (hm : ‖g t₀‖ = m) :
    m ≤ max (2 * (∫ t in (0 : ℝ)..h, ‖g t‖) / h)
      (Real.sqrt (8 * D * ∫ t in (0 : ℝ)..h, ‖g t‖)) := by
  have main := interpolation_l1 hh hD lip ht₀ hm
  set I := ∫ t in (0 : ℝ)..h, ‖g t‖
  have m0 : 0 ≤ m := hm ▸ norm_nonneg _
  rcases le_total h (m / (4 * D)) with c | c
  · rw [min_eq_left c] at main
    refine le_max_of_le_left ?_
    rw [le_div_iff₀ hh]
    linarith
  · rw [min_eq_right c] at main
    refine le_max_of_le_right (Real.le_sqrt_of_sq_le ?_)
    have e : m / 2 * (m / (4 * D)) = m ^ 2 / (8 * D) := by field_simp; ring
    rw [e, div_le_iff₀ (by positivity)] at main
    linarith

/-- `∫₀ʰ ‖g‖² ≤ m ∫₀ʰ ‖g‖` when `‖g‖ ≤ m` on `[0, h]` and `‖g‖` is integrable there. -/
theorem l2_sq_le_sup_mul_l1 {g : ℝ → E} {h m : ℝ} (hh : 0 ≤ h)
    (hsup : ∀ t ∈ Icc 0 h, ‖g t‖ ≤ m)
    (int : IntervalIntegrable (fun t => ‖g t‖) volume 0 h)
    (int2 : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume 0 h) :
    ∫ t in (0 : ℝ)..h, ‖g t‖ ^ 2 ≤ m * ∫ t in (0 : ℝ)..h, ‖g t‖ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hh int2 (int.const_mul m) fun t ht => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hsup t ht) (norm_nonneg _)

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability
