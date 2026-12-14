import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Family
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Lower

/-! # Truncation of an absolutely continuous function

If `Z` is absolutely continuous on `[a, b]`, bounded by `c` in absolute value on a nonempty
relatively open part `U ∩ [a, b]` (`U` open), and has derivative zero almost everywhere on
`[a, b] \ U`, then `|Z| ≤ c` on all of `[a, b]`. The positive part `(Z - c)⁺` is absolutely
continuous, locally zero on `U ∩ (a, b)`, and has derivative zero wherever `Z' = 0`; so it is
constant, and it vanishes somewhere. The same holds for `(-Z - c)⁺`. No finiteness of the
components of `U` is assumed.
-/

open MeasureTheory Set Filter Topology Asymptotics

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability

noncomputable section

/-- A function that moves no more than one with derivative zero has derivative zero. -/
theorem hasDerivAt_zero_of_le {Z G : ℝ → ℝ} {t : ℝ} (hZ : HasDerivAt Z 0 t)
    (le : ∀ y, |G y - G t| ≤ |Z y - Z t|) : HasDerivAt G 0 t := by
  rw [hasDerivAt_iff_isLittleO] at hZ ⊢
  simp only [smul_zero, sub_zero] at hZ ⊢
  refine (IsBigO.of_bound 1 (.of_forall fun y => ?_)).trans_isLittleO hZ
  simpa only [Real.norm_eq_abs, one_mul] using le y

private theorem upper {Z : ℝ → ℝ} {a b c : ℝ} {U : Set ℝ}
    (hZ : AbsolutelyContinuousOnInterval Z a b)
    (hU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀ ∈ U ∩ Icc a b) (bound : ∀ t ∈ U ∩ Icc a b, Z t ≤ c)
    (flat : ∀ᵐ t, t ∈ Icc a b → t ∉ U → HasDerivAt Z 0 t) : ∀ t ∈ Icc a b, Z t ≤ c := by
  have hab : a ≤ b := ht₀.2.1.trans ht₀.2.2
  set G : ℝ → ℝ := fun t => max 0 (Z t - c)
  have lipφ : LipschitzWith 1 fun z : ℝ => max 0 (z - c) := LipschitzWith.of_dist_le_mul
    fun x y => by
      simp only [Real.dist_eq, NNReal.coe_one, one_mul, max_comm (0 : ℝ)]
      calc |max (x - c) 0 - max (y - c) 0| ≤ |(x - c) - (y - c)| := abs_max_sub_max_le_abs _ _ _
        _ = |x - y| := by ring_nf
  have hG : AbsolutelyContinuousOnInterval G a b := StopCalibration.ac_comp_lipschitz lipφ hZ
  have deriv0 : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt G 0 t := by
    filter_upwards [flat, (volume : Measure ℝ).ae_ne a, (volume : Measure ℝ).ae_ne b]
      with t hf hta htb ht
    rw [uIcc_of_le hab] at ht
    by_cases hu : t ∈ U
    · have open_ : IsOpen (U ∩ Ioo a b) := hU.inter isOpen_Ioo
      have mem : t ∈ U ∩ Ioo a b := ⟨hu, lt_of_le_of_ne ht.1 (Ne.symm hta),
        lt_of_le_of_ne ht.2 htb⟩
      have zero : G =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [open_.mem_nhds mem] with y hy
        exact max_eq_left (by linarith [bound y ⟨hy.1, Ioo_subset_Icc_self hy.2⟩])
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq zero
    · refine hasDerivAt_zero_of_le (hf ht hu) fun y => ?_
      have := lipφ.dist_le_mul (Z y) (Z t)
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using this
  obtain ⟨C, hC⟩ := hG.const_of_ae_hasDerivAt_zero deriv0
  have C0 : C = 0 := by
    rw [← hC t₀ (by rw [uIcc_of_le hab]; exact ht₀.2)]
    exact max_eq_left (by linarith [bound t₀ ht₀])
  intro t ht
  have := hC t (by rw [uIcc_of_le hab]; exact ht)
  rw [C0] at this
  have := le_max_right 0 (Z t - c)
  linarith

/-- S3 (L24). An absolutely continuous `Z` bounded by `c` on a nonempty relatively open part of
`[a, b]`, with derivative zero almost everywhere off it, is bounded by `c` on `[a, b]`. -/
theorem truncation {Z : ℝ → ℝ} {a b c : ℝ} {U : Set ℝ}
    (hZ : AbsolutelyContinuousOnInterval Z a b) (hU : IsOpen U) (hne : (U ∩ Icc a b).Nonempty)
    (bound : ∀ t ∈ U ∩ Icc a b, |Z t| ≤ c)
    (flat : ∀ᵐ t, t ∈ Icc a b → t ∉ U → deriv Z t = 0) : ∀ t ∈ Icc a b, |Z t| ≤ c := by
  obtain ⟨t₀, ht₀⟩ := hne
  have hab : a ≤ b := ht₀.2.1.trans ht₀.2.2
  have has : ∀ᵐ t, t ∈ Icc a b → t ∉ U → HasDerivAt Z 0 t := by
    filter_upwards [flat, hZ.ae_differentiableAt] with t hf hd ht hu
    have d := (hd (by rw [uIcc_of_le hab]; exact ht)).hasDerivAt
    rwa [hf ht hu] at d
  have up := upper hZ hU ht₀ (fun t ht => (abs_le.1 (bound t ht)).2) has
  have down := upper (Z := fun t => -Z t) (c := c) hZ.neg hU ht₀
    (fun t ht => by linarith [(abs_le.1 (bound t ht)).1])
    (has.mono fun t h ht hu => (h ht hu).neg.congr_deriv neg_zero)
  intro t ht
  exact abs_le.2 ⟨by linarith [down t ht], up t ht⟩

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability
