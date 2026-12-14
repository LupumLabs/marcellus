import Navier.Semantics.DriftNearUniformSurvival
import Navier.Semantics.DriftShearBound

/-! The depth moment of a nonnegative antitone velocity is controlled by the
survival of that same profile. The normalized ramp comparison gives a moment
bound throughout the original closed time window. -/

namespace Navier.Semantics.DriftNearUniformMoment

open Set MeasureTheory
open DriftShearBound (profileMoment)
open DriftNearUniformSurvival (SmoothCumulativeSubsolution rising_ramp_survival_le)

set_option autoImplicit false

noncomputable section

/-- Half the squared cumulative mass bounds the moment of a nonnegative
antitone profile on the same depth interval. -/
theorem profileMoment_le_half_survival_sq {h : ℝ} {U : ℝ → ℝ}
    (depth : 0 ≤ h) (continuous : ContinuousOn U (Icc 0 h))
    (nonnegative : ∀ y ∈ Icc 0 h, 0 ≤ U y) (antitone : AntitoneOn U (Icc 0 h)) :
    profileMoment h U ≤ (∫ y in (0 : ℝ)..h, U y) ^ 2 / 2 := by
  let W (y : ℝ) := ∫ z in (0 : ℝ)..y, U z
  have integrable {y : ℝ} (hy : y ∈ Icc 0 h) : IntervalIntegrable U volume 0 y :=
    (continuous.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1
  have cW : ContinuousOn W (Icc 0 h) := by
    rw [← uIcc_of_le depth]
    exact intervalIntegral.continuousOn_primitive_interval'
      (integrable ⟨depth, le_rfl⟩) (left_mem_uIcc (b := h))
  have source (y : ℝ) (hy : y ∈ Icc 0 h) : y * U y ≤ W y := by
    calc
      y * U y = ∫ _ in (0 : ℝ)..y, U y := by simp [intervalIntegral.integral_const]
      _ ≤ W y := intervalIntegral.integral_mono_on hy.1 intervalIntegrable_const
        (integrable hy) (fun z hz => antitone (Icc_subset_Icc_right hy.2 hz) hy hz.2)
  have product : ContinuousOn (fun y => W y * U y) (Icc 0 h) := cW.mul continuous
  have integrableProduct : IntervalIntegrable (fun y => W y * U y) volume 0 h :=
    product.intervalIntegrable_of_Icc depth
  have derivative (y : ℝ) (hy : y ∈ Ioo 0 h) :
      HasDerivAt (fun z => W z ^ 2 / 2) (W y * U y) y := by
    have dW : HasDerivAt W (U y) y := intervalIntegral.integral_hasDerivAt_right
      (integrable (Ioo_subset_Icc_self hy))
      ((continuous.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy)
      (continuous.continuousAt (Icc_mem_nhds hy.1 hy.2))
    exact ((dW.pow 2).div_const 2).congr_deriv (by ring)
  calc
    profileMoment h U ≤ ∫ y in (0 : ℝ)..h, W y * U y := by
      unfold profileMoment
      apply intervalIntegral.integral_mono_on depth
        ((continuous_id.continuousOn.mul (continuous.pow 2)).intervalIntegrable_of_Icc depth)
        integrableProduct
      intro y hy
      change y * U y ^ 2 ≤ W y * U y
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (source y hy) (nonnegative y hy)
    _ = (∫ y in (0 : ℝ)..h, U y) ^ 2 / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le depth
        ((cW.pow 2).div_const 2) derivative integrableProduct]
      simp [W]

/-- The original ramp flux bounds the bed mass and moment of the exact same
profile at each time. The cumulative equation uses only a lower diffusivity
bound, and the moment uses velocity antitonicity in inward depth. -/
theorem rising_ramp_moment_le {T κ last : ℝ} {W Wt Wx Wxx U a : ℝ → ℝ → ℝ}
    (profile : SmoothCumulativeSubsolution T W Wt Wx Wxx (fun t => last * t / T) a)
    (horizon : 0 < T) (terminalFlux : 0 ≤ last) (positive : 0 < κ)
    (elliptic : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 1, κ ≤ a t x)
    (cumulative : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 1, W t x = ∫ y in (0 : ℝ)..x, U t y)
    (continuous : ∀ t ∈ Icc 0 T, ContinuousOn (U t) (Icc 0 1))
    (nonnegative : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 1, 0 ≤ U t y)
    (antitone : ∀ t ∈ Icc 0 T, AntitoneOn (U t) (Icc 0 1)) :
    ∀ t ∈ Icc 0 T, W t 1 ≤ last * t / (2 * κ * T) ∧
      profileMoment 1 (U t) ≤ (last * t / (2 * κ * T)) ^ 2 / 2 := by
  intro t ht
  have bed := cumulative t ht 1 ⟨zero_le_one, le_rfl⟩
  have survival := rising_ramp_survival_le profile horizon terminalFlux positive elliptic t ht
  have massNonnegative : 0 ≤ W t 1 := by
    rw [bed]
    exact intervalIntegral.integral_nonneg zero_le_one (nonnegative t ht)
  have moment := profileMoment_le_half_survival_sq zero_le_one
    (continuous t ht) (nonnegative t ht) (antitone t ht)
  rw [← bed] at moment
  exact ⟨survival, moment.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ massNonnegative survival 2) (by norm_num))⟩

/-- The report's unit-depth unit-flux ramp at one percent ellipticity loss
satisfies the strict proposal throughout the closed original window. -/
theorem one_percent_ramp_whole_window {W Wt Wx Wxx U a : ℝ → ℝ → ℝ}
    (profile : SmoothCumulativeSubsolution (71 / 32) W Wt Wx Wxx
      (fun t => t / (71 / 32)) a)
    (elliptic : ∀ t ∈ Ioc 0 (71 / 32), ∀ x ∈ Ioo 0 1, 99 / 100 ≤ a t x)
    (cumulative : ∀ t ∈ Icc 0 (71 / 32), ∀ x ∈ Icc 0 1, W t x = ∫ y in (0 : ℝ)..x, U t y)
    (continuous : ∀ t ∈ Icc 0 (71 / 32), ContinuousOn (U t) (Icc 0 1))
    (nonnegative : ∀ t ∈ Icc 0 (71 / 32), ∀ y ∈ Icc 0 1, 0 ≤ U t y)
    (antitone : ∀ t ∈ Icc 0 (71 / 32), AntitoneOn (U t) (Icc 0 1)) :
    ∀ t ∈ Icc 0 (71 / 32), W t 1 ≤ 50 / 99 ∧
      profileMoment 1 (U t) ≤ 1250 / 9801 ∧
      profileMoment 1 (U t) < 23 / 64 := by
  intro t ht
  have ramp : SmoothCumulativeSubsolution (71 / 32) W Wt Wx Wxx
      (fun t => 1 * t / (71 / 32)) a := by simpa only [one_mul] using profile
  obtain ⟨survival, moment⟩ := rising_ramp_moment_le ramp (by norm_num) zero_le_one
    (by norm_num) elliptic cumulative continuous nonnegative antitone t ht
  simp only [one_mul] at survival moment
  have timeBound : t / (2 * (99 / 100 : ℝ) * (71 / 32)) ≤ 50 / 99 := by
    apply (div_le_iff₀ (by norm_num)).2
    norm_num
    exact ht.2
  have squared : (t / (2 * (99 / 100 : ℝ) * (71 / 32))) ^ 2 / 2 ≤ 1250 / 9801 := by
    have nonneg : 0 ≤ t / (2 * (99 / 100 : ℝ) * (71 / 32)) := div_nonneg ht.1 (by norm_num)
    calc
      _ ≤ (50 / 99 : ℝ) ^ 2 / 2 := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ nonneg timeBound 2) (by norm_num)
      _ = _ := by norm_num
  have bound := moment.trans squared
  exact ⟨survival.trans timeBound, bound, bound.trans_lt (by norm_num)⟩

end
end Navier.Semantics.DriftNearUniformMoment

/-- info: 'Navier.Semantics.DriftNearUniformMoment.profileMoment_le_half_survival_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformMoment.profileMoment_le_half_survival_sq

/-- info: 'Navier.Semantics.DriftNearUniformMoment.rising_ramp_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformMoment.rising_ramp_moment_le

/-- info: 'Navier.Semantics.DriftNearUniformMoment.one_percent_ramp_whole_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformMoment.one_percent_ramp_whole_window
