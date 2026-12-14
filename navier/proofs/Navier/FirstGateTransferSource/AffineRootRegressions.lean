import Navier.FirstGateTransferSource.AffineRoot
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exact-real controls for the bounded affine root search. -/

namespace Navier.FirstGateTransferSource.AffineRootRegressions

open Set

noncomputable section

private def midpoint (lo hi : ℝ) : ℝ := (lo + hi) / 2

private theorem midpoint_sound (trial : ℝ) : RootMidpointSound midpoint trial := by
  intro lo hi _ ordered _
  constructor <;> unfold midpoint <;> linarith only [ordered]

private theorem prefix_sound {error : ℝ → ℝ} {trial cap : ℝ} {oracle : RootErrorOracle}
    (trialNonneg : 0 ≤ trial) (trialLeCap : trial ≤ cap) (incoming : error 0 < 0)
    (continuous : Continuous error) (increasing : StrictMono error)
    (samples : oracle.Sound error trial) :
    (rootPrefix oracle midpoint 42 trial cap).Sound error cap :=
  rootPrefix_sound 42 trialNonneg trialLeCap incoming continuous.continuousOn
    (rootCrosses_of_strictMonoOn (increasing.strictMonoOn (Icc 0 cap))) samples (midpoint_sound trial)

private def tail (t : ℝ) : ℝ := affinePhiRemainder |affinePhiTerm t 32| t

/-- Exact-real evaluation of the source series, including its symmetric tail. -/
private def taylorOracle (shift speed : ℝ) : RootErrorOracle where
  lower t := shift + speed * t * (affinePhiSum t 32 - tail t)
  upper t := shift + speed * t * (affinePhiSum t 32 + tail t)

private theorem taylorOracle_sound (shift : ℝ) {speed : ℝ} (speedNonneg : 0 ≤ speed) :
    (taylorOracle shift speed).Sound (fun t => shift + speed * t * affinePhi t) 4 := by
  intro t ht
  obtain ⟨lower, upper⟩ := affinePhi_taylor_encloses (abs_of_nonneg ht.1).le ht.2
    (termMagnitude := |affinePhiTerm t 32|) (lower := affinePhiSum t 32) (upper := affinePhiSum t 32)
    le_rfl le_rfl le_rfl
  exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left lower (mul_nonneg speedNonneg ht.1)),
    add_le_add le_rfl (mul_le_mul_of_nonneg_left upper (mul_nonneg speedNonneg ht.1))⟩

private theorem tail_at_four : tail 4 ≤ 1 / 2 := by
  norm_num [tail, affinePhiRemainder, affinePhiTerm, Nat.factorial]

private def earlyFlow : AffineFlow := ⟨1, 1⟩

private def trialWithExactProduct (flow : AffineFlow) (cap : ℝ) : ℝ :=
  let magnitude := |flow.slope|
  affineRootTrial cap (some (magnitude * cap)) (4 / magnitude)

theorem unit_slope_trial_uses_full_cap_or_quotient :
    trialWithExactProduct earlyFlow (1 / 4) = 1 / 4 ∧
      affineRootTrial 10 none (4 / |earlyFlow.slope|) = 4 := by
  constructor
  · norm_num [trialWithExactProduct, affineRootTrial, earlyFlow, min_def]
  · rw [affineRootTrial, if_neg (by
      rintro ⟨_, unavailable, _⟩
      cases unavailable)]
    norm_num [earlyFlow, min_def]

private def earlyError : ℝ → ℝ := earlyFlow.error (1 / 4) (1 / 2) true

private def earlyOracle : RootErrorOracle := taylorOracle (-1 / 4) (5 / 4)

private theorem earlyError_exp (t : ℝ) : earlyError t = (5 / 4) * Real.exp t - 3 / 2 := by
  simp [earlyError, earlyFlow, AffineFlow.error, AffineFlow.directed, AffineFlow.evolve, AffineFlow.rate]
  ring

private theorem earlyError_increasing : StrictMono earlyError :=
  AffineFlow.strictMono_error_of_rate_pos (by norm_num [earlyFlow, AffineFlow.directed, AffineFlow.rate])

private theorem earlyOracle_sound : earlyOracle.Sound earlyError 4 := by
  have formula : earlyError = (fun t => (-1 / 4 : ℝ) + (5 / 4) * t * affinePhi t) := by
    funext t
    unfold earlyError AffineFlow.error
    rw [earlyFlow.evolve_eq_phi]
    norm_num [earlyFlow, AffineFlow.directed, AffineFlow.rate]
    ring
  rw [formula]
  exact taylorOracle_sound _ (by norm_num)

private theorem earlyTrial_positive : 0 ≤ earlyOracle.lower 4 := by
  have sum_lower : 1 ≤ affinePhiSum (4 : ℝ) 32 := by
    rw [affinePhiSum, ← affinePhiTerm_zero 4]
    exact Finset.single_le_sum (fun k _ => div_nonneg (pow_nonneg (by norm_num) _) (by positivity)) (by simp)
  change 0 ≤ (-1 / 4 : ℝ) + 5 / 4 * 4 * (affinePhiSum 4 32 - tail 4)
  linarith only [sum_lower, tail_at_four]

/-- Extending the clock cap preserves the 42-update Taylor search and its root enclosure. -/
theorem early_finish_uses_same_bisections_through_longer_cap :
    let shortTrial := trialWithExactProduct earlyFlow 4
    let longTrial := trialWithExactProduct earlyFlow 10
    let lower := rootBisect earlyOracle midpoint true 42 0 shortTrial
    let upper := rootBisect earlyOracle midpoint false 42 0 shortTrial
    shortTrial = 4 ∧ longTrial = 4 ∧
      rootPrefix earlyOracle midpoint 42 shortTrial 4 = .finite lower upper ∧
      rootPrefix earlyOracle midpoint 42 longTrial 10 = .finite lower upper ∧
      Real.log (6 / 5) ∈ Ioc lower upper := by
  have shortTrial : trialWithExactProduct earlyFlow 4 = 4 := by
    norm_num [trialWithExactProduct, affineRootTrial, earlyFlow, min_def]
  have longTrial : trialWithExactProduct earlyFlow 10 = 4 := by
    norm_num [trialWithExactProduct, affineRootTrial, earlyFlow, min_def]
  refine ⟨shortTrial, longTrial, ?_⟩
  rw [shortTrial, longTrial]
  have sampleAtTrial := earlyOracle_sound 4 ⟨by norm_num, le_rfl⟩
  have nonnegative : 0 ≤ earlyOracle.upper 4 := earlyTrial_positive.trans (sampleAtTrial.1.trans sampleAtTrial.2)
  have short := rootPrefix_finite (midpoint := midpoint) (rounds := 42) (cap := 4) nonnegative earlyTrial_positive
  have long := rootPrefix_finite (midpoint := midpoint) (rounds := 42) (cap := 10) nonnegative earlyTrial_positive
  have incoming : earlyError 0 < 0 := by norm_num [earlyError, AffineFlow.directed]
  have sound := prefix_sound (cap := 4) (by norm_num) le_rfl incoming
    (earlyFlow.continuous_error ..) earlyError_increasing earlyOracle_sound
  rw [short] at sound
  obtain ⟨_, _, _, root, inside, zero, _, _⟩ := sound
  have known : earlyError (Real.log (6 / 5)) = 0 := by
    rw [earlyError_exp, Real.exp_log (by norm_num)]
    norm_num
  exact ⟨short, long, (earlyError_increasing.injective (zero.trans known.symm)) ▸ inside⟩

private def lateFlow : AffineFlow := ⟨0, 1⟩

private def lateError : ℝ → ℝ := lateFlow.error (1 / 1024) 1 true

private def lateOracle : RootErrorOracle := taylorOracle (1 / 1024 - 1) (1 / 1024)

private theorem lateError_exp (t : ℝ) : lateError t = Real.exp t / 1024 - 1 := by
  simp [lateError, lateFlow, AffineFlow.error, AffineFlow.directed, AffineFlow.evolve, AffineFlow.rate]
  ring

private theorem lateError_increasing : StrictMono lateError :=
  AffineFlow.strictMono_error_of_rate_pos (by norm_num [lateFlow, AffineFlow.directed, AffineFlow.rate])

private theorem lateOracle_sound : lateOracle.Sound lateError 4 := by
  have formula : lateError = (fun t => (1 / 1024 - 1 : ℝ) + (1 / 1024) * t * affinePhi t) := by
    funext t
    unfold lateError AffineFlow.error
    rw [lateFlow.evolve_eq_phi]
    norm_num [lateFlow, AffineFlow.directed, AffineFlow.rate]
    ring
  rw [formula]
  exact taylorOracle_sound _ (by norm_num)

private theorem exp_four_lt : Real.exp 4 < 81 := by
  calc
    Real.exp 4 = (Real.exp 1) ^ 4 := by simpa using Real.exp_nat_mul 1 4
    _ < (3 : ℝ) ^ 4 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le (by decide)
    _ = 81 := by norm_num

private theorem exp_ten_gt : (1024 : ℝ) < Real.exp 10 := by
  calc
    (1024 : ℝ) = 2 ^ 10 := by norm_num
    _ < (Real.exp 1) ^ 10 := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide)
    _ = Real.exp 10 := by simpa using (Real.exp_nat_mul 1 10).symm

private theorem lateTrial_negative : lateOracle.upper 4 < 0 := by
  have lower := (lateOracle_sound 4 ⟨by norm_num, le_rfl⟩).1
  change (1 / 1024 - 1 : ℝ) + (1 / 1024) * 4 * (affinePhiSum 4 32 - tail 4) ≤ lateError 4 at lower
  change (1 / 1024 - 1 : ℝ) + (1 / 1024) * 4 * (affinePhiSum 4 32 + tail 4) < 0
  rw [lateError_exp] at lower
  linarith only [lower, exp_four_lt, tail_at_four]

/-- With the same flow and samples, completing the cap omits the guard and
truncating the trial retains the later contact as a conditional competitor. -/
theorem later_contact_is_omitted_at_short_cap_and_retained_at_long_cap :
    rootPrefix lateOracle midpoint 42 (trialWithExactProduct lateFlow 4) 4 = .omitted ∧
      (∀ t ∈ Icc 0 4, lateError t < 0) ∧
      rootPrefix lateOracle midpoint 42 (trialWithExactProduct lateFlow 10) 10 = .conditional 4 ∧
      Real.log 1024 ∈ Ioo 4 10 ∧ lateFlow.FirstContact (1 / 1024) 1 true (Real.log 1024) := by
  have shortTrial : trialWithExactProduct lateFlow 4 = 4 := by
    norm_num [trialWithExactProduct, affineRootTrial, lateFlow, min_def]
  have longTrial : trialWithExactProduct lateFlow 10 = 4 := by
    norm_num [trialWithExactProduct, affineRootTrial, lateFlow, min_def]
  rw [shortTrial, longTrial]
  have short := rootPrefix_full_negative (midpoint := midpoint) (rounds := 42) lateTrial_negative
  have long := rootPrefix_truncated_negative (midpoint := midpoint) (rounds := 42)
    (cap := 10) lateTrial_negative (by norm_num)
  have incoming : lateError 0 < 0 := by norm_num [lateError_exp]
  have short_sound := prefix_sound (cap := 4) (by norm_num) le_rfl incoming
    (lateFlow.continuous_error ..) lateError_increasing lateOracle_sound
  rw [short] at short_sound
  have long_sound := prefix_sound (cap := 10) (by norm_num) (by norm_num) incoming
    (lateFlow.continuous_error ..) lateError_increasing lateOracle_sound
  rw [long] at long_sound
  have root_zero : lateError (Real.log 1024) = 0 := by
    rw [lateError_exp, Real.exp_log (by norm_num)]
    norm_num
  have log_pos := Real.log_pos (by norm_num : (1 : ℝ) < 1024)
  have log_lt := (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 1024)).mpr exp_ten_gt
  have after_trial := long_sound.conditional_lower_lt ⟨log_pos.le, log_lt.le⟩ root_zero
  obtain ⟨root, _, contact⟩ := AffineFlow.firstContact_of_error_nonneg log_pos.le incoming root_zero.ge
  have same := lateError_increasing.injective (contact.at_target.trans root_zero.symm)
  exact ⟨short, short_sound, long, ⟨after_trial, log_lt⟩, same ▸ contact⟩

private def capError : ℝ → ℝ := earlyFlow.error (1 / 4) (earlyFlow.evolve (1 / 4) 1) true

private def capOracle : RootErrorOracle := ⟨capError, capError⟩

private def uncertainCapOracle : RootErrorOracle := ⟨fun t => capError t - 1 / 10, capError⟩

/-- An exact cap contact gets a finite bracket when the sample proves arrival.
A sample straddling zero at that same cap keeps its upper endpoint unproved. -/
theorem exact_cap_contact_and_indeterminate_sample :
    ∃ lower conditionalLower,
      rootPrefix capOracle midpoint 42 1 1 = .finite lower 1 ∧ lower < 1 ∧
      rootPrefix uncertainCapOracle midpoint 42 1 1 = .conditional conditionalLower ∧ conditionalLower < 1 := by
  have at_cap : capError 1 = 0 := by simp [capError, AffineFlow.error, AffineFlow.directed]
  have increasing : StrictMono capError := AffineFlow.strictMono_error_of_rate_pos
    (by norm_num [earlyFlow, AffineFlow.directed, AffineFlow.rate])
  have incoming : capError 0 < 0 := (increasing (show (0 : ℝ) < 1 by norm_num)).trans_le at_cap.le
  have continuous : Continuous capError := earlyFlow.continuous_error ..
  have exact_samples : capOracle.Sound capError 1 := fun _ _ => ⟨le_rfl, le_rfl⟩
  have finite := rootPrefix_finite (oracle := capOracle) (midpoint := midpoint) (rounds := 42)
    (cap := 1) (trial := 1) at_cap.ge at_cap.ge
  have finite_sound := prefix_sound (by norm_num) le_rfl incoming continuous increasing exact_samples
  rw [finite] at finite_sound
  obtain ⟨_, _, upper_le_cap, root, inside, at_root, _, _⟩ := finite_sound
  have cap_is_root := increasing.injective (at_root.trans at_cap.symm)
  rw [cap_is_root] at inside
  rw [le_antisymm upper_le_cap inside.2] at finite
  have uncertain_samples : uncertainCapOracle.Sound capError 1 := by
    intro t _
    exact ⟨sub_le_self _ (by norm_num), le_rfl⟩
  have lower_negative : uncertainCapOracle.lower 1 < 0 := by
    simp [uncertainCapOracle, at_cap]
  have conditional := rootPrefix_indeterminate (oracle := uncertainCapOracle) (midpoint := midpoint)
    (rounds := 42) (cap := 1) (trial := 1) at_cap.ge lower_negative
  have conditional_sound := prefix_sound (by norm_num) le_rfl incoming continuous increasing uncertain_samples
  rw [conditional] at conditional_sound
  exact ⟨_, _, finite, inside.1, conditional,
    conditional_sound.conditional_lower_lt ⟨by norm_num, le_rfl⟩ at_cap⟩

end

end Navier.FirstGateTransferSource.AffineRootRegressions
