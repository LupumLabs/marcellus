import Navier.Semantics.VolterraPartition
import Navier.Semantics.VolterraLocalSolutions

/-! Retained bath memory, a singular physical kernel, and continuation beyond a one-window gain. -/

namespace Navier.Semantics.VolterraContinuationExamples

open Set MeasureTheory VolterraComparison VolterraDiffusion DissolutionKinetics
open CoupledAmount HybridModel FieldSampling CyclicTransport
open scoped NNReal

noncomputable section

private def law : Law := ⟨3, 1⟩
private def stocks : StockRange := ⟨⟨1 / 8, by norm_num⟩, 1, by norm_num⟩
private def window : ℝ≥0 := 1 / 8

private theorem stock_lip : (law.stockLip stocks : ℝ) = 4 := by
  have power : (1 / 8 : ℝ) ^ (-(2 / 3) : ℝ) = 4 := by
    rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  change (3 : ℝ) * 1 * (1 / 3) * (1 / 8) ^ (-(2 / 3) : ℝ) = 4
  rw [power]
  norm_num

private theorem sample_lip : (law.sampleLip stocks : ℝ) = 3 := by
  change (3 : ℝ) * 1 ^ (1 / 3 : ℝ) = 3
  norm_num

private theorem rate_cap : (law.rateCap stocks : ℝ) = 3 := by
  change (3 : ℝ) * 1 ^ (1 / 3 : ℝ) * 1 = 3
  norm_num

private def first : Problem window where
  law := law
  stocks := stocks
  initialStock := 1
  initial_upper := by norm_num [stocks]
  depletion := by rw [rate_cap]; norm_num [window, stocks]
  background := ⟨fun _ => 0, continuous_const⟩
  background_nonnegative _ _ := le_rfl
  kernel _ := 1
  kernel_integrable := continuous_const.intervalIntegrable _ _
  kernel_nonnegative _ _ := zero_le_one
  kernelMass := window
  kernel_mass := by simp
  gain := by rw [stock_lip, sample_lip]; norm_num [window]

private theorem emitted_cap : (∫ u in 0..(window : ℝ), first.solution.rate u) ≤ 3 / 8 := by
  have bound := intervalIntegral.integral_mono_on (μ := volume) window.coe_nonneg
    (first.solution_rate_continuous.intervalIntegrable 0 window)
    (continuous_const.intervalIntegrable 0 window) (fun u _ => (first.solution_rate_bound u).2)
  change (∫ u in 0..(window : ℝ), first.solution.rate u) ≤
    ∫ _ in 0..(window : ℝ), (law.rateCap stocks : ℝ) at bound
  simpa only [rate_cap, intervalIntegral.integral_const, sub_zero, smul_eq_mul, window,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, div_mul_eq_mul_div, one_mul] using bound

private def continuation : Continuation law stocks first.solution window where
  admitted := first.solution_admissible
  background_continuous := first.background.continuous
  background_nonnegative _ _ := le_rfl
  rate_continuous := first.solution_rate_continuous
  rate_bound := first.solution_rate_bound
  kernel_integrable := continuous_const.intervalIntegrable _ _
  kernel_nonnegative _ _ := zero_le_one
  depletion := by
    change (window : ℝ) * law.rateCap stocks < 1 - (∫ u in 0..(window : ℝ), first.solution.rate u) - 1 / 8
    rw [rate_cap]
    change (1 / 8 : ℝ) * 3 < 1 - (∫ u in 0..(window : ℝ), first.solution.rate u) - 1 / 8
    linarith [emitted_cap]
  kernelMass := window
  kernel_mass := by simp [first]
  gain := first.gain

private def bath : Model 1 Unit where
  transport := ⟨1, 1, 0⟩
  weight _ _ := 1
  weight_nonneg _ _ := zero_le_one
  weight_sum _ := by simp
  inverseVolume := ⟨1, by norm_num⟩
  saturation := 1
  conductance _ s := 3 * s ^ (1 / 3 : ℝ)

theorem one_window_gain_fails :
    ¬ ((law.stockLip stocks : ℝ) * (1 / 4) + law.sampleLip stocks * (1 / 4) < 1) := by
  rw [stock_lip, sample_lip]
  norm_num

theorem retained_bath_memory :
    continuation.background 0 = 1 - first.solution.stock window := by
  rw [continuation.background_zero]
  simp [History.sample, History.stock, first]

theorem restart_background_positive : 0 < continuation.background 0 := by
  rw [continuation.background_zero]
  change 0 < 0 + ∫ u in 0..(window : ℝ), 1 * first.solution.rate u
  simp only [zero_add, one_mul]
  apply intervalIntegral.integral_pos (by norm_num [window]) first.solution.rate_continuous
    (fun u _ => (first.solution_rate_bound u).1)
  refine ⟨0, ⟨le_rfl, window.coe_nonneg⟩, ?_⟩
  rw [first.solution_rate_zero]
  norm_num [first, Law.rate, law]

theorem restart_rate_positive : 0 < continuation.problem.solution.rate 0 := by
  rw [continuation.rate_join, first.solution_admissible.equation window ⟨window.coe_nonneg, le_rfl⟩]
  have positive := stocks.floor.property.trans_le (first.solution_admissible.stock window ⟨window.coe_nonneg, le_rfl⟩).1
  have gap : 0 < 1 - first.solution.sample window := by
    change 0 < 1 - (0 + ∫ u in 0..(window : ℝ), 1 * first.solution.rate u)
    simp only [zero_add, one_mul]
    linarith [emitted_cap]
  change 0 < 3 * first.solution.stock window ^ (1 / 3 : ℝ) * max (1 - first.solution.sample window) 0
  rw [max_eq_left gap.le]
  exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos positive _)) gap

theorem two_window_initial_rate : continuation.history.rate 0 = 3 := by
  change continuation.rate 0 = 3
  rw [continuation.rate_before window.coe_nonneg, first.solution_rate_zero]
  norm_num [first, Law.rate, law]

theorem two_window_ode {t : ℝ} (time : t ∈ Icc 0 (1 / 4 : ℝ)) :
    HasDerivWithinAt (state bath (fun _ => 0) 1 continuation.history.rate)
      (bath.rhs (state bath (fun _ => 0) 1 continuation.history.rate t)) (Icc 0 (1 / 4 : ℝ)) t := by
  have background t : first.solution.background t = bath.inverseVolume *
      sample (fun j => bath.weight j ()) (evolve bath.transport t (fun _ => 0)) := by
    simp [first, bath, evolve_constant, sample]
  have kernel : first.solution.kernel = bath.responseKernel () () := by
    funext t
    simp [first, Model.responseKernel, bath, evolve_constant, sample]
  have derivative := continuation.state_derivative bath (fun _ => 0) background kernel rfl
    (fun _ => rfl) (t := t) (by norm_num [window] at *; exact time)
  simpa only [window, first, Problem.solution_initialStock,
    show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using derivative

theorem two_window_preserves_prefix {t : ℝ} (time : t ∈ Icc 0 (window : ℝ)) :
    state bath (fun _ => 0) 1 continuation.history.rate t =
      state bath (fun _ => 0) 1 first.solution.rate t :=
  continuation.state_before bath (fun _ => 0) time

private theorem continued_stock_lower :
    1 / 4 ≤ continuation.history.stock ((window : ℝ) + window) := by
  have bound := intervalIntegral.integral_mono_on (μ := volume)
    (add_nonneg window.coe_nonneg window.coe_nonneg)
    (continuation.rate_continuous_full.intervalIntegrable 0 (window + window))
    (continuous_const.intervalIntegrable 0 (window + window))
    (fun u _ => (continuation.rate_range u).2)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, rate_cap] at bound
  change (1 / 4 : ℝ) ≤ 1 - (∫ u in 0..((window : ℝ) + window), continuation.rate u)
  norm_num [window] at bound ⊢
  linarith

private def repeatWindow (duration : ℝ≥0) (small : duration ≤ 1 / 64) :
    Continuation law stocks continuation.history duration where
  admitted := continuation.history_admissible
  background_continuous := first.background.continuous
  background_nonnegative _ _ := le_rfl
  rate_continuous := continuation.rate_continuous_full
  rate_bound := continuation.rate_range
  kernel_integrable := continuous_const.intervalIntegrable _ _
  kernel_nonnegative _ _ := zero_le_one
  depletion := by
    change (duration : ℝ) * law.rateCap stocks < continuation.history.stock ((window : ℝ) + window) - 1 / 8
    rw [rate_cap]
    have upper : (duration : ℝ) ≤ 1 / 64 := by exact_mod_cast small
    linarith [continued_stock_lower]
  kernelMass := duration
  kernel_mass := by simp [Continuation.history, first]
  gain := by
    rw [stock_lip, sample_lip]
    have upper : (duration : ℝ) ≤ 1 / 64 := by exact_mod_cast small
    linarith

theorem three_window_ode {t : ℝ} (time : t ∈ Icc 0 (17 / 64 : ℝ)) :
    HasDerivWithinAt (state bath (fun _ => 0) 1 (repeatWindow (1 / 64) le_rfl).history.rate)
      (bath.rhs (state bath (fun _ => 0) 1 (repeatWindow (1 / 64) le_rfl).history.rate t))
      (Icc 0 (17 / 64 : ℝ)) t := by
  have background t : continuation.history.background t = bath.inverseVolume *
      sample (fun j => bath.weight j ()) (evolve bath.transport t (fun _ => 0)) := by
    simp [Continuation.history, first, bath, evolve_constant, sample]
  have kernel : continuation.history.kernel = bath.responseKernel () () := by
    funext t
    simp [Continuation.history, first, Model.responseKernel, bath, evolve_constant, sample]
  have derivative := (repeatWindow (1 / 64) le_rfl).state_derivative bath (fun _ => 0) background kernel rfl
    (fun _ => rfl) (t := t) (by norm_num [window] at *; exact time)
  convert! derivative using 1
  norm_num [window]

theorem zero_extension_preserves {t : ℝ} (time : t ∈ Icc 0 (1 / 4 : ℝ)) :
    state bath (fun _ => 0) 1 (repeatWindow 0 (by norm_num)).history.rate t =
      state bath (fun _ => 0) 1 continuation.history.rate t := by
  apply (repeatWindow 0 (by norm_num)).state_before bath (fun _ => 0)
  norm_num [window] at *
  exact time

theorem three_window_initial_state :
    state bath (fun _ => 0) 1 (repeatWindow (1 / 64) le_rfl).history.rate 0 =
      Sum.elim (fun _ => 0) (fun _ => 1) := state_zero bath _ _ _

theorem zero_elapsed_memory (kernel rate : ℝ → ℝ) (t : ℝ) : memory kernel rate 0 t = 0 := by
  simp [memory]

theorem heat_memory_continuous (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ)
    (length : {L : ℝ // 0 < L}) (T S : ℝ≥0) :
    ContinuousOn (memory (continuumSelfKernel D v length) (fun _ => 1) T) (Icc 0 (S : ℝ)) :=
  memory_continuous T.coe_nonneg S.coe_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    (continuumSelfKernel_integrable D diffusion v length (add_nonneg T.coe_nonneg S.coe_nonneg))
    continuous_const (by intro u; norm_num)

private def historyChain : ContinuationChain law stocks first.solution
    [⟨window, continuation.kernelMass, continuation.gain⟩,
      ⟨1 / 64, (repeatWindow (1 / 64) le_rfl).kernelMass, (repeatWindow (1 / 64) le_rfl).gain⟩] :=
  .cons continuation le_rfl (.cons (repeatWindow (1 / 64) le_rfl) le_rfl (.nil _))

theorem three_window_preserves_second_prefix {t : ℝ} (time : t ∈ Icc 0 (1 / 4 : ℝ)) :
    state bath (fun _ => 0) 1 (repeatWindow (1 / 64) le_rfl).history.rate t =
      state bath (fun _ => 0) 1 continuation.history.rate t := by
  apply historyChain.state_take 1 bath (fun _ => 0)
  simpa only [Window.endTime, List.take_succ_cons, List.take_zero, window, NNReal.coe_add,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num] using time

end
end Navier.Semantics.VolterraContinuationExamples

/-- info: 'Navier.Semantics.VolterraContinuationExamples.one_window_gain_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraContinuationExamples.one_window_gain_fails

/-- info: 'Navier.Semantics.VolterraContinuationExamples.retained_bath_memory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraContinuationExamples.retained_bath_memory

/-- info: 'Navier.Semantics.VolterraContinuationExamples.restart_background_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraContinuationExamples.restart_background_positive

/-- info: 'Navier.Semantics.VolterraContinuationExamples.restart_rate_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraContinuationExamples.restart_rate_positive

/-- info: 'Navier.Semantics.VolterraContinuationExamples.two_window_initial_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraContinuationExamples.two_window_initial_rate

/-- info: 'Navier.Semantics.VolterraContinuationExamples.two_window_ode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraContinuationExamples.two_window_ode

/-- info: 'Navier.Semantics.VolterraContinuationExamples.two_window_preserves_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraContinuationExamples.two_window_preserves_prefix

/-- info: 'Navier.Semantics.VolterraContinuationExamples.three_window_ode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraContinuationExamples.three_window_ode

/-- info: 'Navier.Semantics.VolterraContinuationExamples.zero_extension_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraContinuationExamples.zero_extension_preserves

/-- info: 'Navier.Semantics.VolterraContinuationExamples.three_window_initial_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraContinuationExamples.three_window_initial_state

/-- info: 'Navier.Semantics.VolterraContinuationExamples.zero_elapsed_memory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraContinuationExamples.zero_elapsed_memory

/-- info: 'Navier.Semantics.VolterraContinuationExamples.heat_memory_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraContinuationExamples.heat_memory_continuous

/-- info: 'Navier.Semantics.VolterraContinuationExamples.three_window_preserves_second_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraContinuationExamples.three_window_preserves_second_prefix
