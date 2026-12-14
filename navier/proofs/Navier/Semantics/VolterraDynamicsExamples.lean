import Navier.Semantics.VolterraInitialValue
import Mathlib.Tactic.FinCases

/-! Nonconstant field and dissolution trajectories at the ODE/history boundary. -/

namespace Navier.Semantics.VolterraDynamicsExamples

open Set CoupledAmount DissolutionKinetics VolterraDiffusion FieldSampling HybridModel
open scoped NNReal

noncomputable section

private def pair : Model 2 Unit where
  transport := ⟨1, 1, 0⟩
  weight j _ := if j = 0 then 1 else 0
  weight_nonneg j _ := by split_ifs <;> norm_num
  weight_sum _ := by norm_num [Fin.sum_univ_succ]
  inverseVolume := ⟨2, by norm_num⟩
  saturation := 1
  conductance _ _ := 1

private def diffusing (t : ℝ) : Field 2 :=
  ![t / 2 + (1 - Real.exp (-4 * t)) / 8, t / 2 - (1 - Real.exp (-4 * t)) / 8]

private theorem diffusing_derivative (t : ℝ) :
    HasDerivAt diffusing (generator 2 pair.transport (diffusing t) + (fun j => pair.weight j ())) t := by
  have f0 : finRotate 2 (0 : Fin 2) = 1 := by decide
  have f1 : finRotate 2 (1 : Fin 2) = 0 := by decide
  have b0 : (finRotate 2).symm (0 : Fin 2) = 1 := by decide
  have b1 : (finRotate 2).symm (1 : Fin 2) = 0 := by decide
  have exponent := (Real.hasDerivAt_exp (-4 * t)).comp t ((hasDerivAt_id t).const_mul (-4 : ℝ))
  have average := (hasDerivAt_id t).div_const 2
  have difference := (exponent.const_sub 1).div_const 8
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · convert! average.add difference using 1
    simp [diffusing, generator_apply, pair, f0, b0]
    ring
  · convert! average.sub difference using 1
    simp [diffusing, generator_apply, pair, f1, b1]
    ring

theorem diffusive_source_response {T t : ℝ} (time : t ∈ Icc 0 T) :
    pair.sourceField () (fun _ => 1) t = diffusing t := by
  have representation := pair.field_eq_response () (rate := fun _ => 1) continuousOn_const diffusing
    (fun u _ => by simpa using (diffusing_derivative u).hasDerivWithinAt) time
  have initial : diffusing 0 = fun _ => 0 := by ext j; fin_cases j <;> simp [diffusing]
  simpa only [initial, ← Pi.zero_def, evolve, map_zero, zero_add] using representation.symm

private def law : Law := ⟨3, 1⟩

private def stocks : StockRange := ⟨⟨1 / 8, by norm_num⟩, 1, by norm_num⟩

private def bath : Model 1 Unit where
  transport := ⟨1, 1, 0⟩
  weight _ _ := 1
  weight_nonneg _ _ := by norm_num
  weight_sum _ := by simp
  inverseVolume := ⟨1, by norm_num⟩
  saturation := 1
  conductance _ s := 3 * s ^ (1 / 3 : ℝ)

private def remaining (t : ℝ) : ℝ := ((1 + t)⁻¹) ^ 3

private def dissolving (t : ℝ) : State 1 Unit
  | .inl _ => 1 - remaining t
  | .inr _ => remaining t

private theorem remaining_root {t : ℝ} (time : 0 ≤ t) :
    remaining t ^ (1 / 3 : ℝ) = (1 + t)⁻¹ := by
  simpa [remaining, one_div] using Real.pow_rpow_inv_natCast (x := (1 + t)⁻¹) (n := 3)
    (by positivity) (by norm_num)

private theorem bath_rate {t : ℝ} (time : 0 ≤ t) :
    bath.rate (dissolving t) () = 3 * ((1 + t)⁻¹) ^ 4 := by
  have nonnegative : 0 ≤ remaining t := by unfold remaining; positivity
  simp only [Model.rate, Model.sample, bath, dissolving, Fin.sum_univ_one]
  norm_num only [one_mul, mul_one]
  rw [sub_sub_cancel, max_eq_left nonnegative, remaining_root time]
  unfold remaining
  ring

private theorem remaining_derivative {t : ℝ} (time : 0 ≤ t) :
    HasDerivAt remaining (-(3 * ((1 + t)⁻¹) ^ 4)) t := by
  have nonzero : 1 + t ≠ 0 := by positivity
  have derivative := (((hasDerivAt_id t).const_add 1).inv nonzero).pow 3
  convert! derivative using 1
  change -(3 * ((1 + t)⁻¹) ^ 4) = 3 * ((1 + t)⁻¹) ^ 2 * (-1 / (1 + t) ^ 2)
  field_simp [nonzero]

theorem nonlinear_bath_solution {T t : ℝ} (time : t ∈ Icc 0 T) :
    HasDerivWithinAt dissolving (bath.rhs (dissolving t)) (Icc 0 T) t := by
  apply hasDerivWithinAt_pi.mpr
  intro index
  cases index with
  | inl j =>
    have derivative := (remaining_derivative time.1).const_sub 1
    convert! derivative.hasDerivWithinAt using 1
    simp only [Model.rhs, Fintype.sum_unique]
    change generator 1 bath.transport (fun _ => 1 - remaining t) j +
      bath.weight j () * bath.rate (dissolving t) () = - -(3 * ((1 + t)⁻¹) ^ 4)
    rw [bath_rate time.1]
    simp only [generator_apply, bath]
    norm_num
    ring
  | inr i =>
    cases i
    simpa only [dissolving, Model.rhs, bath_rate time.1] using (remaining_derivative time.1).hasDerivWithinAt

private theorem rate_continuous (T : ℝ) :
    ContinuousOn (fun t => bath.rate (dissolving t) ()) (Icc 0 T) :=
  VolterraDiffusion.rate_continuous bath law rfl (by intro s; rfl)
    (HasDerivWithinAt.continuousOn (fun _ ht => nonlinear_bath_solution ht))

theorem nonlinear_bath_representation {T t : ℝ} (time : t ∈ Icc 0 T) :
    dissolving t = state bath (fun _ => 0) 1 (fun u => bath.rate (dissolving u) ()) t := by
  simpa [dissolving, remaining] using trajectory_eq_state bath dissolving (rate_continuous T)
    (fun _ ht => nonlinear_bath_solution ht) time

private theorem stock_range {t : ℝ} (time : t ∈ Icc 0 1) : stocks.Contains (remaining t) := by
  have positive : 0 < 1 + t := by linarith [time.1]
  have lower : (1 / 2 : ℝ) ≤ (1 + t)⁻¹ := by
    simpa [one_div] using one_div_le_one_div_of_le positive (by linarith [time.2] : 1 + t ≤ 2)
  have upper : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [time.1])
  change (1 / 8 : ℝ) ≤ ((1 + t)⁻¹) ^ 3 ∧ ((1 + t)⁻¹) ^ 3 ≤ 1
  constructor
  · have bound := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) lower 3
    norm_num at bound
    simpa only [inv_pow] using bound
  · simpa using pow_le_pow_left₀ (by positivity : 0 ≤ (1 + t)⁻¹) upper 3

theorem nonlinear_history_admitted :
    Admissible law stocks (bath.responseHistory () (fun _ => 0) 1 1
      (fun t => bath.rate (dissolving t) ()) (rate_continuous 1)) := by
  have admission := admissible_of_solution bath law stocks dissolving
    (fun _ ht => nonlinear_bath_solution ht)
    (by intro j; simp [dissolving, remaining]) rfl (by intro s; rfl)
    (fun _ ht => stock_range ht)
  simpa [dissolving, remaining] using admission


private theorem short_budget : (1 / 8 : ℝ) * law.rateCap stocks < 1 - stocks.floor := by
  change (1 / 8 : ℝ) * (3 * 1 ^ (1 / 3 : ℝ) * 1) < 1 - 1 / 8
  norm_num

/-- A nonzero dissolution trajectory satisfies the strict local gain on this window. -/
theorem nonlinear_bath_unique (y : ℝ → State 1 Unit)
    (equation : ∀ t ∈ Icc 0 (1 / 8 : ℝ), HasDerivWithinAt y (bath.rhs (y t)) (Icc 0 (1 / 8 : ℝ)) t)
    (initial : y 0 = dissolving 0) :
    ∀ t ∈ Icc 0 (1 / 8 : ℝ), y t = dissolving t := by
  have inverse_power : (1 / 8 : ℝ) ^ (-(2 / 3) : ℝ) = 4 := by
    rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have stock_lip : law.stockLip stocks = 4 := by
    apply NNReal.coe_injective
    change (3 : ℝ) * 1 * (1 / 3) * (1 / 8) ^ (-(2 / 3) : ℝ) = 4
    rw [inverse_power]
    norm_num
  have sample_lip : law.sampleLip stocks = 3 := by
    apply NNReal.coe_injective
    change (3 : ℝ) * 1 ^ (1 / 3 : ℝ) = 3
    norm_num
  have unique := solutions_equal_on_short_window bath law stocks (1 / 8) (1 / 8) dissolving y
    (fun _ ht => nonlinear_bath_solution ht) equation initial.symm
    (by intro j; simp [dissolving, remaining]) rfl (by intro s; rfl)
    (by norm_num [dissolving, remaining, stocks])
    (by simpa [dissolving, remaining] using short_budget)
    (fun t ht => (bath.responseKernel_integral_bound () () ht.1).trans (by simpa [bath] using ht.2))
    (by rw [stock_lip, sample_lip]; norm_num)
  exact fun t ht => (unique t ht).symm

/-- Admission uses the initial margin, without the explicit solution's stock-range calculation. -/
theorem nonlinear_short_history_admitted :
    Admissible law stocks (bath.responseHistory () (fun _ => 0) 1 (1 / 8)
      (fun t => bath.rate (dissolving t) ()) (rate_continuous (1 / 8))) := by
  have admitted := admissible_of_solution_on_short_window bath law stocks (1 / 8) dissolving
    (fun _ ht => nonlinear_bath_solution ht)
    (by intro j; simp [dissolving, remaining]) rfl (by intro s; rfl)
    (by norm_num [dissolving, remaining, stocks])
    (by simpa [dissolving, remaining] using short_budget)
  simpa [dissolving, remaining] using admitted

theorem nonlinear_initial_rate : bath.rate (dissolving 0) () = 3 := by
  rw [bath_rate le_rfl]
  norm_num

theorem zero_window_admitted :
    Admissible law stocks (bath.responseHistory () (fun _ => 0) 1 0
      (fun t => bath.rate (dissolving t) ()) (rate_continuous 0)) := by
  have admitted := admissible_of_solution_on_short_window bath law stocks 0 dissolving
    (fun _ ht => nonlinear_bath_solution ht)
    (by intro j; simp [dissolving, remaining]) rfl (by intro s; rfl)
    (by norm_num [dissolving, remaining, stocks])
    (by norm_num [dissolving, remaining, stocks])
  simpa [dissolving, remaining] using admitted

theorem zero_window_retains_initial (m : Model 2 Unit) (rate : ℝ → ℝ) :
    state m ![-1, 3] 2 rate 0 = Sum.elim ![-1, 3] (fun _ => 2) :=
  state_zero m _ _ _

end
end Navier.Semantics.VolterraDynamicsExamples

/-- info: 'Navier.Semantics.VolterraDynamicsExamples.diffusive_source_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDynamicsExamples.diffusive_source_response

/-- info: 'Navier.Semantics.VolterraDynamicsExamples.nonlinear_bath_solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDynamicsExamples.nonlinear_bath_solution

/-- info: 'Navier.Semantics.VolterraDynamicsExamples.nonlinear_bath_representation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDynamicsExamples.nonlinear_bath_representation

/-- info: 'Navier.Semantics.VolterraDynamicsExamples.nonlinear_history_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDynamicsExamples.nonlinear_history_admitted

/-- info: 'Navier.Semantics.VolterraDynamicsExamples.nonlinear_bath_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDynamicsExamples.nonlinear_bath_unique

/-- info: 'Navier.Semantics.VolterraDynamicsExamples.zero_window_retains_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDynamicsExamples.zero_window_retains_initial


/-- info: 'Navier.Semantics.VolterraDynamicsExamples.nonlinear_short_history_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDynamicsExamples.nonlinear_short_history_admitted

/-- info: 'Navier.Semantics.VolterraDynamicsExamples.nonlinear_initial_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDynamicsExamples.nonlinear_initial_rate

/-- info: 'Navier.Semantics.VolterraDynamicsExamples.zero_window_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDynamicsExamples.zero_window_admitted
