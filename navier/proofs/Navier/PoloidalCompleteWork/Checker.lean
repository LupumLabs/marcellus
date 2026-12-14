import Navier.PoloidalCompleteWork.CellAssembly

/-! Soundness of an actual accepting captured checker call. No execution,
capacity, tensor correctness or majorant premise is supplied by the caller. -/
namespace Navier.PoloidalCompleteWork.Checker
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning TensorScalars
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

private theorem accepted {α : Type} {call : Result (core.result.Result α Refusal)}
    {out : α} {P : α → Prop} (meaning : call ⦃ reply => ReplyMeaning P reply ⦄)
    (actual : call=ok (.Ok out)) : P out := by
  rw [actual,spec_ok] at meaning
  exact meaning

theorem check_poloidal_cell_denotation (input : Meaning.Input) (out : Output)
    (actual : free_surface.complete_work.poloidal.check_poloidal_cell input=ok (.Ok out)) :
    Denotation input out := by
  unfold free_surface.complete_work.poloidal.check_poloidal_cell at actual
  obtain ⟨start,start_call,next⟩ := Control.try_success _ _ out actual (by intro error; rfl)
  have start_meaning := accepted (CheckerModel.validate_spec input.start_time .StartTime) start_call
  dsimp only at next
  obtain ⟨duration,duration_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have duration_meaning := accepted (CheckerModel.validate_spec input.duration .Duration) duration_call
  dsimp only at next
  by_cases zero_duration : duration.numerator=0#u64
  · rw [if_pos zero_duration] at next
    cases next
  rw [if_neg zero_duration] at next
  obtain ⟨duration_same,duration_positive⟩ := CheckerModel.duration_same _ _ duration_meaning zero_duration
  subst duration
  obtain ⟨tolerance,tolerance_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have tolerance_meaning := accepted (CheckerModel.validate_spec input.work_tolerance .WorkTolerance) tolerance_call
  dsimp only at next
  obtain ⟨endTime,end_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have end_calculation := Clock.absolute_end_spec start input.duration
  rw [end_call,spec_ok] at end_calculation
  have end_meaning := CheckerModel.end_meaning start input.duration endTime start_meaning.out_positive
    duration_meaning.out_positive ⟨end_calculation.1,end_calculation.2.1⟩
  rw [start_meaning.value] at end_meaning
  dsimp only at next
  obtain ⟨initial_validation,initial_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have initial_positive := accepted (Input.validate_initial_spec input) initial_call
  have valid : ValidInput input := ⟨start_meaning.raw_positive,duration_meaning.raw_positive,
    duration_positive,tolerance_meaning.raw_positive,initial_positive⟩
  dsimp only at next
  obtain ⟨common,common_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have common_meaning := accepted (Initial.common_spec input) common_call
  dsimp only at next
  obtain ⟨initial,initial_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have initial_meaning := accepted (Initial.scaled_spec input) initial_call
  dsimp only at next
  obtain ⟨commonSquared,square_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have square_meaning := accepted (Kernel.product_spec common common .EulerRate) square_call
  dsimp only at next
  obtain ⟨R,R_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have R_calculation := accepted (Kernel.times_spec commonSquared 600#u64 .EulerRate) R_call
  have R_meaning : natValue R=rateDenominator input := by
    rw [R_calculation,square_meaning,common_meaning]
    simp only [rateDenominator]
    norm_num
    ring
  dsimp only at next
  obtain ⟨Q,Q_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have Q_calculation := accepted (Kernel.times_spec R input.duration.denominator .Endpoint) Q_call
  have Q_meaning : natValue Q=affineDenominator input := by rw [Q_calculation,R_meaning]; rfl
  dsimp only at next
  obtain ⟨rates,rates_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have rates_calculation := accepted (Rates.euler_spec initial common) rates_call
  have rates_meaning := CheckerModel.rates_meaning input initial rates common common_meaning initial_meaning rates_calculation
  have rate_value : rateValue rates=fun i => (rateNumerator input i:ℝ) := by
    funext i
    exact congrArg (fun value : ℤ => (value:ℝ)) (rates_meaning i).2
  dsimp only at next
  obtain ⟨history,history_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have history_calculation := accepted (History.endpoints_spec initial rates common input.duration) history_call
  rcases history with ⟨affine,endpoints⟩
  have history_meaning := CheckerModel.history_meaning input initial rates common affine endpoints common_meaning
    (fun i => (initial_meaning i).2) (fun i => (rates_meaning i).2) history_calculation
  dsimp only at next
  obtain ⟨scales,scales_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have scales_meaning := accepted (scales_spec R Q) scales_call
  have scales_exact : ScalesMeaning (rateDenominator input) (affineDenominator input) scales := by
    simpa only [R_meaning,Q_meaning] using scales_meaning
  dsimp only at next
  obtain ⟨moment,moment_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have moment_calculation := accepted
    (CompleteMoment.complete_moment_spec affine rates scales (rateDenominator input) (affineDenominator input) scales_exact)
    moment_call
  have moment_meaning : (signedValue moment:ℝ)=completeMoment input := by
    rw [history_meaning.1,rate_value] at moment_calculation
    exact moment_calculation
  dsimp only at next
  rw [Kernel.signed_is_negative,bind_tc_ok] at next
  by_cases negative : moment.negative=true
  · simp only [negative,↓reduceIte] at next
    cases next
  have not_negative : moment.negative=false := by cases h : moment.negative <;> simp_all
  simp only [not_negative,Bool.false_eq_true,if_false,Kernel.signed_magnitude,bind_tc_ok] at next
  obtain ⟨numerator,numerator_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have numerator_calculation := accepted (Kernel.times_spec moment.magnitude input.duration.numerator .Budget) numerator_call
  have numerator_meaning : (natValue numerator:ℝ)=(input.duration.numerator.val:ℝ)*completeMoment input := by
    rw [numerator_calculation]
    push_cast
    rw [←moment_meaning,←BudgetLeaves.nonnegative_magnitude moment not_negative]
    push_cast
    ring
  dsimp only at next
  obtain ⟨tensorSquared,tensor_square_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have tensor_square_meaning := accepted (Kernel.product_spec scales.denominator scales.denominator .Budget) tensor_square_call
  dsimp only at next
  obtain ⟨timedDenominator,timed_denominator_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have timed_denominator_meaning := accepted (Kernel.times_spec tensorSquared input.duration.denominator .Budget) timed_denominator_call
  dsimp only at next
  have factor_call : 4#u64*free_surface.complete_work.poloidal.MOMENT_LCM=ok 86486400#u64 := by
    unfold free_surface.complete_work.poloidal.MOMENT_LCM
    rfl
  rw [factor_call,bind_tc_ok] at next
  obtain ⟨rawDenominator,raw_denominator_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have raw_denominator_calculation := accepted (Kernel.times_spec timedDenominator 86486400#u64 .Budget) raw_denominator_call
  have raw_denominator_meaning : natValue rawDenominator=4*21621600*(tensorDenominator input)^2*input.duration.denominator.val := by
    rw [raw_denominator_calculation,timed_denominator_meaning,tensor_square_meaning,scales_exact.denominator]
    simp only [tensorDenominator]
    norm_num
    ring
  dsimp only at next
  obtain ⟨left,left_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have left_meaning := accepted (Kernel.times_spec numerator tolerance.denominator .Tolerance) left_call
  dsimp only at next
  obtain ⟨right,right_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have right_meaning := accepted (Kernel.times_spec rawDenominator tolerance.numerator .Tolerance) right_call
  dsimp only at next
  rw [←bind_assoc_eq,←bind_assoc_eq] at next
  obtain ⟨accuracy,accuracy_call,next⟩ := Control.bind_success _ _ _ next
  obtain ⟨computedAccuracy,computed_accuracy_call,accuracy_meaning⟩ :=
    spec_imp_exists (BudgetLeaves.compare_accuracy_spec left right)
  rw [←bind_assoc_eq] at computed_accuracy_call
  have same_accuracy : computedAccuracy=accuracy := by
    have equal := computed_accuracy_call.symm.trans accuracy_call
    cases equal
    rfl
  have returned_accuracy_meaning := same_accuracy.symm.trans accuracy_meaning
  rw [left_meaning,right_meaning] at returned_accuracy_meaning
  rw [←bind_assoc_eq] at next
  obtain ⟨selectedDenominator,selected_call,next⟩ := Control.bind_success _ _ _ next
  obtain ⟨computedDenominator,computed_denominator_call,computed_denominator_meaning⟩ :=
    spec_imp_exists (BudgetLeaves.denominator_spec numerator rawDenominator)
  have same_denominator : computedDenominator=selectedDenominator := by
    have equal := computed_denominator_call.symm.trans selected_call
    cases equal
    rfl
  have selected_meaning : natValue selectedDenominator=BudgetLeaves.denominatorValue numerator rawDenominator := by
    rw [←same_denominator]
    exact computed_denominator_meaning
  simp only [Input.array_index rates 0#usize (by decide),Input.array_index rates 1#usize (by decide),
    Input.array_index rates 2#usize (by decide),Input.array_index rates 3#usize (by decide),
    Input.array_index endpoints 0#usize (by decide),Input.array_index endpoints 1#usize (by decide),
    Input.array_index endpoints 2#usize (by decide),Input.array_index endpoints 3#usize (by decide),
    Kernel.signed_clone,bind_tc_ok] at next
  obtain ⟨rate0,rate0_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have rate0_meaning := accepted (SignedRatios.signed_ratio_spec _ R .EulerRate (rates_meaning ⟨(0#usize).val,by decide⟩).1) rate0_call
  dsimp only at next
  obtain ⟨rate1,rate1_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have rate1_meaning := accepted (SignedRatios.signed_ratio_spec _ R .EulerRate (rates_meaning ⟨(1#usize).val,by decide⟩).1) rate1_call
  dsimp only at next
  obtain ⟨rate2,rate2_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have rate2_meaning := accepted (SignedRatios.signed_ratio_spec _ R .EulerRate (rates_meaning ⟨(2#usize).val,by decide⟩).1) rate2_call
  dsimp only at next
  obtain ⟨rate3,rate3_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have rate3_meaning := accepted (SignedRatios.signed_ratio_spec _ R .EulerRate (rates_meaning ⟨(3#usize).val,by decide⟩).1) rate3_call
  dsimp only at next
  obtain ⟨endpoint0,endpoint0_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have endpoint0_meaning := accepted (SignedRatios.signed_ratio_spec _ Q .Endpoint (history_meaning.2 ⟨(0#usize).val,by decide⟩).1) endpoint0_call
  dsimp only at next
  obtain ⟨endpoint1,endpoint1_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have endpoint1_meaning := accepted (SignedRatios.signed_ratio_spec _ Q .Endpoint (history_meaning.2 ⟨(1#usize).val,by decide⟩).1) endpoint1_call
  dsimp only at next
  obtain ⟨endpoint2,endpoint2_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have endpoint2_meaning := accepted (SignedRatios.signed_ratio_spec _ Q .Endpoint (history_meaning.2 ⟨(2#usize).val,by decide⟩).1) endpoint2_call
  dsimp only at next
  obtain ⟨endpoint3,endpoint3_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have endpoint3_meaning := accepted (SignedRatios.signed_ratio_spec _ Q .Endpoint (history_meaning.2 ⟨(3#usize).val,by decide⟩).1) endpoint3_call
  dsimp only at next
  obtain ⟨denominator,denominator_call,next⟩ := Control.try_success _ _ out next (by intro error; rfl)
  have denominator_meaning := accepted (Kernel.positive_spec selectedDenominator .Budget) denominator_call
  dsimp only at next
  cases next
  apply CellAssembly.denotation input valid endTime end_meaning.1 end_meaning.2 rates endpoints R Q R_meaning Q_meaning
    (fun i => (rates_meaning i).2) (fun i => (history_meaning.2 i).2)
    _ _ _ _ numerator rawDenominator denominator numerator_meaning raw_denominator_meaning denominator_meaning.2
    (by simpa only [denominator_meaning.1] using selected_meaning)
    tolerance tolerance_meaning.out_positive tolerance_meaning.value accuracy returned_accuracy_meaning
  · intro i
    fin_cases i
    · simpa [arrayGet,Array.make] using rate0_meaning
    · simpa [arrayGet,Array.make] using rate1_meaning
    · simpa [arrayGet,Array.make] using rate2_meaning
    · simpa [arrayGet,Array.make] using rate3_meaning
  · intro i
    fin_cases i
    · simpa [arrayGet,Array.make] using endpoint0_meaning
    · simpa [arrayGet,Array.make] using endpoint1_meaning
    · simpa [arrayGet,Array.make] using endpoint2_meaning
    · simpa [arrayGet,Array.make] using endpoint3_meaning

end
end Navier.PoloidalCompleteWork.Checker
