import Navier.CompleteWork.CellSourceLeaves

/-! Success of the actual emitted checker after its unchanged validation and
absolute-clock prefix. All arithmetic data remain the complete original input. -/
namespace Navier.CompleteWork.CellForward

open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Kernel Representation Navier.Semantics CellSourceLeaves
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
noncomputable section

theorem rate_ratio (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) (i : Fin 3) :
    free_surface.complete_work.signed_ratio (encodeSigned (CellOutput.rateNumerator input i))
      (encodeNat (CellBudget.rateDen input)) .EulerRate=ok (.Ok (CellOutput.signedRatio (CellOutput.rateNumerator input i) (CellBudget.rateDen input))) :=
  Encoded.signed_ratio_encoded _ _ (below_capacity (InputRateBounds.raw_rate_lt_pow393 input i) (by decide))
    (below_capacity (CellBudget.raw_rateDen_lt_pow389 input) (by decide))
    (FreeSurfaceTriadScaling.rateDen_pos _ (CellOutput.valid_initial_positive input valid)) _

theorem endpoint_ratio (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) (i : Fin 3) :
    free_surface.complete_work.signed_ratio (encodeSigned (CellOutput.endpointNumerator input i))
      (encodeNat (CellBudget.affineDen input)) .Endpoint=ok (.Ok (CellOutput.signedRatio (CellOutput.endpointNumerator input i) (CellBudget.affineDen input))) :=
  Encoded.signed_ratio_encoded _ _ (below_capacity (InputRateBounds.raw_endpoint_lt_pow458 input i) (by decide))
    (below_capacity (CellBudget.raw_affineDen_lt_pow453 input) (by decide))
    (FreeSurfaceTriadScaling.affineDen_pos _ _ (CellOutput.valid_initial_positive input valid)
      (CellOutput.nonzero_word_positive _ valid.duration_denominator)) _

theorem canonical_denominator_fits (input : free_surface.complete_work.TriadCellInput) :
    CellBudget.canonicalDenominator input<Navier.FreeSurface.ResidualArithmetic.capacity := by
  unfold CellBudget.canonicalDenominator
  split
  · exact Encoded.word_small 1#u64
  · exact below_capacity (CellBudget.raw_denominator_lt_pow2684 input) (by decide)

theorem positive_budget (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) :
    free_surface.complete_work.positive (encodeNat (CellBudget.canonicalDenominator input)) .Budget=
      ok (.Ok (encodeNat (CellBudget.canonicalDenominator input))) := by
  rw [Encoded.positive_encoded _ (canonical_denominator_fits input)]
  exact if_neg (Nat.ne_of_gt (CellBudget.canonical_denominator_positive input
    (CellOutput.valid_initial_positive input valid) (CellOutput.nonzero_word_positive _ valid.duration_denominator))) ▸ rfl

theorem comparison_flag (left right : ℕ) :
    (match (if left<right then Ordering.lt else if left=right then Ordering.eq else Ordering.gt) with
      | Ordering.lt => ok true | Ordering.eq => ok false | Ordering.gt => ok false : Result Bool)=
      ok (decide (left<right)) := by
  by_cases below : left<right
  · simp [below]
  · by_cases equal : left=right
    · rw [if_neg below,if_pos equal]
      simp only [below,decide_false]
    · rw [if_neg below,if_neg equal]
      simp only [below,decide_false]

theorem decision_result (condition : Prop) [Decidable condition] :
    (if decide condition=true then ok free_surface.complete_work.WorkAccuracy.BelowTolerance
      else ok free_surface.complete_work.WorkAccuracy.Inconclusive)=
      ok (if condition then free_surface.complete_work.WorkAccuracy.BelowTolerance else .Inconclusive) := by
  by_cases value : condition <;> simp [value]

theorem rate_read (input : free_surface.complete_work.TriadCellInput) (i : Fin 3) :
    Array.index_usize (Arrays.encode 3#usize (FreeSurfaceTriadScaling.rateNum
      (InitialLeaves.scaledNumerator input) (InitialLeaves.commonDenominator input))) (ModeLeaves.wordOfFin 3#usize i)=
      ok (encodeSigned (CellOutput.rateNumerator input i)) := by
  exact Arrays.index_encode 3#usize _ (ModeLeaves.wordOfFin 3#usize i) i.isLt

theorem endpoint_read (input : free_surface.complete_work.TriadCellInput) (i : Fin 3) :
    Array.index_usize (Arrays.encode 3#usize (fun k =>
      FreeSurfaceTriadScaling.affineNum (InitialLeaves.scaledNumerator input) (InitialLeaves.commonDenominator input)
        input.duration.numerator.val input.duration.denominator.val 0 k+
      FreeSurfaceTriadScaling.affineNum (InitialLeaves.scaledNumerator input) (InitialLeaves.commonDenominator input)
        input.duration.numerator.val input.duration.denominator.val 1 k)) (ModeLeaves.wordOfFin 3#usize i)=
      ok (encodeSigned (CellOutput.endpointNumerator input i)) := by
  exact Arrays.index_encode 3#usize _ (ModeLeaves.wordOfFin 3#usize i) i.isLt

local macro "finish_output " input:ident valid:ident below:ident : tactic =>
  `(tactic|
    (rw (config := {transparency := .default}) [rate_read $input 0]
     simp! only [bind_tc_ok,Scalar.clone_encoded,rate_ratio $input $valid,core.result.Result.Insts.CoreOpsTry.branch]
     rw (config := {transparency := .default}) [rate_read $input 1]
     simp! only [bind_tc_ok,Scalar.clone_encoded,rate_ratio $input $valid,core.result.Result.Insts.CoreOpsTry.branch]
     rw (config := {transparency := .default}) [rate_read $input 2]
     simp! only [bind_tc_ok,Scalar.clone_encoded,rate_ratio $input $valid,core.result.Result.Insts.CoreOpsTry.branch]
     rw (config := {transparency := .default}) [endpoint_read $input 0]
     simp! only [bind_tc_ok,Scalar.clone_encoded,endpoint_ratio $input $valid,core.result.Result.Insts.CoreOpsTry.branch]
     rw (config := {transparency := .default}) [endpoint_read $input 1]
     simp! only [bind_tc_ok,Scalar.clone_encoded,endpoint_ratio $input $valid,core.result.Result.Insts.CoreOpsTry.branch]
     rw (config := {transparency := .default}) [endpoint_read $input 2]
     simp! only [bind_tc_ok,Scalar.clone_encoded,endpoint_ratio $input $valid,core.result.Result.Insts.CoreOpsTry.branch]
     simp only [CellOutput.ofInput,CellOutput.accuracy,($below),↓reduceIte]
     rfl))

theorem check_of_valid_clock (input : free_surface.complete_work.TriadCellInput)
    (valid : CellOutput.ValidInput input) (endTime : free_surface.complete_work.RawRatio)
    (end_call : free_surface.complete_work.absolute_end
      (InitialLeaves.normalizedRatio input.start_time) input.duration=ok (.Ok endTime)) :
    free_surface.complete_work.check_triad_cell input=ok (.Ok (CellOutput.ofInput input endTime)) := by
  have start_call : free_surface.complete_work.validate input.start_time .StartTime=
      ok (.Ok (InitialLeaves.normalizedRatio input.start_time)) := by
    rw [InitialLeaves.validate_ratio_exact,if_neg valid.start_denominator]
  have duration_call := InitialLeaves.validate_nonzero_identity input.duration .Duration
    valid.duration_numerator valid.duration_denominator
  have tolerance_call : free_surface.complete_work.validate input.work_tolerance .WorkTolerance=
      ok (.Ok (InitialLeaves.normalizedRatio input.work_tolerance)) := by
    rw [InitialLeaves.validate_ratio_exact,if_neg valid.tolerance_denominator]
  have initial_call : free_surface.complete_work.validate_initial input=ok (.Ok ()) := by
    rw [InitialLeaves.validate_initial_exact,if_neg (valid.initial_denominator 0),
      if_neg (valid.initial_denominator 1),if_neg (valid.initial_denominator 2)]
  have moment_nonnegative : ¬CellBudget.moment input<0 := not_lt.mpr (CellBudget.raw_moment_nonnegative input)
  have compare_call := BudgetLeaves.compare_encoded
    (CellBudget.numerator input*(InitialLeaves.normalizedRatio input.work_tolerance).denominator.val)
    (CellBudget.denominator input*(InitialLeaves.normalizedRatio input.work_tolerance).numerator.val)
    (below_capacity (tolerance_left_bound input) (by decide))
    (below_capacity (tolerance_right_bound input) (by decide))
  have zero_call := BudgetLeaves.register_is_zero_encoded (CellBudget.numerator input)
    (below_capacity (CellBudget.raw_numerator_lt_pow3776 input) (by decide))
  have square_call := common_square input
  simp only [CellBudget.common] at square_call
  have rate_den_call := rate_denominator input
  simp only [CellBudget.common] at rate_den_call
  have moment_call := CellBudget.raw_complete_moment_encoded input
  change free_surface.complete_work.complete_moment
    (Arrays.ofFn 3#usize (fun i => Arrays.encode 2#usize (fun t =>
      FreeSurfaceTriadScaling.affineNum (InitialLeaves.scaledNumerator input)
        (InitialLeaves.commonDenominator input) input.duration.numerator.val input.duration.denominator.val t.castSucc i)))
    (Arrays.encode 3#usize (FreeSurfaceTriadScaling.rateNum (InitialLeaves.scaledNumerator input) (InitialLeaves.commonDenominator input)))
    (encodeNat (CellBudget.rateDen input)) (encodeNat (CellBudget.affineDen input))=
      ok (.Ok (encodeSigned (CellBudget.moment input))) at moment_call
  have accuracy_call :
      (if decide (CellBudget.numerator input*(InitialLeaves.normalizedRatio input.work_tolerance).denominator.val<
          CellBudget.denominator input*(InitialLeaves.normalizedRatio input.work_tolerance).numerator.val)=true
        then ok free_surface.complete_work.WorkAccuracy.BelowTolerance else ok free_surface.complete_work.WorkAccuracy.Inconclusive)=
        ok (CellOutput.accuracy input) := by
    exact decision_result _
  have canonical_budget :
      (if decide (CellBudget.numerator input=0)=true then ok (encodeNat (1#u64 : Std.U64).val)
        else ok (encodeNat (CellBudget.denominator input)))=
        ok (encodeNat (CellBudget.canonicalDenominator input)) := by
    by_cases zero : CellBudget.numerator input=0 <;>
      simp only [CellBudget.canonicalDenominator,zero,decide_true,decide_false,Bool.false_eq_true,if_false,if_true]
    rfl
  simp! only [free_surface.complete_work.check_triad_cell,start_call,duration_call,tolerance_call,
    core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,if_neg valid.duration_numerator,
    end_call,initial_call,InitialLeaves.initial_common_denominator_encoded,InitialLeaves.scaled_initial_encoded,
    square_call,rate_den_call,natural_encoded,affine_denominator,InputRateBounds.raw_euler_rates_encoded,
    InputRateBounds.raw_affine_endpoints_encoded,affine_square,tensor_product,tensor_denominator,
    tensor_square,budget_time,CellBudget.moment_factor_checked,budget_denominator,tolerance_right]
  simp! only [moment_call,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
    BudgetLeaves.signed_is_negative_encoded,moment_nonnegative,decide_false,Bool.false_eq_true,if_false,
    BudgetLeaves.signed_magnitude_encoded,budget_numerator,tolerance_left,compare_call,zero_call]
  by_cases below : CellBudget.numerator input*(InitialLeaves.normalizedRatio input.work_tolerance).denominator.val<
      CellBudget.denominator input*(InitialLeaves.normalizedRatio input.work_tolerance).numerator.val
  · simp! only [if_pos below,bind_tc_ok,if_true,canonical_budget,positive_budget input valid,
      core.result.Result.Insts.CoreOpsTry.branch]
    finish_output input valid below
  · by_cases equal : CellBudget.numerator input*(InitialLeaves.normalizedRatio input.work_tolerance).denominator.val=
        CellBudget.denominator input*(InitialLeaves.normalizedRatio input.work_tolerance).numerator.val
    · simp! only [if_neg below,if_pos equal,bind_tc_ok,Bool.false_eq_true,if_false,canonical_budget,
        positive_budget input valid,core.result.Result.Insts.CoreOpsTry.branch]
      finish_output input valid below
    · simp! only [if_neg below,if_neg equal,bind_tc_ok,Bool.false_eq_true,if_false,canonical_budget,
        positive_budget input valid,core.result.Result.Insts.CoreOpsTry.branch]
      finish_output input valid below

end
end Navier.CompleteWork.CellForward
