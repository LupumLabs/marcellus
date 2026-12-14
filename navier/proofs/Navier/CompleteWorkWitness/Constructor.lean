import Navier.CompleteWorkWitness.AllCalls
import Navier.CompleteWorkWitness.EndpointCalls

/-! The actual optional producer on an actual accepted base cell. The same
borrowed base, complete raw input, absolute interval and copied test are
retained. Original budget/tolerance/accuracy fields are never updated. -/
namespace Navier.CompleteWorkWitness.Constructor
open Aeneas Aeneas.Std Result WP NavierCompleteWorkSource
open Navier.CompleteWork Navier.CompleteWork.Representation CellSourceLeaves
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
noncomputable section

def output (base : free_surface.complete_work.WorkCell) (test : SourceInput.SourceTest) :
    free_surface.complete_work.paired_witness.PairedWitness :=
  ⟨base,test,BudgetCalls.budget (EndpointModel.lower base.input test) (EndpointModel.denominator base.input),
    BudgetCalls.budget (EndpointModel.upper base.input) (EndpointModel.denominator base.input)⟩

theorem lower_nonnegative_model (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest)
    (nonnegative : ¬EndpointModel.minorant input test<0) :
    (EndpointModel.minorant input test).natAbs*input.duration.numerator.val*CellBudget.tensorDen input*3=
      EndpointModel.lower input test := by
  have same : (EndpointModel.minorant input test).natAbs=(EndpointModel.minorant input test).toNat := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_natAbs,abs_of_nonneg (not_lt.mp nonnegative),Int.toNat_of_nonneg (not_lt.mp nonnegative)]
  rw [same]
  rfl

theorem lower_negative_model (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest)
    (negative : EndpointModel.minorant input test<0) : EndpointModel.lower input test=0 := by
  unfold EndpointModel.lower Budgets.lowerNumerator
  have zero : (EndpointModel.minorant input test).toNat=0 := Int.toNat_eq_zero.mpr negative.le
  change (EndpointModel.minorant input test).toNat*input.duration.numerator.val*CellBudget.tensorDen input*3=0
  rw [zero]
  simp only [zero_mul]

theorem denominator_positive (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) :
    0<EndpointModel.denominator input :=
  Budgets.shared_denominator_pos _ _
    (Navier.Semantics.FreeSurfaceTriadScaling.tensorDen_pos _ _ (CellOutput.valid_initial_positive input valid)
      (CellOutput.nonzero_word_positive _ valid.duration_denominator))
    (CellOutput.nonzero_word_positive _ valid.duration_denominator)

theorem lower_capacity (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    EndpointModel.lower input test<Navier.FreeSurface.ResidualArithmetic.capacity := by
  by_cases negative : EndpointModel.minorant input test<0
  · rw [lower_negative_model input test negative]
    exact Encoded.word_small 0#u64
  · rw [←lower_nonnegative_model input test negative]
    exact below_capacity (EndpointCapacity.lower_full input test) (by decide)

theorem construct_of_actual_base (input : free_surface.complete_work.TriadCellInput)
    (base : free_surface.complete_work.WorkCell) (test : SourceInput.SourceTest)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok base)) :
    free_surface.complete_work.paired_witness.construct_paired_witness base test=ok (.Ok (output base test)) := by
  have valid:=BaseCall.valid_input input base actual
  have same_input:=CellCorrectness.accepted_input_exact input base actual
  have raw_num:=BaseCall.raw_budget_numerator input base actual
  have all_call:=AllCalls.all_call input test
  change free_surface.complete_work.paired_witness.all_moments
    (Arrays.ofFn 3#usize (fun i => Arrays.encode 2#usize (fun t =>
      Navier.Semantics.FreeSurfaceTriadScaling.affineNum (InitialLeaves.scaledNumerator input)
        (InitialLeaves.commonDenominator input) input.duration.numerator.val input.duration.denominator.val t.castSucc i)))
    (Arrays.encode 3#usize (Navier.Semantics.FreeSurfaceTriadScaling.rateNum
      (InitialLeaves.scaledNumerator input) (InitialLeaves.commonDenominator input))) test
    (encodeNat (CellBudget.rateDen input)) (encodeNat (CellBudget.affineDen input))=
      ok (.Ok (RawMoments.state input test 54)) at all_call
  have square_call:=common_square input
  have rden_call:=rate_denominator input
  simp only [CellBudget.common] at square_call rden_call
  have trace_neg:=Encoded.negate_encoded
    (EndpointModel.trace input*(input.duration.numerator.val:ℤ))
    (below_capacity (EndpointCapacity.trace_time input) (by decide))
  have minorant_neg:=Encoded.negate_encoded (-EndpointModel.minorant input test)
    (by simpa only [Int.natAbs_neg] using below_capacity (EndpointCapacity.minorant input test) (by decide))
  have lower_call:=BudgetCalls.canonical_budget (EndpointModel.lower input test) (EndpointModel.denominator input)
    (lower_capacity input test) (below_capacity (EndpointCapacity.denominator input) (by decide))
    (denominator_positive input valid)
  have upper_call:=BudgetCalls.canonical_budget (EndpointModel.upper input) (EndpointModel.denominator input)
    (below_capacity (EndpointCapacity.upper input) (by decide))
    (below_capacity (EndpointCapacity.denominator input) (by decide)) (denominator_positive input valid)
  have state_call : RawMoments.state input test 54=
      { trace:=encodeSigned (EndpointModel.trace input),action:=encodeSigned (EndpointModel.action input test),
        strain:=encodeSigned (EndpointModel.strain test) } := rfl
  have h_word : (281474976710656#u64 : Std.U64).val=Budgets.q48 := rfl
  have upper_sign : ¬EndpointModel.upperSigned input<0 := not_lt.mpr (EndpointModel.upper_nonnegative input)
  simp! only [free_surface.complete_work.paired_witness.construct_paired_witness,same_input,raw_num,
    InitialLeaves.initial_common_denominator_encoded,InitialLeaves.scaled_initial_encoded,
    core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,square_call,rden_call,natural_encoded,
    affine_denominator,InputRateBounds.raw_euler_rates_encoded,InputRateBounds.raw_affine_endpoints_encoded,
    affine_square,tensor_product,tensor_denominator,all_call,state_call,
    BudgetCalls.register_clone,BudgetCalls.signed_positive,EndpointCalls.upper_triple,
    EndpointCalls.trace_time,free_surface.complete_work.checked,trace_neg,EndpointCalls.upper_join,
    BudgetLeaves.signed_is_negative_encoded,upper_sign,decide_false,Bool.false_eq_true,if_false,
    Words.q48_denominator_exact,h_word,BudgetCalls.h_squared,BudgetLeaves.signed_magnitude_encoded,
    EndpointCalls.upper_product,BudgetCalls.double_h,EndpointCalls.cross,EndpointCalls.energy,
    EndpointCalls.minorant_join,minorant_neg,neg_neg]
  by_cases negative : EndpointModel.minorant input test<0
  · have zero:=lower_negative_model input test negative
    simp! only [negative,decide_true,if_true,natural_encoded,EndpointCalls.denominator_square,
      EndpointCalls.denominator_time,BudgetCalls.moment_factor,EndpointCalls.denominator_moment,
      EndpointCalls.denominator_full,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
    have zero_call:=lower_call
    rw [zero] at zero_call
    simp! only [show (0#u64 : Std.U64).val=0 from rfl,zero_call,upper_call,zero,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,output,same_input]
  · have same_lower:=lower_nonnegative_model input test negative
    simp! only [negative,decide_false,Bool.false_eq_true,if_false,BudgetLeaves.signed_magnitude_encoded,
      EndpointCalls.lower_time,EndpointCalls.lower_tensor,EndpointCalls.lower_full,same_lower,
      EndpointCalls.denominator_square,EndpointCalls.denominator_time,BudgetCalls.moment_factor,
      EndpointCalls.denominator_moment,EndpointCalls.denominator_full,lower_call,upper_call,
      core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,output,same_input]

end
end Navier.CompleteWorkWitness.Constructor
