import Navier.CompleteWork.CellMeaning

/-! Every field of the complete output model denotes the original raw input.
This theorem needs the actual checked clock equation, not an unchecked end time. -/
namespace Navier.CompleteWork.CellDenotation

open Aeneas Aeneas.Std Result WP NavierCompleteWorkSource
open Kernel Representation Navier.Semantics CellSourceLeaves CellMeaning
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
noncomputable section

theorem ofInput_denotation (input : free_surface.complete_work.TriadCellInput)
    (valid : CellOutput.ValidInput input) (endTime : free_surface.complete_work.RawRatio)
    (end_call : free_surface.complete_work.absolute_end (InitialLeaves.normalizedRatio input.start_time)
      input.duration=ok (.Ok endTime)) : Meaning.Denotation input (CellOutput.ofInput input endTime) := by
  have common_positive := CellOutput.valid_initial_positive input valid
  have duration_den_positive := CellOutput.nonzero_word_positive _ valid.duration_denominator
  have rate_small := below_capacity (CellBudget.raw_rateDen_lt_pow389 input) (by decide)
  have affine_small := below_capacity (CellBudget.raw_affineDen_lt_pow453 input) (by decide)
  have rate_positive := FreeSurfaceTriadScaling.rateDen_pos _ common_positive
  have affine_positive := FreeSurfaceTriadScaling.affineDen_pos _ _ common_positive duration_den_positive
  have end_spec := InitialLeaves.absolute_end_spec (InitialLeaves.normalizedRatio input.start_time) input.duration
  rw [end_call,spec_ok] at end_spec
  refine {
    input_same:=rfl
    start_den_positive:=CellOutput.nonzero_word_positive _ valid.start_denominator
    duration_den_positive:=duration_den_positive
    duration_positive:=CellOutput.nonzero_word_positive _ valid.duration_numerator
    tolerance_den_positive:=CellOutput.nonzero_word_positive _ valid.tolerance_denominator
    initial_den_positive:=fun i => CellOutput.nonzero_word_positive _ (valid.initial_denominator i)
    end_den_positive:=?_
    end_value:=?_
    rate_canonical:=?_
    rate_den_positive:=?_
    rate_value:=?_
    rate_zero_den:=?_
    endpoint_canonical:=?_
    endpoint_den_positive:=?_
    endpoint_value:=?_
    endpoint_zero_den:=?_
    budget_den_positive:=?_
    budget_zero_den:=?_
    budget_value:=CellMeaning.budget_value input valid endTime
    accuracy:=CellMeaning.accuracy_value input valid endTime }
  · change 0<endTime.denominator.val
    rw [end_spec.2.1]
    exact Nat.mul_pos (CellOutput.normalized_denominator_positive _ valid.start_denominator) duration_den_positive
  · have value := InitialLeaves.absolute_end_ratio_identity _ _ _ end_call
      (by
        have positive := CellOutput.normalized_denominator_positive input.start_time valid.start_denominator
        intro zero
        rw [zero] at positive
        exact Nat.not_lt_zero _ positive) valid.duration_denominator
    rw [InitialLeaves.normalized_ratio_value] at value
    exact value
  · intro i
    change Canonical (Meaning.arrayThree
      (Arrays.ofFn 3#usize (fun k => CellOutput.signedRatio (CellOutput.rateNumerator input k) (CellBudget.rateDen input))) i).numerator
    rw [arrayThree_ofFn]
    exact encodeSigned_canonical _ (below_capacity (InputRateBounds.raw_rate_lt_pow393 input i) (by decide))
  · intro i
    change 0<natValue (Meaning.arrayThree
      (Arrays.ofFn 3#usize (fun k => CellOutput.signedRatio (CellOutput.rateNumerator input k) (CellBudget.rateDen input))) i).denominator
    rw [arrayThree_ofFn]
    exact signed_ratio_den_positive _ _ rate_small rate_positive
  · intro i
    change Meaning.returnedSignedValue (Meaning.arrayThree
      (Arrays.ofFn 3#usize (fun k => CellOutput.signedRatio (CellOutput.rateNumerator input k) (CellBudget.rateDen input))) i)=_
    rw [arrayThree_ofFn,signed_ratio_value (CellOutput.rateNumerator input i) (CellBudget.rateDen input)
      (below_capacity (InputRateBounds.raw_rate_lt_pow393 input i) (by decide)) rate_small]
    exact CellMeaning.rate_value input valid i
  · intro i zero
    change signedValue (Meaning.arrayThree
      (Arrays.ofFn 3#usize (fun k => CellOutput.signedRatio (CellOutput.rateNumerator input k) (CellBudget.rateDen input))) i).numerator=0 at zero
    change natValue (Meaning.arrayThree
      (Arrays.ofFn 3#usize (fun k => CellOutput.signedRatio (CellOutput.rateNumerator input k) (CellBudget.rateDen input))) i).denominator=1
    rw [arrayThree_ofFn] at zero ⊢
    exact signed_ratio_zero_den _ _ (below_capacity (InputRateBounds.raw_rate_lt_pow393 input i) (by decide)) zero
  · intro i
    change Canonical (Meaning.arrayThree
      (Arrays.ofFn 3#usize (fun k => CellOutput.signedRatio (CellOutput.endpointNumerator input k) (CellBudget.affineDen input))) i).numerator
    rw [arrayThree_ofFn]
    exact encodeSigned_canonical _ (below_capacity (InputRateBounds.raw_endpoint_lt_pow458 input i) (by decide))
  · intro i
    change 0<natValue (Meaning.arrayThree
      (Arrays.ofFn 3#usize (fun k => CellOutput.signedRatio (CellOutput.endpointNumerator input k) (CellBudget.affineDen input))) i).denominator
    rw [arrayThree_ofFn]
    exact signed_ratio_den_positive _ _ affine_small affine_positive
  · intro i
    change Meaning.returnedSignedValue (Meaning.arrayThree
      (Arrays.ofFn 3#usize (fun k => CellOutput.signedRatio (CellOutput.endpointNumerator input k) (CellBudget.affineDen input))) i)=_
    rw [arrayThree_ofFn,signed_ratio_value (CellOutput.endpointNumerator input i) (CellBudget.affineDen input)
      (below_capacity (InputRateBounds.raw_endpoint_lt_pow458 input i) (by decide)) affine_small]
    exact CellMeaning.endpoint_value input valid i
  · intro i zero
    change signedValue (Meaning.arrayThree
      (Arrays.ofFn 3#usize (fun k => CellOutput.signedRatio (CellOutput.endpointNumerator input k) (CellBudget.affineDen input))) i).numerator=0 at zero
    change natValue (Meaning.arrayThree
      (Arrays.ofFn 3#usize (fun k => CellOutput.signedRatio (CellOutput.endpointNumerator input k) (CellBudget.affineDen input))) i).denominator=1
    rw [arrayThree_ofFn] at zero ⊢
    exact signed_ratio_zero_den _ _ (below_capacity (InputRateBounds.raw_endpoint_lt_pow458 input i) (by decide)) zero
  · change 0<natValue (encodeNat (CellBudget.canonicalDenominator input))
    have positive := CellBudget.canonical_denominator_positive input common_positive duration_den_positive
    have fits : CellBudget.canonicalDenominator input<Navier.FreeSurface.ResidualArithmetic.capacity := by
      unfold CellBudget.canonicalDenominator
      split
      · exact Encoded.word_small 1#u64
      · exact below_capacity (CellBudget.raw_denominator_lt_pow2684 input) (by decide)
    simpa only [encodeNat_value _ fits] using positive
  · intro zero
    change natValue (encodeNat (CellBudget.numerator input))=0 at zero
    rw [encodeNat_value _ (below_capacity (CellBudget.raw_numerator_lt_pow3776 input) (by decide))] at zero
    change natValue (encodeNat (CellBudget.canonicalDenominator input))=1
    simp only [CellBudget.canonicalDenominator,if_pos zero,encodeNat_value 1 (Encoded.word_small 1#u64)]

end
end Navier.CompleteWork.CellDenotation
