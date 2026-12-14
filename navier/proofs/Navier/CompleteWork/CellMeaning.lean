import Navier.CompleteWork.CellSourceLeaves

/-! Denotation of the exact assembled output. Source success is connected in
CellCorrectness; no output field or physical-work premise is assumed here. -/
namespace Navier.CompleteWork.CellMeaning

open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Kernel Representation Navier.Semantics CellSourceLeaves
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
noncomputable section

theorem arrayThree_ofFn {α : Type} (f : Fin 3 → α) (i : Fin 3) :
    Meaning.arrayThree (Arrays.ofFn 3#usize f) i=f i := by
  simp only [Meaning.arrayThree,Arrays.ofFn,List.get_eq_getElem,List.getElem_ofFn]
  congr 1

theorem initial_matches (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) :
    FreeSurfaceTriadScaling.initial (CellBudget.coefficients input) (CellBudget.common input)=Meaning.initial input := by
  funext i
  have ratio := InitialLeaves.scaled_initial_ratio_identity input valid.initial_denominator i
  change (InitialLeaves.scaledNumerator input i:ℚ)/(InitialLeaves.commonDenominator input:ℚ)=
    Meaning.signedRatioValue (InitialLeaves.initialWords input i)
  simpa only [InitialLeaves.rawSignedValue,Meaning.signedRatioValue,Int.cast_ite,Int.cast_neg,Int.cast_natCast] using ratio

theorem signed_ratio_den_positive (a : ℤ) (d : ℕ)
    (small : d<Navier.FreeSurface.ResidualArithmetic.capacity) (positive : 0<d) :
    0<natValue (CellOutput.signedRatio a d).denominator := by
  unfold CellOutput.signedRatio
  by_cases zero : a=0
  · simp only [if_pos zero,encodeNat_value 1 (Encoded.word_small 1#u64)]
    decide
  · simpa only [if_neg zero,encodeNat_value d small] using positive

theorem signed_ratio_value (a : ℤ) (d : ℕ)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hd : d<Navier.FreeSurface.ResidualArithmetic.capacity) :
    Meaning.returnedSignedValue (CellOutput.signedRatio a d)=(a:ℚ)/(d:ℚ) := by
  unfold Meaning.returnedSignedValue CellOutput.signedRatio
  rw [encodeSigned_value a ha]
  by_cases zero : a=0
  · simp only [zero,Int.cast_zero,zero_div]
  · rw [if_neg zero,encodeNat_value d hd]

theorem signed_ratio_zero_den (a : ℤ) (d : ℕ)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (zero : signedValue (CellOutput.signedRatio a d).numerator=0) :
    natValue (CellOutput.signedRatio a d).denominator=1 := by
  change signedValue (encodeSigned a)=0 at zero
  rw [encodeSigned_value a ha] at zero
  simp only [CellOutput.signedRatio,zero,if_true,encodeNat_value 1 (Encoded.word_small 1#u64)]

theorem rate_value (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) (i : Fin 3) :
    (CellOutput.rateNumerator input i:ℚ)/(CellBudget.rateDen input:ℚ)=FreeSurfaceTriadRational.rate (Meaning.initial input) i := by
  have same := congrFun (FreeSurfaceTriadScaling.rateNum_div (CellBudget.coefficients input) (CellBudget.common input)
    (CellOutput.valid_initial_positive input valid)) i
  rw [initial_matches input valid] at same
  exact same

theorem endpoint_value (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) (i : Fin 3) :
    (CellOutput.endpointNumerator input i:ℚ)/(CellBudget.affineDen input:ℚ)=
      Meaning.initial input i+Meaning.ratioValue input.duration*FreeSurfaceTriadRational.rate (Meaning.initial input) i := by
  unfold CellOutput.endpointNumerator
  unfold CellBudget.affineDen
  rw [Int.cast_add,add_div,
    FreeSurfaceTriadScaling.affineNum_div _ _ _ _ (CellOutput.valid_initial_positive input valid)
      (CellOutput.nonzero_word_positive _ valid.duration_denominator) 0 i,
    FreeSurfaceTriadScaling.affineNum_div _ _ _ _ (CellOutput.valid_initial_positive input valid)
      (CellOutput.nonzero_word_positive _ valid.duration_denominator) 1 i]
  change FreeSurfaceTriadScaling.initial (CellBudget.coefficients input) (CellBudget.common input) i+
      FreeSurfaceTriadScaling.duration input.duration.numerator.val input.duration.denominator.val*
      FreeSurfaceTriadScaling.derivative (CellBudget.coefficients input) (CellBudget.common input) i=_
  rw [FreeSurfaceTriadScaling.rateNum_div _ _ (CellOutput.valid_initial_positive input valid),initial_matches input valid]
  rfl

theorem budget_value (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input)
    (endTime : free_surface.complete_work.RawRatio) :
    Meaning.returnedBudgetValue (CellOutput.ofInput input endTime)=
      FreeSurfaceTriadRational.cellBudget (Meaning.initial input) (FreeSurfaceTriadRational.rate (Meaning.initial input))
        (Meaning.ratioValue input.duration) := by
  change (natValue (encodeNat (CellBudget.numerator input)):ℚ)/
    (natValue (encodeNat (CellBudget.canonicalDenominator input)):ℚ)=_
  rw [encodeNat_value _ (below_capacity (CellBudget.raw_numerator_lt_pow3776 input) (by decide)),
    encodeNat_value _ (by
      unfold CellBudget.canonicalDenominator
      split
      · exact Encoded.word_small 1#u64
      · exact below_capacity (CellBudget.raw_denominator_lt_pow2684 input) (by decide)),
    CellBudget.canonical_budget_eq_rationalBudget,
    FreeSurfaceTriadScaling.cellBudget_rate_eq _ _ _ _ (CellOutput.valid_initial_positive input valid)
      (CellOutput.nonzero_word_positive _ valid.duration_denominator),initial_matches input valid]
  rfl

theorem budget_numeric_value (input : free_surface.complete_work.TriadCellInput)
    (endTime : free_surface.complete_work.RawRatio) :
    Meaning.returnedBudgetValue (CellOutput.ofInput input endTime)=
      (CellBudget.numerator input:ℚ)/(CellBudget.canonicalDenominator input:ℚ) := by
  change (natValue (encodeNat (CellBudget.numerator input)):ℚ)/
    (natValue (encodeNat (CellBudget.canonicalDenominator input)):ℚ)=_
  rw [encodeNat_value _ (below_capacity (CellBudget.raw_numerator_lt_pow3776 input) (by decide)),
    encodeNat_value _ (by
      unfold CellBudget.canonicalDenominator
      split
      · exact Encoded.word_small 1#u64
      · exact below_capacity (CellBudget.raw_denominator_lt_pow2684 input) (by decide))]

theorem accuracy_value (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input)
    (endTime : free_surface.complete_work.RawRatio) :
    (CellOutput.ofInput input endTime).accuracy=
      if Meaning.returnedBudgetValue (CellOutput.ofInput input endTime)<Meaning.ratioValue input.work_tolerance
        then .BelowTolerance else .Inconclusive := by
  have cross := BudgetLeaves.ratio_lt_iff_cross (CellBudget.numerator input) (CellBudget.denominator input)
    (InitialLeaves.normalizedRatio input.work_tolerance).numerator.val
    (InitialLeaves.normalizedRatio input.work_tolerance).denominator.val
    (CellBudget.denominator_positive input (CellOutput.valid_initial_positive input valid)
      (CellOutput.nonzero_word_positive _ valid.duration_denominator))
    (CellOutput.normalized_denominator_positive input.work_tolerance valid.tolerance_denominator)
  change (CellOutput.accuracy input)=_
  rw [budget_numeric_value]
  change (if CellBudget.numerator input*(InitialLeaves.normalizedRatio input.work_tolerance).denominator.val<
      CellBudget.denominator input*(InitialLeaves.normalizedRatio input.work_tolerance).numerator.val then _ else _)=_
  simp only [←cross]
  have normalized := InitialLeaves.normalized_ratio_value input.work_tolerance
  change (if (CellBudget.numerator input:ℚ)/(CellBudget.canonicalDenominator input:ℚ)<
      ((InitialLeaves.normalizedRatio input.work_tolerance).numerator.val:ℚ)/
        ((InitialLeaves.normalizedRatio input.work_tolerance).denominator.val:ℚ) then _ else _)=_
  rw [normalized]
  rfl

end
end Navier.CompleteWork.CellMeaning
