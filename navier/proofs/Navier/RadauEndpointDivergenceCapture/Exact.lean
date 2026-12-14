import Navier.Arithmetic.TripleRow
import Navier.RadauEndpointDivergenceCapture.ArithmeticFuns

open Aeneas Aeneas.Std Result WP
open NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.TripleAdmission
open Navier.SourceProofs.Arithmetic.TripleRow
open Navier.SourceProofs.Arithmetic.TripleSigned

set_option autoImplicit false
set_option exponentiation.threshold 8192

namespace Navier.RadauEndpointDivergenceCapture

abbrev Term := reference.triple.Term

def leftTerms (terms : Array Term 18#usize) : Slice Term :=
  ⟨terms.val.take 9, by
    have bound : terms.val.length ≤ Usize.max := (Array.to_slice terms).property
    rw [List.length_take]
    exact (Nat.min_le_right _ _).trans bound⟩

def rightTerms (terms : Array Term 18#usize) : Slice Term :=
  ⟨terms.val.drop 9, by
    have bound : terms.val.length ≤ Usize.max := (Array.to_slice terms).property
    rw [List.length_drop]
    exact (Nat.sub_le _ _).trans bound⟩

private theorem split_returns (terms : Array Term 18#usize) :
    core.slice.Slice.split_at (Array.to_slice terms) 9#usize =
      ok (leftTerms terms, rightTerms terms) := by
  have inside : (9#usize).val ≤ (Array.to_slice terms).length := by
    change 9 ≤ terms.val.length
    rw [terms.property]
    decide
  simp only [core.slice.Slice.split_at, dif_pos inside, List.splitAt_eq]
  rfl

theorem wordValue_split (terms : Array Term 18#usize) :
    wordValue (leftTerms terms) + wordValue (rightTerms terms) =
      wordValue (Array.to_slice terms) := by
  change ((terms.val.take 9).map wordTermValue).sum +
    ((terms.val.drop 9).map wordTermValue).sum = (terms.val.map wordTermValue).sum
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

private theorem add_row_returns
    (sum : reference.triple.SignedSum) (negative : Bool)
    (magnitude : reference.Register 99#usize)
    (fits : sumSize sum + denote magnitude < radix ^ 99) :
    ∃ next, NavierRadauEndpointDivergenceCapture.reference.triple.add_row sum negative magnitude =
      ok (.Ok (), next) ∧
      sumSize next = sumSize sum + denote magnitude ∧
      sumValue next = sumValue sum + (if negative then -(denote magnitude : Int) else denote magnitude) := by
  cases negative with
  | false =>
    obtain ⟨⟨status, written⟩, called, success, arithmetic⟩ := spec_imp_exists
      (add_exact sum.positive magnitude (by unfold sumSize at fits; omega))
    dsimp only at success arithmetic
    subst status
    refine ⟨{sum with positive := written}, ?_, ?_, ?_⟩
    · simp only [NavierRadauEndpointDivergenceCapture.reference.triple.add_row,
        Bool.false_eq_true, ↓reduceIte, called, bind_tc_ok]
      rfl
    · simp only [sumSize, arithmetic]
      omega
    · simp only [sumValue, Bool.false_eq_true, ↓reduceIte, arithmetic, Nat.cast_add]
      omega
  | true =>
    obtain ⟨⟨status, written⟩, called, success, arithmetic⟩ := spec_imp_exists
      (add_exact sum.negative magnitude (by unfold sumSize at fits; omega))
    dsimp only at success arithmetic
    subst status
    refine ⟨{sum with negative := written}, ?_, ?_, ?_⟩
    · simp only [NavierRadauEndpointDivergenceCapture.reference.triple.add_row,
        ↓reduceIte, called, bind_tc_ok]
      rfl
    · simp only [sumSize, arithmetic]
      omega
    · simp only [sumValue, ↓reduceIte, arithmetic, Nat.cast_add]
      omega

theorem two_nines_returns (terms : Array Term 18#usize)
    (left_valid : InputAdmitted (leftTerms terms))
    (right_valid : InputAdmitted (rightTerms terms)) :
    ∃ negative numerator,
      NavierRadauEndpointDivergenceCapture.reference.triple.evaluate_two_nines terms =
        ok (.Ok (negative, numerator)) ∧
      denote numerator = (wordValue (Array.to_slice terms)).natAbs ∧
      (if negative then -(denote numerator : Int) else denote numerator) =
        wordValue (Array.to_slice terms) ∧
      negative = decide (wordValue (Array.to_slice terms) < 0) := by
  obtain ⟨left, hleft, _, _, left_value, _, left_width⟩ :=
    evaluate_admitted (leftTerms terms) left_valid
  obtain ⟨right, hright, _, _, right_value, _, right_width⟩ :=
    evaluate_admitted (rightTerms terms) right_valid
  have width : (2 ^ 6299 + 2 ^ 6299 : Nat) < radix ^ 99 := by
    rw [TripleCapacity.register99_bits]
    decide
  obtain ⟨after_left, added_left, size_left, value_left⟩ :=
    add_row_returns emptySum left.negative left.numerator (by rw [empty_sum_size]; omega)
  obtain ⟨after_right, added_right, _, value_right⟩ :=
    add_row_returns after_left right.negative right.numerator (by rw [size_left, empty_sum_size]; omega)
  obtain ⟨⟨negative, numerator⟩, finished, magnitude, signed, sign⟩ :=
    spec_imp_exists (finish_spec after_right)
  have content : sumValue after_right = wordValue (Array.to_slice terms) := by
    rw [value_right, value_left, empty_sum_value, zero_add, left_value, right_value, wordValue_split]
  refine ⟨negative, numerator, ?_, ?_, ?_, ?_⟩
  · have empty_eq :
        ({ positive := NavierRadauEndpointDivergenceCapture.reference.Register.ZERO 99#usize,
           negative := NavierRadauEndpointDivergenceCapture.reference.Register.ZERO 99#usize } :
           reference.triple.SignedSum) = emptySum := by
      unfold NavierRadauEndpointDivergenceCapture.reference.Register.ZERO reference.Register.ZERO emptySum
      rfl
    simp! only [NavierRadauEndpointDivergenceCapture.reference.triple.evaluate_two_nines,
      lift, bind_tc_ok, split_returns, NavierRadauEndpointDivergenceCapture.reference.triple.evaluate,
      hleft, hright, core.result.Result.Insts.CoreOpsTry.branch,
      NavierRadauEndpointDivergenceCapture.core.result.Result.map_err, core.result.Result.map_err,
      NavierRadauEndpointDivergenceCapture.reference.triple.Row.impl.negative,
      NavierRadauEndpointDivergenceCapture.reference.triple.Row.impl.numerator,
      reference.triple.Row.impl.negative, reference.triple.Row.impl.numerator,
      empty_eq, added_left, added_right,
      NavierRadauEndpointDivergenceCapture.reference.triple.SignedSum.finish, finished, if_true]
  · simpa only [content] using magnitude
  · simpa only [content] using signed
  · simpa only [content] using sign

theorem first_error_returns (terms : Array Term 18#usize)
    (error : reference.triple.Error)
    (left_error : reference.triple.evaluate (leftTerms terms) = ok (.Err error)) :
    NavierRadauEndpointDivergenceCapture.reference.triple.evaluate_two_nines terms =
      ok (.Err error) := by
  simp! only [NavierRadauEndpointDivergenceCapture.reference.triple.evaluate_two_nines,
    lift, bind_tc_ok, split_returns, NavierRadauEndpointDivergenceCapture.reference.triple.evaluate,
    left_error, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem second_error_returns (terms : Array Term 18#usize)
    (left : reference.triple.Row) (error : reference.triple.Error)
    (left_ok : reference.triple.evaluate (leftTerms terms) = ok (.Ok left))
    (right_error : reference.triple.evaluate (rightTerms terms) = ok (.Err error)) :
    ∃ localIndex globalIndex factor,
      error = .Nonfinite localIndex factor ∧
      RowRefusal (rightTerms terms) error ∧
      globalIndex.val = localIndex.val + 9 ∧
      NavierRadauEndpointDivergenceCapture.reference.triple.evaluate_two_nines terms =
        ok (.Err (.Nonfinite globalIndex factor)) := by
  have size : (rightTerms terms).val.length = 9 := by
    change (terms.val.drop 9).length = 9
    rw [List.length_drop, terms.property]
    decide
  rcases refused_context (rightTerms terms) error right_error with ⟨over, _⟩ | ⟨_, refused⟩
  · rw [size] at over
    omega
  obtain ⟨localIndex, in_range, initial, refusal⟩ := refused
  have position : localIndex.val < 9 := by simpa only [size] using in_range
  obtain ⟨globalIndex, added, exact_index⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := localIndex) (y := 9#usize) (by scalar_tac))
  have located : ∃ factor, error = .Nonfinite localIndex factor := by
    rcases refusal with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, _, _, he⟩ <;> exact ⟨_, he⟩
  obtain ⟨factor, factor_error⟩ := located
  refine ⟨localIndex, globalIndex, factor, factor_error, ⟨localIndex, in_range, initial, refusal⟩,
    exact_index, ?_⟩
  simp! only [NavierRadauEndpointDivergenceCapture.reference.triple.evaluate_two_nines,
    lift, bind_tc_ok, split_returns, NavierRadauEndpointDivergenceCapture.reference.triple.evaluate,
    left_ok, right_error, factor_error, core.result.Result.Insts.CoreOpsTry.branch,
    NavierRadauEndpointDivergenceCapture.core.result.Result.map_err, core.result.Result.map_err,
    NavierRadauEndpointDivergenceCapture.reference.triple.evaluate_two_nines.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError,
    NavierRadauEndpointDivergenceCapture.reference.triple.evaluate_two_nines.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from, added, Bool.false_eq_true, ↓reduceIte]

private def two : binary64.Nonnegative := ⟨4503599627370496#u64, 1023#usize⟩

private theorem two_returns :
    NavierRadauEndpointDivergenceCapture.binary64.Nonnegative.TWO = ok two ∧
      MagnitudeValid two ∧ scaledMagnitude two = 2 ^ 1075 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold NavierRadauEndpointDivergenceCapture.binary64.Nonnegative.TWO two
    rw [Navier.SourceProofs.Word.hidden_bit, bind_tc_ok]
  · norm_num [MagnitudeValid, two]
  · norm_num [scaledMagnitude, two]

theorem doubled_product_returns (magnitude : reference.Register 99#usize)
    (step limit : binary64.Nonnegative) (step_valid : MagnitudeValid step)
    (limit_valid : MagnitudeValid limit) :
    NavierRadauEndpointDivergenceCapture.reference.triple.magnitude_le_doubled_product magnitude step limit =
      ok (decide (denote magnitude ≤ 2 ^ 1075 * scaledMagnitude step * scaledMagnitude limit)) := by
  obtain ⟨two_decoded, two_valid, two_mag⟩ := two_returns
  obtain ⟨threshold, threshold_returns, product⟩ := spec_imp_exists
    (TripleProduct.product_spec two step limit two_valid step_valid limit_valid)
  change denote threshold = TripleCapacity.tripleMagnitude two step limit at product
  rw [TripleCapacity.tripleMagnitude, two_mag] at product
  obtain ⟨order, compared, ordering⟩ := spec_imp_exists (compare_spec magnitude threshold)
  change Ordered (denote magnitude) (denote threshold) order at ordering
  rw [← product]
  simp only [NavierRadauEndpointDivergenceCapture.reference.triple.magnitude_le_doubled_product,
    two_decoded, bind_tc_ok,
    NavierRadauEndpointDivergenceCapture.reference.triple.product,
    NavierRadauEndpointDivergenceCapture.reference.Register.compare, threshold_returns, compared]
  cases order with
  | lt =>
    have bound : denote magnitude ≤ denote threshold := (show denote magnitude < denote threshold from ordering).le
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      NavierRadauEndpointDivergenceCapture.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq,
      NavierFreeSurfaceResponsePiecewiseChargeSource.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq, bound]
  | eq =>
    have bound : denote magnitude ≤ denote threshold := (show denote magnitude = denote threshold from ordering).le
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      NavierRadauEndpointDivergenceCapture.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq,
      NavierFreeSurfaceResponsePiecewiseChargeSource.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq, bound]
  | gt =>
    have bound : ¬denote magnitude ≤ denote threshold :=
      not_le.mpr (show denote threshold < denote magnitude from ordering)
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      NavierRadauEndpointDivergenceCapture.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq,
      NavierFreeSurfaceResponsePiecewiseChargeSource.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq, bound]

end Navier.RadauEndpointDivergenceCapture

/-- info: 'Navier.RadauEndpointDivergenceCapture.two_nines_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointDivergenceCapture.two_nines_returns

/-- info: 'Navier.RadauEndpointDivergenceCapture.first_error_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointDivergenceCapture.first_error_returns

/-- info: 'Navier.RadauEndpointDivergenceCapture.second_error_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointDivergenceCapture.second_error_returns

/-- info: 'Navier.RadauEndpointDivergenceCapture.doubled_product_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointDivergenceCapture.doubled_product_returns
