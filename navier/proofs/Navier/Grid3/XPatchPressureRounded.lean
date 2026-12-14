import Navier.Grid3.XPatchPressureTerm
import Navier.PeriodicPatchTractionSource.Rounding

/-! The ordered X interval reduction uses the emitted signed leaves.
The call premises bind the original words and the interval handed to rounding. -/

open Aeneas Aeneas.Std Result WP Finset NavierPeriodicPatchTractionSource
open NavierGrid3Source.cartesian.grid3.layout
open Navier.PeriodicPatchTractionSource

namespace Navier.Grid3.XPatchPressureRounded

open cartesian.stokes3.stress.patch.arithmetic (Integer Interval)
open SharedArithmetic (intDenote)
open SuccessfulCall (rustThen)
open XPatchPressure (Tables TablesEnclose Words)

set_option autoImplicit false

private def addEndpoints (left right : Interval) :
    Result (core.result.Result Interval SharedArithmetic.Error) :=
  rustThen (Integer.add left.lower right.lower) fun lower =>
    rustThen (Integer.add left.upper right.upper) fun upper => ok (.Ok ⟨lower, upper⟩)

private theorem addEndpoints_successful (left right out : Interval)
    (called : addEndpoints left right = ok (.Ok out)) :
    intDenote out.lower = intDenote left.lower + intDenote right.lower ∧
    intDenote out.upper = intDenote left.upper + intDenote right.upper := by
  unfold addEndpoints at called
  obtain ⟨lower, lo, tail⟩ := SuccessfulCall.successful _ _ _ called
  obtain ⟨upper, hi, tail⟩ := SuccessfulCall.successful _ _ _ tail
  have same := core.result.Result.Ok.inj (Result.ok.inj tail)
  subst out
  exact ⟨Signed104.add_successful _ _ _ lo, Signed104.add_successful _ _ _ hi⟩

private def accumulate (terms : List Interval) (start : Interval) :
    Result (core.result.Result Interval SharedArithmetic.Error) :=
  match terms with
  | [] => ok (.Ok start)
  | term :: tail => rustThen (addEndpoints start term) (accumulate tail)

private theorem accumulate_successful (terms : List Interval) (start out : Interval)
    (called : accumulate terms start = ok (.Ok out)) :
    intDenote out.lower = intDenote start.lower + (terms.map (intDenote ∘ Interval.lower)).sum ∧
    intDenote out.upper = intDenote start.upper + (terms.map (intDenote ∘ Interval.upper)).sum := by
  induction terms generalizing start with
  | nil =>
    have same := core.result.Result.Ok.inj (Result.ok.inj called)
    subst out
    simp
  | cons term tail induction =>
    obtain ⟨next, pushed, rest⟩ := SuccessfulCall.successful _ _ _ called
    obtain ⟨lo, hi⟩ := addEndpoints_successful start term next pushed
    obtain ⟨lower, upper⟩ := induction next rest
    exact ⟨by rw [lower, lo, List.map_cons, List.sum_cons, Function.comp_apply, add_assoc],
      by rw [upper, hi, List.map_cons, List.sum_cons, Function.comp_apply, add_assoc]⟩

private def zero : Interval := ⟨PressureSum.initial, PressureSum.initial⟩

private def orient (negative : Bool) (interval : Interval) : Result (core.result.Result Interval SharedArithmetic.Error) :=
  if negative then do
    let lower ← Integer.negate interval.upper
    let upper ← Integer.negate interval.lower
    ok (.Ok ⟨lower, upper⟩)
  else ok (.Ok interval)

/-- Starting at zero, push each term in source cell order, then the gauge.
Negative orientation negates and swaps endpoints once. -/
def assemble (negative : Bool) (terms : List Interval) (gauge : Interval) :
    Result (core.result.Result Interval SharedArithmetic.Error) :=
  rustThen (accumulate (terms ++ [gauge]) zero) (orient negative)

private theorem orient_successful (negative : Bool) (input out : Interval)
    (called : orient negative input = ok (.Ok out)) :
    intDenote out.lower = (if negative then -intDenote input.upper else intDenote input.lower) ∧
    intDenote out.upper = (if negative then -intDenote input.lower else intDenote input.upper) := by
  cases negative
  · have same := core.result.Result.Ok.inj (Result.ok.inj called)
    subst out
    exact ⟨rfl, rfl⟩
  · obtain ⟨lower, lowerCall, lo, _⟩ := spec_imp_exists (Register104.negate_spec input.upper)
    obtain ⟨upper, upperCall, hi, _⟩ := spec_imp_exists (Register104.negate_spec input.lower)
    unfold orient at called
    rw [if_pos rfl, lowerCall, bind_tc_ok, upperCall, bind_tc_ok] at called
    have same := core.result.Result.Ok.inj (Result.ok.inj called)
    subst out
    exact ⟨lo, hi⟩

theorem assemble_successful (negative : Bool) (terms : List Interval) (gauge out : Interval)
    (called : assemble negative terms gauge = ok (.Ok out)) :
    let low := (terms.map (intDenote ∘ Interval.lower)).sum + intDenote gauge.lower
    let high := (terms.map (intDenote ∘ Interval.upper)).sum + intDenote gauge.upper
    intDenote out.lower = (if negative then -high else low) ∧
    intDenote out.upper = (if negative then -low else high) := by
  obtain ⟨total, added, oriented⟩ := SuccessfulCall.successful _ _ _ called
  obtain ⟨lo, hi⟩ := accumulate_successful _ _ _ added
  simp only [zero, PressureSum.initial_exact, zero_add, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, Function.comp_apply] at lo hi
  simpa only [lo, hi] using orient_successful negative total out oriented

private theorem dyadic_total {n : ℕ} (term : Fin n → Integer) (gauge : Integer) :
    (((∑ i, intDenote (term i)) + intDenote gauge : ℤ) : ℝ) / 2 ^ 3366 =
      (∑ i, Gauge.dyadic 3366 (term i)) + Gauge.dyadic 3366 gauge := by
  simp only [Gauge.dyadic, Gauge.realDenote, Int.cast_add, Int.cast_sum, add_div, sum_div]

theorem rounded_fold {grid : Layout3} (admitted : AdmittedIntegerLayout grid)
    (words : Words) (tables : Tables grid) (table : TablesEnclose words tables)
    (sample pressure : FaceTable.Cells grid → U64) (terms : FaceTable.Cells grid → Interval)
    (sum : Integer) (gauge input : Interval) (centre radius : U64)
    (calledTerm : ∀ cell, cartesian.stokes3.stress.patch.kernel.term (sample cell)
      (XPatchPressureGauge.lengths words) (XPatchPressureTerm.weightsAt admitted tables cell) =
        ok (.Ok (terms cell)))
    (summed : PressureSum.accumulate (List.ofFn pressure) PressureSum.initial = ok (.Ok sum))
    (calledGauge : cartesian.stokes3.stress.patch.kernel.gauge sum (XPatchPressureGauge.lengths words)
      (XPatchPressureGauge.spans words) grid.cells = ok (.Ok gauge))
    (assembled : assemble words.negative (List.ofFn terms) gauge = ok (.Ok input))
    (rounded : input.rounded = ok (.Ok (centre, radius))) :
    Word104.FiniteWord centre ∧ Word104.FiniteWord radius ∧ 0 ≤ Word104.decoded radius ∧
    |XPatchPressure.fold admitted words (XPatchPressure.decode sample) (XPatchPressure.decode pressure) -
      Word104.decoded centre| ≤ Word104.decoded radius := by
  obtain ⟨low, high⟩ := assemble_successful _ _ _ _ assembled
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def] at low high
  have endpoints := XPatchPressureTerm.fold_enclosed_of_calls admitted words tables table
    sample pressure terms sum gauge calledTerm summed calledGauge
  have exactBounds :
      (intDenote input.lower : ℝ) / 2 ^ 3366 ≤
        XPatchPressure.fold admitted words (XPatchPressure.decode sample) (XPatchPressure.decode pressure) ∧
      XPatchPressure.fold admitted words (XPatchPressure.decode sample) (XPatchPressure.decode pressure) ≤
        (intDenote input.upper : ℝ) / 2 ^ 3366 := by
    by_cases negative : words.negative
    · rw [if_pos negative] at low high
      rw [low, high, Int.cast_neg, Int.cast_neg, neg_div, neg_div, dyadic_total, dyadic_total]
      simpa only [if_pos negative] using endpoints
    · rw [if_neg negative] at low high
      rw [low, high, dyadic_total, dyadic_total]
      simpa only [if_neg negative] using endpoints
  obtain ⟨finiteCentre, finiteRadius, nonnegative, encloses⟩ :=
    ActualCentre.successful input centre radius rounded
  exact ⟨finiteCentre, finiteRadius, nonnegative, encloses _ exactBounds.1 exactBounds.2⟩

end Navier.Grid3.XPatchPressureRounded

/-- info: 'Navier.Grid3.XPatchPressureRounded.assemble_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchPressureRounded.assemble_successful

/-- info: 'Navier.Grid3.XPatchPressureRounded.rounded_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchPressureRounded.rounded_fold
