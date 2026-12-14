import Max.Generated.CompactUpdateSource.Funs

/-! Refinement of the captured FastTwoSum and compact update on finite words. -/

namespace Max.CompactUpdate

open Aeneas Aeneas.Std Result Max.CompactBinary64 Max.FastTwoSum
open Max.SteadyRow (absoluteWord)
open MaxCompactUpdateSource.sum (add_compact two_sum)
open core.option.Option.Insts.CoreOpsTry_traitTry (branch)
open core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible (from_residual)
open scoped max.binary64

private theorem infinity_nonfinite (negative : Bool) : ¬ FiniteWord (max.binary64.infinity negative) := by
  cases negative <;> decide

private theorem add_finite (left right : U64) (leftFinite : FiniteWord left)
    (rightFinite : FiniteWord right) : max.binary64.add left right =
      ok ((roundedAdd left right).getD
        (max.binary64.infinity (decide (valueUnits left + valueUnits right < 0)))) := by
  rw [max.binary64.add, if_pos ⟨leftFinite, rightFinite⟩]

private theorem add_some {left right word : U64} (leftFinite : FiniteWord left)
    (rightFinite : FiniteWord right) (rounded : roundedAdd left right = some word) :
    max.binary64.add left right = ok word := by
  rw [add_finite left right leftFinite rightFinite, rounded]
  rfl

private theorem absolute_finite {word : U64} (finite : FiniteWord word) : FiniteWord (absoluteWord word) := by
  unfold absoluteWord
  split
  · exact (finite_opposite word).mpr finite
  · exact finite

private theorem absolute_value (word : U64) : valueUnits (absoluteWord word) = |valueUnits word| := by
  unfold absoluteWord
  split
  · rename_i negative
    rw [valueUnits_opposite, abs_of_nonpos]
    by_contra! positive
    simpa [negative] using ((valueUnits_pos_iff word).mp positive).2
  · rename_i nonnegative
    rw [abs_of_nonneg]
    by_contra! negative
    exact nonnegative ((valueUnits_neg_iff word).mp negative).2

private theorem abs_less (left right : U64) (leftFinite : FiniteWord left) (rightFinite : FiniteWord right) :
    max.binary64.lt (absoluteWord left) (absoluteWord right) =
      ok (decide (magnitudeCode left < magnitudeCode right)) := by
  have finite : FiniteWord (absoluteWord left) ∧ FiniteWord (absoluteWord right) :=
    ⟨absolute_finite leftFinite, absolute_finite rightFinite⟩
  simp only [max.binary64.lt, if_pos finite, absolute_value, abs_lt_iff_code_lt]

/-- Native comparison with zero accepts both zero encodings. -/
theorem eq_zero (word : U64) (finite : FiniteWord word) :
    max.binary64.eq word 0#u64 = ok (decide (magnitudeCode word = 0)) := by
  have bothFinite : FiniteWord word ∧ FiniteWord (0#u64 : U64) := ⟨finite, by decide⟩
  simp only [max.binary64.eq, if_pos bothFinite, show valueUnits 0#u64 = 0 by rfl,
    valueUnits_zero_iff]

theorem ne_zero (word : U64) (finite : FiniteWord word) :
    max.binary64.ne word 0#u64 = ok (decide (magnitudeCode word ≠ 0)) := by
  simp only [max.binary64.ne, eq_zero word finite, bind_tc_ok, decide_not]

private theorem ordered_execution (left right : U64) (leftFinite : FiniteWord left)
    (rightFinite : FiniteWord right) (ordered : |valueUnits right| ≤ |valueUnits left|) :
    (do
      let high ← max.binary64.add left right
      let finite ← max.binary64.is_finite high
      if finite then do
        let difference ← max.binary64.sub left high
        let low ← max.binary64.add difference right
        ok (some (high, low))
      else ok none) = ok (twoSumOrdered left right) := by
  cases highStep : roundedAdd left right with
  | none =>
    have model : twoSumOrdered left right = none := by
      rw [twoSumOrdered, highStep, Option.bind_none]
    rw [model, add_finite left right leftFinite rightFinite, highStep, Option.getD_none, bind_tc_ok]
    have refused (negative : Bool) : max.binary64.is_finite (max.binary64.infinity negative) = ok false := by
      rw [max.binary64.is_finite, decide_eq_false (infinity_nonfinite negative)]
    rw [refused, bind_tc_ok, if_neg Bool.false_ne_true]
  | some high =>
    obtain ⟨difference, low, differenceStep, lowStep, pair⟩ :=
      twoSumOrdered_steps leftFinite rightFinite ordered highStep
    have differenceRounded : roundUnits (valueUnits left + valueUnits (opposite high))
        (isNegative left && isNegative (opposite high)) = some difference := differenceStep
    have differenceFinite := (roundUnits_nearest differenceRounded).finite
    have subRun : max.binary64.sub left high = ok difference :=
      add_some leftFinite ((finite_opposite high).mpr pair.nearest.finite) differenceStep
    have model : twoSumOrdered left right = some (high, low) := by
      rw [twoSumOrdered, highStep, Option.bind_some, differenceStep, Option.bind_some, lowStep, Option.map_some]
    have admitted : max.binary64.is_finite high = ok true := by
      rw [max.binary64.is_finite, decide_eq_true pair.nearest.finite]
    rw [model, add_some leftFinite rightFinite highStep, bind_tc_ok, admitted, bind_tc_ok, if_pos rfl,
      subRun, bind_tc_ok, add_some differenceFinite rightFinite lowStep, bind_tc_ok]

/-- The actual Rust swap and three rounded arithmetic operations agree with the two-word model. -/
theorem two_sum_execution (left right : U64) (leftFinite : FiniteWord left) (rightFinite : FiniteWord right) :
    two_sum left right = ok (twoSum left right) := by
  simp only [two_sum, twoSum, max.binary64.abs, bind_tc_ok, abs_less left right leftFinite rightFinite]
  by_cases order : magnitudeCode left < magnitudeCode right
  · simp only [order, decide_true, if_true, core.mem.swap, bind_tc_ok]
    exact ordered_execution right left rightFinite leftFinite ((abs_lt_iff_code_lt left right).mpr order).le
  · simp only [order, decide_false, Bool.false_eq_true, if_false, bind_tc_ok]
    exact ordered_execution left right leftFinite rightFinite
      (le_of_not_gt (mt (abs_lt_iff_code_lt left right).mp order))

/-- The actual compact path returns the modeled words or makes the same promotion decision. -/
theorem add_compact_execution (high low value : U64) (highFinite : FiniteWord high)
    (lowFinite : FiniteWord low) (valueFinite : FiniteWord value) :
    add_compact high low value = ok (addCompact high low value) := by
  unfold add_compact addCompact
  rw [two_sum_execution high value highFinite valueFinite]
  cases first : twoSum high value with
  | none =>
    simp only [bind_tc_ok, branch, from_residual]
    rfl
  | some pair =>
    obtain ⟨raised, carry⟩ := pair
    have firstExact := twoSum_spec highFinite valueFinite first
    simp only [bind_tc_ok, branch]
    rw [eq_zero low lowFinite]
    by_cases lowZero : magnitudeCode low = 0
    · simp [lowZero]
    · simp only [lowZero, bind_tc_ok, decide_false, Bool.false_eq_true, if_false]
      change (do
        let middle ← two_sum low carry
        let flow ← branch middle
        match flow with
        | .Continue pair =>
          let (lowered, extra) := pair
          let nonzero ← max.binary64.ne extra 0#u64
          if nonzero then ok none else two_sum raised lowered
        | .Break residual => from_residual (U64 × U64) residual) =
        ok ((twoSum low carry).bind fun (lowered, extra) =>
          if magnitudeCode extra ≠ 0 then none else twoSum raised lowered)
      rw [two_sum_execution low carry lowFinite firstExact.lowFinite]
      cases middle : twoSum low carry with
      | none => simp only [bind_tc_ok, branch, from_residual, Option.bind_none]
      | some pair =>
        obtain ⟨lowered, extra⟩ := pair
        have middleExact := twoSum_spec lowFinite firstExact.lowFinite middle
        simp only [bind_tc_ok, branch, Option.bind_some]
        change (do
          let nonzero ← max.binary64.ne extra 0#u64
          if nonzero then ok none else two_sum raised lowered) =
          ok (if magnitudeCode extra ≠ 0 then none else twoSum raised lowered)
        rw [ne_zero extra middleExact.lowFinite]
        by_cases nonzero : magnitudeCode extra ≠ 0
        · simp [nonzero]
        · simp only [nonzero, bind_tc_ok, decide_false, Bool.false_eq_true, if_false]
          exact two_sum_execution raised lowered firstExact.nearest.finite middleExact.nearest.finite

end Max.CompactUpdate

/-- info: 'Max.CompactUpdate.two_sum_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CompactUpdate.two_sum_execution

/-- info: 'Max.CompactUpdate.add_compact_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CompactUpdate.add_compact_execution
