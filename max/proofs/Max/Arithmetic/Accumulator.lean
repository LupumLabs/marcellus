import Max.Generated.AccumulatorSource.Funs
import Max.Arithmetic.CompactUpdate
import Max.Arithmetic.SignedUpdate
import Max.Arithmetic.WideRound

/-! Contents and lifecycle of the native compact and wide exact accumulator. -/

namespace Max.Accumulator

open Aeneas Aeneas.Std Result WP Max.CompactBinary64
open MaxAccumulatorSource
open Max.SignedUpdate (UpdateResult capacity storedValue)
open Max.WideMagnitude (limbValue)
open Max.WideNearest (NearestEven overflowMidpoint signedUnits)
open scoped max.binary64

abbrev NativeResult := core.result.Result Unit error.Error

/-- The integer in a native wide accumulator, in minimum-subnormal units. -/
def wideValue (wide : sum.Wide) : Int :=
  storedValue (alloc.vec.Vec.deref wide.words) wide.negative

private def withWords (words : Slice U64) (negative : Bool) : sum.Wide :=
  { words := alloc.slice.Slice.into_vec words, negative := negative }

/-- Compact states retain every bit of the exact value and have an admitted
rounded high word. Wide states can represent out-of-binary64 subtotals. -/
def Represents (exact : Int) : sum.ExactSum → Prop
  | .Compact high low => Max.FastTwoSum.ExactPair exact high low
  | .Wide wide => wide.words.val.length = 34 ∧ wideValue wide = exact

private theorem wideValue_signed (wide : sum.Wide) :
    wideValue wide = signedUnits (limbValue wide.words.val) wide.negative := rfl

private theorem wideValue_abs (wide : sum.Wide) :
    (wideValue wide).natAbs = limbValue wide.words.val := by
  rw [wideValue_signed]
  cases wide.negative <;> simp [signedUnits]

private theorem zero_limbs (length : Nat) :
    limbValue (List.replicate length (0#u64 : U64)) = 0 := by
  induction length with
  | zero => rfl
  | succ length ih => simp [List.replicate_succ, limbValue, ih]

private theorem zero_word_value : valueUnits (0#u64 : U64) = 0 :=
  (valueUnits_zero_iff _).mpr (by decide)

private theorem zero_pair : Represents 0 (.Compact 0#u64 0#u64) := by
  have rounded : Max.FastTwoSum.roundUnits 0 false = some 0#u64 := by decide
  refine ⟨Max.FastTwoSum.roundUnits_nearest rounded, by decide, by simp [zero_word_value], ?_⟩
  have finite : ¬ overflowMidpoint ≤ (0 : Int).natAbs := by
    intro overflow
    have absent := (Max.FastTwoSum.roundUnits_none_iff (zeroNegative := false)).mpr overflow
    rw [rounded] at absent
    cases absent
  exact Nat.lt_of_not_ge finite

/-- A newly constructed native accumulator starts compact and carries zero. -/
theorem default_execution :
    sum.ExactSum.Insts.CoreDefaultDefault.default = ok (.Compact 0#u64 0#u64) ∧
      Represents 0 (.Compact 0#u64 0#u64) :=
  ⟨rfl, zero_pair⟩

/-- Clear preserves the representation and, for a wide accumulator, the
storage length. The resulting exact value is zero. -/
theorem clear_execution (state : sum.ExactSum) {exact : Int} (valid : Represents exact state) :
    ∃ next, sum.ExactSum.clear state = ok next ∧ Represents 0 next ∧
      (match state, next with
      | .Compact _ _, .Compact _ _ => True
      | .Wide old, .Wide cleared => cleared.words.val.length = old.words.val.length
      | _, _ => False) := by
  cases state with
  | Compact _ _ => exact ⟨_, rfl, zero_pair, trivial⟩
  | Wide wide =>
    let words := alloc.vec.Vec.deref wide.words
    obtain ⟨cleared, ran, clearedSize, clearedValue⟩ := spec_imp_exists
      (core.slice.Slice.fill.spec core.clone.CloneU64 words 0#u64 (by rfl))
    let next := withWords cleared false
    refine ⟨.Wide next, ?_, ?_, clearedSize⟩
    · change (do
        let filled ← core.slice.Slice.fill core.clone.CloneU64 words 0#u64
        ok (sum.Representation.Wide (withWords filled false))) = ok (sum.Representation.Wide next)
      rw [ran]
      rfl
    · have size : wide.words.val.length = 34 := valid.1
      refine ⟨clearedSize.trans size, ?_⟩
      rw [wideValue_signed]
      change signedUnits (limbValue cleared.val) false = 0
      rw [clearedValue, zero_limbs]
      rfl

/-- The reported encoding is finite and nearest-even precisely when the exact
total is strictly below the overflow midpoint in magnitude. -/
def TotalReport (exact : Int) : Option U64 → Prop
  | none => overflowMidpoint ≤ exact.natAbs
  | some word => exact.natAbs < overflowMidpoint ∧ NearestEven exact word

private theorem wide_total (wide : sum.Wide) (size : wide.words.val.length = 34) :
    ∃ out, sum.Wide.total wide = ok out ∧ TotalReport (wideValue wide) out := by
  let words := alloc.vec.Vec.deref wide.words
  obtain ⟨out, ran, _⟩ := spec_imp_exists (Max.WideRound.round_bits_execution words size wide.negative)
  refine ⟨out, ran, ?_⟩
  have range := Max.WideRound.round_bits_none_iff_overflow words size wide.negative
  cases out with
  | none =>
    rw [TotalReport, wideValue_abs]
    exact range.mp ran
  | some word =>
    have below : limbValue wide.words.val < overflowMidpoint := by
      apply Nat.lt_of_not_ge
      intro outOfRange
      have absent := range.mpr outOfRange
      rw [ran] at absent
      cases absent
    rw [TotalReport, wideValue_signed]
    exact ⟨by rw [← wideValue_signed, wideValue_abs]; exact below,
      Max.WideRound.round_bits_nearest_even words size wide.negative word ran⟩

theorem total_execution (state : sum.ExactSum) {exact : Int} (valid : Represents exact state) :
    ∃ out, sum.ExactSum.total state = ok out ∧ TotalReport exact out := by
  cases state with
  | Compact high low =>
    exact ⟨some high, rfl, valid.belowMidpoint, valid.nearest⟩
  | Wide wide =>
    obtain ⟨size, value⟩ := valid
    obtain ⟨out, ran, report⟩ := wide_total wide size
    exact ⟨out, ran, value ▸ report⟩

theorem total_none_iff_overflow (state : sum.ExactSum) {exact : Int} (valid : Represents exact state) :
    sum.ExactSum.total state = ok none ↔ overflowMidpoint ≤ exact.natAbs := by
  obtain ⟨out, ran, report⟩ := total_execution state valid
  rw [ran]
  cases out with
  | none => exact iff_of_true rfl report
  | some word =>
    exact iff_of_false (by simp) (Nat.not_le_of_lt report.1)

private theorem pair_nearest {exact : Int} {high low : U64}
    (valid : Max.FastTwoSum.ExactPair exact high low) : Max.CompactAdmission.RoundedHigh high low := by
  intro candidate finite
  have nearest := valid.nearest.nearest candidate finite
  rw [← valid.decoded] at nearest
  simpa only [add_sub_cancel_left] using nearest

/-- A native magnitude query compares the exact, pre-rounding integer with
the supplied finite nonnegative tolerance. -/
theorem exceeds_execution (state : sum.ExactSum) {exact : Int} (valid : Represents exact state)
    (tolerance : U64) (finite : FiniteWord tolerance) (nonnegative : 0 ≤ valueUnits tolerance) :
    sum.ExactSum.exceeds state tolerance = ok (decide (valueUnits tolerance < |exact|)) := by
  cases state with
  | Compact high low =>
    have compared := Max.CompactAdmission.comparison high low tolerance
      valid.nearest.finite valid.lowFinite finite nonnegative (pair_nearest valid)
    rwa [valid.decoded] at compared
  | Wide wide =>
    obtain ⟨size, value⟩ := valid
    have compare := Max.WideMagnitude.comparison (alloc.vec.Vec.deref wide.words) size tolerance finite
    change MaxWideMagnitudeSource.sum.wide_exceeds wide.words tolerance =
      ok (decide ((valueUnits tolerance).natAbs < limbValue wide.words.val)) at compare
    have order : (valueUnits tolerance).natAbs < limbValue wide.words.val ↔
        valueUnits tolerance < |exact| := by
      rw [← wideValue_abs, value, ← Int.ofNat_lt, ← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs,
        abs_of_nonneg nonnegative]
    simp [sum.ExactSum.exceeds, max.binary64.is_finite, finite, massert, sum.wide_exceeds,
      compare, alloc.vec.Vec.deref, order]

private theorem absoluteWord_value (word : U64) :
    valueUnits (Max.SteadyRow.absoluteWord word) = |valueUnits word| := by
  unfold Max.SteadyRow.absoluteWord
  cases sign : isNegative word
  · have nonnegative : 0 ≤ valueUnits word := by
      by_contra! negative
      have oppositeSign := ((valueUnits_neg_iff word).mp negative).2
      simp [sign] at oppositeSign
    simp [abs_of_nonneg nonnegative]
  · have nonpositive : valueUnits word ≤ 0 := by
      by_contra! positive
      have oppositeSign := ((valueUnits_pos_iff word).mp positive).2
      simp [sign] at oppositeSign
    simp [valueUnits_opposite, abs_of_nonpos nonpositive]

/-- Completing an admitted native row supplies both the rounded word and
the exact magnitude flag required by the all-cell steady scan. -/
theorem produces_row (state : sum.ExactSum) {exact : Int} (valid : Represents exact state)
    {word : U64} (rounded : sum.ExactSum.total state = ok (some word)) :
    ∃ flag, sum.ExactSum.exceeds state (Max.SteadyRow.absoluteWord word) = ok flag ∧
      Max.SteadyRow.ProducedRow exact word flag := by
  obtain ⟨out, ran, report⟩ := total_execution state valid
  have found : out = some word := Result.ok.inj (ran.symm.trans rounded)
  rw [found] at report
  have wordFinite := report.2.finite
  have finite : FiniteWord (Max.SteadyRow.absoluteWord word) := by
    unfold Max.SteadyRow.absoluteWord
    split
    · exact (finite_opposite word).mpr wordFinite
    · exact wordFinite
  have magnitude := absoluteWord_value word
  have compared := exceeds_execution state valid (Max.SteadyRow.absoluteWord word) finite
    (by rw [magnitude]; exact abs_nonneg _)
  rw [magnitude] at compared
  exact ⟨_, compared, wordFinite, report.2.nearest, by simp⟩

private theorem new_refuses : sum.Wide.new false = ok (.Err .Allocation) := by
  rfl

private theorem new_allocates :
    ∃ wide, sum.Wide.new true = ok (.Ok wide) ∧
      wide.words.val.length = 34 ∧ limbValue wide.words.val = 0 ∧ wide.negative = false := by
  obtain ⟨words, resized, contents⟩ := spec_imp_exists
    (alloc.vec.Vec.resize_spec core.clone.CloneU64 (alloc.vec.Vec.new U64) 34#usize 0#u64 rfl)
  have filled : words.val = List.replicate 34 (0#u64 : U64) := by
    simpa [alloc.vec.Vec.new, List.resize] using contents
  refine ⟨{ words, negative := false }, ?_, by simp [filled], by rw [filled, zero_limbs], rfl⟩
  simp [sum.Wide.new, error.zeros, reserveExact, sum.WORD_COUNT.eq_1, resized,
    core.result.Result.Insts.CoreOpsTry.branch]

private theorem wide_add (wide : sum.Wide) (size : wide.words.val.length = 34) (value : U64)
    (finite : FiniteWord value) :
    ∃ status updated, sum.Wide.add wide value = ok (status, updated) ∧
      UpdateResult (wideValue wide + valueUnits value) status (alloc.vec.Vec.deref updated.words)
        updated.negative ∧
      updated.negative = if limbValue wide.words.val < (valueUnits value).natAbs
        then isNegative value else wide.negative := by
  obtain ⟨status, words, negative, ran, outcome, sign⟩ :=
    Max.SignedUpdate.add_value_bits_execution (alloc.vec.Vec.deref wide.words) wide.negative value size finite
  refine ⟨status, withWords words negative, ?_, outcome, sign⟩
  change MaxSignedUpdateSource.sum.add_value_bits wide.words wide.negative value =
    ok (status, words, negative) at ran
  have addValue : sum.add_value wide.words wide.negative value = ok (status, words, negative) := by
    simp [sum.add_value, max.binary64.is_finite, finite, massert, sum.add_value_bits, ran]
  change (do
    let (status, limbs, sign) ← sum.add_value wide.words wide.negative value
    ok (status, withWords limbs sign)) = ok (status, withWords words negative)
  rw [addValue]
  rfl

private theorem zero_test (word : U64) :
    word &&& 9223372036854775807#u64 = 0#u64 ↔ magnitudeCode word = 0 := by
  rw [UScalar.eq_equiv]
  rfl

/-- Range checks apply to physical subtotals. Deferred checks allow a
temporary subtotal beyond binary64 while its integer still fits the limbs. -/
def RangeAdmitted (required : Bool) (exact : Int) : Prop :=
  required = false ∨ exact.natAbs < overflowMidpoint

def rangeResult (required : Bool) (exact : Int) (stage : error.Stage) (index : Usize) :
    NativeResult :=
  if required then
    if exact.natAbs < overflowMidpoint then .Ok () else .Err (.Arithmetic stage index)
  else .Ok ()

/-- The outcome of a native update. A failed promotion preserves the old
compact value, while an already-wide update writes before checking range. -/
inductive AddReport (allocate : Bool) (state : sum.ExactSum) (exact : Int) (value : U64)
    (stage : error.Stage) (index : Usize) (required : Bool) : NativeResult → sum.ExactSum → Prop
  | nonfinite (nonfinite : ¬ FiniteWord value) :
      AddReport allocate state exact value stage index required (.Err (.Arithmetic stage index)) state
  | zero (finite : FiniteWord value) (zero : magnitudeCode value = 0) :
      AddReport allocate state exact value stage index required (.Ok ()) state
  | compact (high low newHigh newLow : U64)
      (original : state = .Compact high low) (finite : FiniteWord value) (nonzero : magnitudeCode value ≠ 0)
      (returned : Max.FastTwoSum.addCompact high low value = some (newHigh, newLow))
      (updated : Represents (exact + valueUnits value) (.Compact newHigh newLow)) :
      AddReport allocate state exact value stage index required (.Ok ()) (.Compact newHigh newLow)
  | allocation (high low : U64) (original : state = .Compact high low)
      (finite : FiniteWord value) (nonzero : magnitudeCode value ≠ 0) (unavailable : allocate = false)
      (fallback : Max.FastTwoSum.addCompact high low value = none) :
      AddReport allocate state exact value stage index required (.Err .Allocation) state
  | promoted (high low : U64) (wide : sum.Wide) (original : state = .Compact high low)
      (finite : FiniteWord value) (nonzero : magnitudeCode value ≠ 0)
      (available : allocate = true) (fallback : Max.FastTwoSum.addCompact high low value = none)
      (admitted : RangeAdmitted required (exact + valueUnits value))
      (updated : Represents (exact + valueUnits value) (.Wide wide)) :
      AddReport allocate state exact value stage index required (.Ok ()) (.Wide wide)
  | refusedPromotion (high low : U64) (original : state = .Compact high low)
      (finite : FiniteWord value) (nonzero : magnitudeCode value ≠ 0) (available : allocate = true)
      (fallback : Max.FastTwoSum.addCompact high low value = none)
      (physical : required = true) (overflow : overflowMidpoint ≤ (exact + valueUnits value).natAbs) :
      AddReport allocate state exact value stage index required (.Err (.Arithmetic stage index)) state
  | wide (old updated : sum.Wide) (original : state = .Wide old)
      (finite : FiniteWord value) (nonzero : magnitudeCode value ≠ 0)
      (represented : Represents (exact + valueUnits value) (.Wide updated)) :
      AddReport allocate state exact value stage index required
        (rangeResult required (exact + valueUnits value) stage index) (.Wide updated)
  | limbOverflow (old updated : sum.Wide) (original : state = .Wide old)
      (finite : FiniteWord value) (nonzero : magnitudeCode value ≠ 0)
      (carried : UpdateResult (exact + valueUnits value) none (alloc.vec.Vec.deref updated.words)
        updated.negative)
      (sign : updated.negative = if limbValue old.words.val < (valueUnits value).natAbs
        then isNegative value else old.negative) :
      AddReport allocate state exact value stage index required (.Err (.Arithmetic stage index)) (.Wide updated)

open core.result.Result.Insts.CoreOpsTry (branch)
open core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible (from_residual)

/-- Nonfinite terms refuse at the original stage and index before touching
the accumulator. -/
theorem add_term_nonfinite (allocate : Bool) (state : sum.ExactSum) {value : U64}
    (nonfinite : ¬ FiniteWord value) (stage : error.Stage) (index : Usize) (required : Bool) :
    sum.ExactSum.add_term allocate state value stage index required =
      ok (.Err (.Arithmetic stage index), state) := by
  simp [sum.ExactSum.add_term, max.binary64.is_finite, nonfinite]

/-- Either zero encoding leaves the original state untouched, even when a
previous wide subtotal is out of range and physical admission is requested. -/
theorem add_term_zero (allocate : Bool) (state : sum.ExactSum) {value : U64}
    (zero : magnitudeCode value = 0) (stage : error.Stage) (index : Usize) (required : Bool) :
    sum.ExactSum.add_term allocate state value stage index required = ok (.Ok (), state) := by
  have finite : FiniteWord value := by
    change magnitudeCode value < 2047 * 2 ^ 52
    rw [zero]
    decide
  simp [sum.ExactSum.add_term, max.binary64.is_finite, finite, lift, zero_test, zero]

/-- Refinement of the captured native transition through both representations.
The only supplied effect is whether its attempted allocation succeeds. -/
theorem add_term_execution (allocate : Bool) (state : sum.ExactSum) {exact : Int}
    (valid : Represents exact state) (value : U64) (stage : error.Stage) (index : Usize) (required : Bool) :
    ∃ result next, sum.ExactSum.add_term allocate state value stage index required = ok (result, next) ∧
      AddReport allocate state exact value stage index required result next := by
  by_cases finite : FiniteWord value
  · by_cases zero : magnitudeCode value = 0
    · refine ⟨.Ok (), state, ?_, .zero finite zero⟩
      exact add_term_zero allocate state zero stage index required
    · cases state with
      | Compact high low =>
        have pair : Max.FastTwoSum.ExactPair exact high low := valid
        have attempted := Max.CompactUpdate.add_compact_execution high low value
          pair.nearest.finite pair.lowFinite finite
        cases compact : Max.FastTwoSum.addCompact high low value with
        | some output =>
          obtain ⟨newHigh, newLow⟩ := output
          have updated := Max.FastTwoSum.addCompact_spec pair.nearest.finite pair.lowFinite finite compact
          rw [pair.decoded] at updated
          refine ⟨.Ok (), .Compact newHigh newLow, ?_, .compact _ _ _ _ rfl finite zero compact updated⟩
          simp [sum.ExactSum.add_term, max.binary64.is_finite, finite, lift, zero_test, zero,
            sum.add_compact, attempted, compact]
        | none =>
          cases allocate with
          | false =>
            refine ⟨.Err .Allocation, .Compact high low, ?_, .allocation _ _ rfl finite zero rfl compact⟩
            simp [sum.ExactSum.add_term, max.binary64.is_finite, finite, lift, zero_test, zero,
              sum.add_compact, attempted, compact, new_refuses, branch, from_residual]
          | true =>
            obtain ⟨fresh, allocated, freshSize, freshZero, _⟩ := new_allocates
            obtain ⟨limbs, sign, replayed, promotedSize, promotedValue⟩ :=
              Max.SignedUpdate.replay_promotion_bits_execution (alloc.vec.Vec.deref fresh.words)
                fresh.negative high low value freshSize freshZero pair.nearest.finite pair.lowFinite finite
            change MaxSignedUpdateSource.sum.replay_promotion_bits fresh.words fresh.negative high low value =
              ok (some (), limbs, sign) at replayed
            let promoted := withWords limbs sign
            rw [pair.decoded] at promotedValue
            have represented : Represents (exact + valueUnits value) (.Wide promoted) :=
              ⟨promotedSize, promotedValue⟩
            have highFinite := pair.nearest.finite
            have lowFinite := pair.lowFinite
            cases required with
            | false =>
              refine ⟨.Ok (), .Wide promoted, ?_,
                .promoted _ _ _ rfl finite zero rfl compact (.inl rfl) represented⟩
              simp [sum.ExactSum.add_term, max.binary64.is_finite, finite, lift, zero_test, zero,
                sum.add_compact, attempted, compact, allocated, branch, highFinite, lowFinite, massert,
                alloc.vec.Vec.deref_mut, sum.replay_promotion_bits, replayed,
                promoted, withWords, alloc.slice.Slice.into_vec]
            | true =>
              obtain ⟨total, rounded, report⟩ := wide_total promoted promotedSize
              change sum.Wide.total { words := limbs, negative := sign } = ok total at rounded
              have equation : wideValue promoted = exact + valueUnits value := promotedValue
              rw [equation] at report
              cases total with
              | none =>
                refine ⟨.Err (.Arithmetic stage index), .Compact high low, ?_,
                  .refusedPromotion _ _ rfl finite zero rfl compact rfl report⟩
                simp [sum.ExactSum.add_term, max.binary64.is_finite, finite, lift, zero_test, zero,
                  sum.add_compact, attempted, compact, allocated, branch, highFinite, lowFinite, massert,
                  alloc.vec.Vec.deref_mut, sum.replay_promotion_bits, replayed, rounded]
              | some word =>
                refine ⟨.Ok (), .Wide promoted, ?_,
                  .promoted _ _ _ rfl finite zero rfl compact (.inr report.1) represented⟩
                simp [sum.ExactSum.add_term, max.binary64.is_finite, finite, lift, zero_test, zero,
                  sum.add_compact, attempted, compact, allocated, branch, highFinite, lowFinite, massert,
                  alloc.vec.Vec.deref_mut, sum.replay_promotion_bits, replayed,
                  promoted, withWords, alloc.slice.Slice.into_vec, rounded]
      | Wide old =>
        obtain ⟨size, stored⟩ := valid
        obtain ⟨status, updated, ran, outcome, sign⟩ := wide_add old size value finite
        rw [stored] at outcome
        cases status with
        | none =>
          refine ⟨.Err (.Arithmetic stage index), .Wide updated, ?_,
            .limbOverflow _ _ rfl finite zero outcome sign⟩
          simp [sum.ExactSum.add_term, max.binary64.is_finite, finite, lift, zero_test, zero, ran]
        | some accepted =>
          cases accepted
          have represented : Represents (exact + valueUnits value) (.Wide updated) :=
            ⟨outcome.length, outcome.value rfl⟩
          refine ⟨rangeResult required (exact + valueUnits value) stage index, .Wide updated,
            ?_, .wide _ _ rfl finite zero represented⟩
          cases required with
          | false =>
            simp [sum.ExactSum.add_term, max.binary64.is_finite, finite, lift, zero_test, zero, ran,
              rangeResult]
          | true =>
            obtain ⟨total, rounded, report⟩ := wide_total updated outcome.length
            have equation : wideValue updated = exact + valueUnits value := represented.2
            rw [equation] at report
            cases total with
            | none =>
              simp [sum.ExactSum.add_term, max.binary64.is_finite, finite, lift, zero_test, zero, ran,
                rangeResult, rounded, Nat.not_lt_of_ge report]
            | some word =>
              simp [sum.ExactSum.add_term, max.binary64.is_finite, finite, lift, zero_test, zero, ran,
                rangeResult, rounded, report.1]
  · refine ⟨.Err (.Arithmetic stage index), state, ?_, .nonfinite finite⟩
    exact add_term_nonfinite allocate state finite stage index required

theorem add_at_execution (allocate : Bool) (state : sum.ExactSum) {exact : Int}
    (valid : Represents exact state) (value : U64) (stage : error.Stage) (index : Usize) :
    ∃ result next, sum.ExactSum.add_at allocate state value stage index = ok (result, next) ∧
      AddReport allocate state exact value stage index true result next :=
  add_term_execution allocate state valid value stage index true

theorem add_execution (allocate : Bool) (state : sum.ExactSum) {exact : Int}
    (valid : Represents exact state) (value : U64) (index : Usize) :
    ∃ result next, sum.ExactSum.add allocate state value index = ok (result, next) ∧
      AddReport allocate state exact value error.Stage.Continuity index true result next :=
  add_at_execution allocate state valid value error.Stage.Continuity index

theorem add_for_total_execution (allocate : Bool) (state : sum.ExactSum) {exact : Int}
    (valid : Represents exact state) (value : U64) (index : Usize) :
    ∃ result next, sum.ExactSum.add_for_total allocate state value index = ok (result, next) ∧
      AddReport allocate state exact value error.Stage.Continuity index false result next :=
  add_term_execution allocate state valid value error.Stage.Continuity index false

/-- Any successful call represents the original exact value plus the input
word, independently of compact success or wide promotion. -/
theorem AddReport.success {allocate : Bool} {state next : sum.ExactSum} {exact : Int} {value : U64}
    {stage : error.Stage} {index : Usize} {required : Bool} {result : NativeResult}
    (valid : Represents exact state) (report : AddReport allocate state exact value stage index required result next)
    (accepted : result = .Ok ()) : Represents (exact + valueUnits value) next := by
  cases report with
  | zero _ zero => simpa only [(valueUnits_zero_iff value).mpr zero, add_zero] using valid
  | compact _ _ _ _ _ _ _ _ updated => exact updated
  | promoted _ _ _ _ _ _ _ _ _ updated => exact updated
  | wide _ _ _ _ _ updated => exact updated
  | nonfinite _ => cases accepted
  | allocation _ _ _ _ _ _ _ => cases accepted
  | refusedPromotion _ _ _ _ _ _ _ _ _ => cases accepted
  | limbOverflow _ _ _ _ _ _ _ => cases accepted

/-- Provided the allocator can supply the scratch buffer if requested, the
deferred native update succeeds for every finite term that fits the limbs. -/
theorem add_for_total_fits (state : sum.ExactSum) {exact : Int} (valid : Represents exact state)
    (value : U64) (finite : FiniteWord value) (index : Usize)
    (fits : (exact + valueUnits value).natAbs < capacity) :
    ∃ next, sum.ExactSum.add_for_total true state value index = ok (.Ok (), next) ∧
      Represents (exact + valueUnits value) next := by
  obtain ⟨result, next, ran, report⟩ := add_for_total_execution true state valid value index
  have accepted : result = .Ok () := by
    cases report with
    | zero _ _ | compact _ _ _ _ _ _ _ _ _ | promoted _ _ _ _ _ _ _ _ _ _ | wide _ _ _ _ _ _ => rfl
    | nonfinite nonfinite => exact (nonfinite finite).elim
    | allocation _ _ _ _ _ unavailable _ => cases unavailable
    | refusedPromotion _ _ _ _ _ _ _ physical _ => cases physical
    | limbOverflow _ _ _ _ _ carried _ =>
      have impossible : (none : Option Unit) = some () := carried.status_eq.trans (if_pos fits)
      cases impossible
  exact ⟨next, accepted ▸ ran, report.success valid accepted⟩

/-- Apply the captured deferred update in order, with the original error
index for each input, and stop if the native operation refuses a term. -/
def deferredSequence (allocate : Bool) (state : sum.ExactSum) :
    List (U64 × Usize) → Result (NativeResult × sum.ExactSum)
  | [] => ok (.Ok (), state)
  | (value, index) :: rest => do
    let (status, next) ← sum.ExactSum.add_for_total allocate state value index
    match status with
    | .Ok () => deferredSequence allocate next rest
    | .Err error => ok (.Err error, next)

/-- A finite sequence whose absolute input budget fits storage can be folded
exactly. The bound includes all prefixes, which may cross the binary64 range. -/
theorem deferred_sequence_execution (state : sum.ExactSum) {exact : Int} (valid : Represents exact state)
    (terms : List (U64 × Usize)) (finite : ∀ term ∈ terms, FiniteWord term.1)
    (budget : exact.natAbs + (terms.map (fun term => (valueUnits term.1).natAbs)).sum < capacity) :
    ∃ next, deferredSequence true state terms = ok (.Ok (), next) ∧
      Represents (exact + (terms.map (fun term => valueUnits term.1)).sum) next := by
  induction terms generalizing state exact with
  | nil => exact ⟨state, rfl, by simpa using valid⟩
  | cons term rest ih =>
    obtain ⟨word, index⟩ := term
    simp only [List.map_cons, List.sum_cons] at budget ⊢
    have prefixBound := Int.natAbs_add_le exact (valueUnits word)
    have restBudget : (exact + valueUnits word).natAbs +
        (rest.map (fun term => (valueUnits term.1).natAbs)).sum < capacity :=
      lt_of_le_of_lt (Nat.add_le_add_right prefixBound _) (by rwa [Nat.add_assoc])
    have fits : (exact + valueUnits word).natAbs < capacity :=
      (Nat.le_add_right _ _).trans_lt restBudget
    have wordFinite := finite (word, index) (by simp)
    obtain ⟨after, added, afterValid⟩ := add_for_total_fits state valid word wordFinite index fits
    obtain ⟨next, ran, represents⟩ := ih after afterValid
      (fun term member => finite term (List.mem_cons_of_mem _ member)) restBudget
    refine ⟨next, ?_, by simpa only [add_assoc] using represents⟩
    simp [deferredSequence, added, ran]

end Max.Accumulator

/-- info: 'Max.Accumulator.default_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Accumulator.default_execution

/-- info: 'Max.Accumulator.clear_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Accumulator.clear_execution

/-- info: 'Max.Accumulator.total_none_iff_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Accumulator.total_none_iff_overflow

/-- info: 'Max.Accumulator.produces_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Accumulator.produces_row

/-- info: 'Max.Accumulator.add_term_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Accumulator.add_term_execution

/-- info: 'Max.Accumulator.add_term_nonfinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Accumulator.add_term_nonfinite

/-- info: 'Max.Accumulator.add_term_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Accumulator.add_term_zero

/-- info: 'Max.Accumulator.add_for_total_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Accumulator.add_for_total_fits

/-- info: 'Max.Accumulator.deferred_sequence_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Accumulator.deferred_sequence_execution
