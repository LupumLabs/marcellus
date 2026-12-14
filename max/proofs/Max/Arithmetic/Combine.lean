import Max.Generated.CombineSource.Funs
import Max.Arithmetic.Accumulator

/-! Exact represented power channels and their one native final rounding. -/

namespace Max.Combine

open Aeneas Aeneas.Std Result ControlFlow WP Max.CompactBinary64
open MaxCombineSource
open Max.SignedUpdate (capacity storedValue)
open Max.WideMagnitude (limbValue)
open Max.WideNearest (NearestEven overflowMidpoint signedUnits)
open sum.ExactSum (combine combine_loop)

set_option exponentiation.threshold 2200

abbrev Channel := sum.ExactSum × Bool
abbrev Limbs := Array U64 34#usize
abbrev NativeResult := core.result.Result U64 error.Error

def powerError : error.Error := .Arithmetic .PowerSum 0#usize

def valid : sum.ExactSum → Prop
  | .Compact high low => FiniteWord high ∧ FiniteWord low
  | .Wide wide => wide.words.val.length = 34

def exactValue : sum.ExactSum → Int
  | .Compact high low => valueUnits high + valueUnits low
  | .Wide wide => storedValue (alloc.vec.Vec.deref wide.words) wide.negative

def applySign (negative : Bool) (value : Int) : Int := if negative then -value else value

/-- Intra-channel order matters for storage capacity: a compact channel adds
its high word before its low word, and a wide channel adds its limbs at once. -/
def signedTerms : Channel → List Int
  | (.Compact high low, negate) => [applySign negate (valueUnits high), applySign negate (valueUnits low)]
  | (.Wide wide, negate) => [applySign negate (exactValue (.Wide wide))]

theorem signedTerms_sum (channel : Channel) :
    (signedTerms channel).sum = applySign channel.2 (exactValue channel.1) := by
  obtain ⟨state, negate⟩ := channel
  cases state <;> cases negate <;> simp [signedTerms, exactValue, applySign, add_comm]

/-- Every integer subtotal fits the limbs, including between two compact words. -/
def Fits (subtotal : Int) : List Int → Prop
  | [] => True
  | term :: terms => (subtotal + term).natAbs < capacity ∧ Fits (subtotal + term) terms

private theorem fits_append (a b : List Int) (subtotal : Int) :
    Fits subtotal (a ++ b) ↔ Fits subtotal a ∧ Fits (subtotal + a.sum) b := by
  induction a generalizing subtotal with
  | nil => simp [Fits]
  | cons head tail ih => simp [Fits, ih, add_assoc, and_assoc]

private def mask (negate : Bool) : U64 := if negate then 9223372036854775808#u64 else 0#u64

private theorem mask_run (negate : Bool) :
    (if negate then 1#u64 <<< 63#i32 else ok 0#u64) = ok (mask negate) := by
  cases negate <;> rfl

private theorem word_mask (word : U64) (negate : Bool) :
    word ^^^ mask negate = if negate then opposite word else word := by
  cases negate
  · simp only [mask, Bool.false_eq_true, if_false]
    apply UScalar.eq_of_val_eq
    change (word.bv ^^^ (0 : BitVec 64)).toNat = word.bv.toNat
    have xorZero : word.bv ^^^ (0 : BitVec 64) = word.bv := by simp
    exact congrArg BitVec.toNat xorZero
  · rfl

private theorem word_mask_finite (word : U64) (negate : Bool) (finite : FiniteWord word) :
    FiniteWord (word ^^^ mask negate) := by
  rw [word_mask]
  cases negate <;> simpa [finite_opposite] using finite

private theorem word_mask_value (word : U64) (negate : Bool) :
    valueUnits (word ^^^ mask negate) = applySign negate (valueUnits word) := by
  rw [word_mask]
  cases negate <;> simp [applySign, valueUnits_opposite]

private theorem storedValue_xor (words : Slice U64) (sign negate : Bool) :
    storedValue words (sign ^^ negate) = applySign negate (storedValue words sign) := by
  change signedUnits (limbValue words.val) (sign ^^ negate) =
    applySign negate (signedUnits (limbValue words.val) sign)
  cases sign <;> cases negate <;> simp [signedUnits, applySign]

private theorem array_size (a : Limbs) : a.to_slice.length = 34 := by
  rw [Array.length_to_slice]
  rfl

private theorem array_from_slice (a : Limbs) (words : Slice U64) (size : words.length = 34) :
    (Array.from_slice a words).to_slice = words := by
  apply Subtype.ext
  rw [Array.val_to_slice, Array.from_slice_val _ _ size]

private theorem index_eq (channels : Slice Channel) (index : Usize) (bound : index.val < channels.length) :
    channels.index_usize index = ok channels.val[index.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem bound]

private abbrev NativeStep := ControlFlow (Limbs × Bool × Usize) NativeResult

private def StepReport (exact : Int) (terms : List Int) (index : Usize) : NativeStep → Prop
  | cont (next, sign, nextIndex) =>
    Fits exact terms ∧ storedValue next.to_slice sign = exact + terms.sum ∧
      nextIndex.val = index.val + 1
  | done result => ¬ Fits exact terms ∧ result = .Err powerError

private theorem step_execution (channels : Slice Channel) (magnitude : Limbs) (negative : Bool)
    (index : Usize) (bound : index.val < channels.length)
    (admitted : valid channels.val[index.val].1) :
    ∃ step, combine_loop.body channels magnitude negative index = ok step ∧
      StepReport (storedValue magnitude.to_slice negative)
        (signedTerms channels.val[index.val]) index step := by
  let exact := storedValue magnitude.to_slice negative
  have addBound : index.val + (1#usize : Usize).val ≤ Usize.max := by
    have lengthBound : channels.length ≤ Usize.max := channels.length_ineq
    change index.val + 1 ≤ Usize.max
    omega
  obtain ⟨nextIndex, addIndex, nextIndexVal⟩ := spec_imp_exists (Usize.add_spec addBound)
  cases atIndex : channels.val[index.val] with
  | mk state negate =>
    rw [atIndex] at admitted
    cases state with
    | Compact high low =>
      let highValue := applySign negate (valueUnits high)
      let lowValue := applySign negate (valueUnits low)
      obtain ⟨hs, hwords, hsign, hrun, hresult, _⟩ := Max.SignedUpdate.add_value_bits_execution
        magnitude.to_slice negative (high ^^^ mask negate) (array_size magnitude)
        (word_mask_finite high negate admitted.1)
      rw [word_mask_value] at hresult
      have hExact : Max.SignedUpdate.UpdateResult (exact + highValue) hs hwords hsign := hresult
      let harray := Array.from_slice magnitude hwords
      have hslice : (Array.from_slice magnitude hwords).to_slice = hwords :=
        array_from_slice magnitude hwords hresult.length
      by_cases highFits : (exact + highValue).natAbs < capacity
      · have hsuccess : hs = some () := hExact.status_eq.trans (if_pos highFits)
        obtain ⟨ls, lwords, lsign, lrun, lresult, _⟩ := Max.SignedUpdate.add_value_bits_execution
          hwords hsign (low ^^^ mask negate) hresult.length (word_mask_finite low negate admitted.2)
        rw [word_mask_value, hExact.value hsuccess] at lresult
        have lExact : Max.SignedUpdate.UpdateResult (exact + highValue + lowValue) ls lwords lsign := lresult
        by_cases lowFits : (exact + highValue + lowValue).natAbs < capacity
        · have lsuccess : ls = some () := lExact.status_eq.trans (if_pos lowFits)
          let out := Array.from_slice harray lwords
          refine ⟨cont (out, lsign, nextIndex), ?_, ?_⟩
          · simp only [combine_loop.body, UScalar.lt_equiv, Slice.len_val, bound, if_true,
              index_eq channels index bound, atIndex, bind_tc_ok]
            simp [mask_run, lift, Array.to_slice_mut, sum.add_value_bits, hrun, hsuccess,
              core.option.Option.is_some, hslice, lrun, lsuccess, addIndex, out, harray]
          · exact ⟨⟨highFits, lowFits, trivial⟩, by
              rw [array_from_slice harray lwords lresult.length, lExact.value lsuccess]
              simp [signedTerms, exact, highValue, lowValue, add_assoc], nextIndexVal⟩
        · have lfail : ls = none := lExact.status_eq.trans (if_neg lowFits)
          refine ⟨done (.Err powerError), ?_, ?_⟩
          · simp only [combine_loop.body, UScalar.lt_equiv, Slice.len_val, bound, if_true,
              index_eq channels index bound, atIndex, bind_tc_ok]
            simp [mask_run, lift, Array.to_slice_mut, sum.add_value_bits, hrun, hsuccess,
              core.option.Option.is_some, hslice, lrun, lfail, powerError]
          · exact ⟨fun fits => lowFits fits.2.1, rfl⟩
      · have hfail : hs = none := hExact.status_eq.trans (if_neg highFits)
        refine ⟨done (.Err powerError), ?_, ?_⟩
        · simp only [combine_loop.body, UScalar.lt_equiv, Slice.len_val, bound, if_true,
            index_eq channels index bound, atIndex, bind_tc_ok]
          simp [mask_run, lift, Array.to_slice_mut, sum.add_value_bits, hrun, hfail,
            core.option.Option.is_some, powerError]
        · exact ⟨fun fits => highFits fits.1, rfl⟩
    | Wide wide =>
      let rhs := alloc.vec.Vec.deref wide.words
      let term := applySign negate (storedValue rhs wide.negative)
      obtain ⟨status, words, sign, ran, updated, _⟩ := Max.SignedUpdate.add_signed_words_execution
        magnitude.to_slice negative (alloc.vec.Vec.deref wide.words)
          (wide.negative ^^ negate) (array_size magnitude) admitted
      rw [storedValue_xor] at updated
      have result : Max.SignedUpdate.UpdateResult (exact + term) status words sign := updated
      by_cases fits : (exact + term).natAbs < capacity
      · have accepted : status = some () := result.status_eq.trans (if_pos fits)
        let out := Array.from_slice magnitude words
        refine ⟨cont (out, sign, nextIndex), ?_, ?_⟩
        · simp only [combine_loop.body, UScalar.lt_equiv, Slice.len_val, bound, if_true,
            index_eq channels index bound, atIndex, bind_tc_ok]
          simp [lift, Array.to_slice_mut, sum.add_signed_words, ran, accepted,
            core.option.Option.is_some, addIndex, out]
        · exact ⟨⟨fits, trivial⟩, by
            rw [array_from_slice magnitude words result.length, result.value accepted]
            simp [signedTerms, exactValue, exact, term, rhs], nextIndexVal⟩
      · have refusal : status = none := result.status_eq.trans (if_neg fits)
        refine ⟨done (.Err powerError), ?_, ?_⟩
        · simp only [combine_loop.body, UScalar.lt_equiv, Slice.len_val, bound, if_true,
            index_eq channels index bound, atIndex, bind_tc_ok]
          simp [lift, Array.to_slice_mut, sum.add_signed_words, ran, refusal, core.option.Option.is_some, powerError]
        · exact ⟨fun fit => fits fit.1, rfl⟩

/-- Once the fold finishes, its only arithmetic failure is at the
nearest-even overflow midpoint. Exact cancellation emits positive zero. -/
def RoundReport (exact : Int) : NativeResult → Prop
  | .Ok word =>
    exact.natAbs < overflowMidpoint ∧ NearestEven exact word ∧
      (exact = 0 → word = 0#u64)
  | .Err error => error = powerError ∧ overflowMidpoint ≤ exact.natAbs

/-- A carry out of the scratch stops the fold. When every update fits, the
rounding report concerns the sum of the full input. -/
def CombineReport (subtotal : Int) (terms : List Int) (result : NativeResult) : Prop :=
  (Fits subtotal terms → RoundReport (subtotal + terms.sum) result) ∧
    (¬ Fits subtotal terms → result = .Err powerError)

private theorem storedAbs (words : Slice U64) (negative : Bool) :
    (storedValue words negative).natAbs = limbValue words.val := by
  change (signedUnits (limbValue words.val) negative).natAbs = limbValue words.val
  cases negative <;> simp [signedUnits]

private theorem final_round (words : Slice U64) (negative : Bool) (size : words.length = 34) :
    ∃ bits, sum.round_bits words negative = ok bits ∧
      RoundReport (storedValue words negative) (match bits with
        | some word => .Ok word
        | none => .Err powerError) := by
  obtain ⟨out, ran, _⟩ := spec_imp_exists (Max.WideRound.round_bits_execution words size negative)
  have overflow := Max.WideRound.round_bits_none_iff_overflow words size negative
  refine ⟨out, ran, ?_⟩
  cases out with
  | none =>
    exact ⟨rfl, by rw [storedAbs]; exact overflow.mp ran⟩
  | some word =>
    refine ⟨?_, Max.WideRound.round_bits_nearest_even words size negative word ran, ?_⟩
    · rw [storedAbs]
      apply Nat.lt_of_not_ge
      intro tooLarge
      have absent := overflow.mpr tooLarge
      rw [ran] at absent
      cases absent
    · intro zero
      have magnitudeZero : limbValue words.val = 0 := by
        rw [← storedAbs words negative, zero]
        rfl
      have roundZero := Max.WideRound.round_bits_zero words negative magnitudeZero
      rw [ran] at roundZero
      cases roundZero
      rfl

private theorem loop_execution (channels : Slice Channel)
    (allValid : ∀ channel ∈ channels.val, valid channel.1)
    (magnitude : Limbs) (negative : Bool) (index : Usize) :
    ∃ result, combine_loop channels magnitude negative index = ok result ∧
      CombineReport (storedValue magnitude.to_slice negative)
        ((channels.val.drop index.val).flatMap signedTerms) result := by
  let exact := storedValue magnitude.to_slice negative
  by_cases bound : index.val < channels.length
  · let current := channels.val[index.val]
    let terms := signedTerms current
    let rest := (channels.val.drop (index.val + 1)).flatMap signedTerms
    have entryValid : valid current.1 := allValid current (List.getElem_mem ..)
    have splitTerms : (channels.val.drop index.val).flatMap signedTerms = terms ++ rest := by
      rw [List.drop_eq_getElem_cons bound]
      rfl
    obtain ⟨step, ran, report⟩ := step_execution channels magnitude negative index bound entryValid
    rw [splitTerms]
    cases step with
    | done result =>
      obtain ⟨refusal, error⟩ : ¬ Fits exact terms ∧ result = .Err powerError := report
      refine ⟨result, ?_, ?_, fun _ => error⟩
      · change loop _ (magnitude, negative, index) = _
        rw [loop.eq_1]
        dsimp only
        rw [ran]
      · intro fits
        exact (refusal ((fits_append terms rest exact).mp fits).1).elim
    | cont next =>
      obtain ⟨words, sign, nextIndex⟩ := next
      obtain ⟨fits, value, increment⟩ : Fits exact terms ∧
          storedValue words.to_slice sign = exact + terms.sum ∧ nextIndex.val = index.val + 1 := report
      obtain ⟨result, execution, tailReport⟩ := loop_execution channels allValid words sign nextIndex
      rw [value, increment] at tailReport
      refine ⟨result, ?_, ?_, ?_⟩
      · change loop _ (magnitude, negative, index) = _
        rw [loop.eq_1]
        dsimp only
        rw [ran]
        exact execution
      · intro allFit
        have restFits := ((fits_append terms rest exact).mp allFit).2
        simpa only [List.sum_append, add_assoc] using tailReport.1 restFits
      · intro refusal
        exact tailReport.2 (fun restFits => refusal ((fits_append terms rest exact).mpr ⟨fits, restFits⟩))
  · obtain ⟨bits, ran, report⟩ := final_round magnitude.to_slice negative (array_size magnitude)
    let result : NativeResult := match bits with
      | some word => .Ok word
      | none => .Err powerError
    have dropped : channels.val.drop index.val = [] := List.drop_eq_nil_of_le (Nat.le_of_not_gt bound)
    refine ⟨result, ?_, ?_⟩
    · change loop _ (magnitude, negative, index) = _
      rw [loop.eq_1]
      cases bits <;> simp [combine_loop.body, UScalar.lt_equiv, bound, lift, ran, result, powerError]
    · rw [dropped]
      refine ⟨?_, fun none => (none trivial).elim⟩
      intro _
      change RoundReport (storedValue magnitude.to_slice negative + 0) result
      rw [add_zero]
      cases bits <;> simpa [result] using report
termination_by channels.length - index.val
decreasing_by omega

private theorem zero_limbs (length : Nat) :
    limbValue (List.replicate length (0#u64 : U64)) = 0 := by
  induction length with
  | zero => rfl
  | succ length ih => simp [List.replicate_succ, limbValue, ih]

/-- The extracted Rust method uses the supplied channel order, with a single
rounding after the complete fold. The report accounts for all errors. -/
theorem combine_execution (channels : Slice Channel)
    (allValid : ∀ channel ∈ channels.val, valid channel.1) :
    ∃ result, combine channels = ok result ∧ CombineReport 0 (channels.val.flatMap signedTerms) result := by
  let zero := Array.repeat 34#usize (0#u64 : U64)
  obtain ⟨result, ran, report⟩ := loop_execution channels allValid zero false 0#usize
  have empty : storedValue zero.to_slice false = 0 := by
    change signedUnits (limbValue zero.to_slice.val) false = 0
    rw [Array.val_to_slice, Array.repeat_val, zero_limbs]
    rfl
  have indexZero : (0#usize : Usize).val = 0 := rfl
  exact ⟨result, ran, by simpa only [empty, indexZero, List.drop_zero] using report⟩

/-- A well-formed, individually finite power channel may still carry low bits
past the public rounded value. -/
def Admitted (state : sum.ExactSum) : Prop :=
  valid state ∧ (exactValue state).natAbs < overflowMidpoint

/-- Both source captures read the same native accumulator representation. -/
def fromAccumulator : MaxAccumulatorSource.sum.ExactSum → sum.ExactSum
  | .Compact high low => .Compact high low
  | .Wide wide => .Wide ⟨wide.words, wide.negative⟩

theorem fromAccumulator_represents (state : MaxAccumulatorSource.sum.ExactSum) {exact : Int}
    (represented : Max.Accumulator.Represents exact state) :
    valid (fromAccumulator state) ∧ exactValue (fromAccumulator state) = exact := by
  cases state with
  | Compact high low =>
    exact ⟨⟨represented.nearest.finite, represented.lowFinite⟩, represented.decoded⟩
  | Wide wide => exact represented

/-- Evaluation has already obtained a finite total for each of its three
channels. The same check suffices for the inputs supplied to the fold. -/
theorem of_finite_total (state : MaxAccumulatorSource.sum.ExactSum) {exact : Int}
    (represented : Max.Accumulator.Represents exact state) {word : U64}
    (rounded : MaxAccumulatorSource.sum.ExactSum.total state = ok (some word)) :
    Admitted (fromAccumulator state) := by
  have ⟨validState, value⟩ := fromAccumulator_represents state represented
  refine ⟨validState, ?_⟩
  rw [value]
  obtain ⟨out, ran, report⟩ := Max.Accumulator.total_execution state represented
  rw [rounded] at ran
  cases ran
  exact report.1

/-- The production power channels start at zero, which admits a finite total. -/
theorem default_admitted :
    Admitted (fromAccumulator (MaxAccumulatorSource.sum.Representation.Compact 0#u64 0#u64)) :=
  of_finite_total _ Max.Accumulator.default_execution.2 rfl

/-- The power-channel producer uses physical admission for every term.
Successful updates preserve the exact representation and its finite range. -/
theorem of_successful_power_update (allocate : Bool) (state next : MaxAccumulatorSource.sum.ExactSum)
    {exact : Int} (represented : Max.Accumulator.Represents exact state)
    (previous : exact.natAbs < overflowMidpoint) (word : U64) (index : Usize)
    (ran : MaxAccumulatorSource.sum.ExactSum.add_at allocate state word .PowerSum index =
      ok (.Ok (), next)) :
    Max.Accumulator.Represents (exact + valueUnits word) next ∧ Admitted (fromAccumulator next) := by
  obtain ⟨status, output, executed, report⟩ :=
    Max.Accumulator.add_at_execution allocate state represented word .PowerSum index
  rw [ran] at executed
  have equal := Result.ok.inj executed
  have accepted : status = .Ok () := (congrArg Prod.fst equal).symm
  have same : output = next := (congrArg Prod.snd equal).symm
  subst output
  have outputRep := report.success represented accepted
  refine ⟨outputRep, ?_⟩
  obtain ⟨outputValid, outputValue⟩ := fromAccumulator_represents _ outputRep
  refine ⟨outputValid, ?_⟩
  rw [outputValue]
  cases report with
  | zero _ zero =>
    simpa [(valueUnits_zero_iff _).mpr zero] using previous
  | compact _ _ _ _ _ _ _ _ updated => exact updated.belowMidpoint
  | promoted _ _ _ _ _ _ _ _ admitted _ => simpa [Max.Accumulator.RangeAdmitted] using admitted
  | wide _ _ _ _ _ _ =>
    by_contra! overflow
    simp [Max.Accumulator.rangeResult, Nat.not_lt_of_ge overflow] at accepted
  | nonfinite _ => cases accepted
  | allocation _ _ _ _ _ _ => cases accepted
  | refusedPromotion _ _ _ _ _ _ _ _ => cases accepted
  | limbOverflow _ _ _ _ _ _ => cases accepted

private theorem absolute_sign (negative : Bool) (value : Int) :
    (applySign negative value).natAbs = value.natAbs := by
  cases negative <;> simp [applySign]

private theorem word_bound (word : U64) (finite : FiniteWord word) :
    (valueUnits word).natAbs < 2 ^ 2098 := by
  let largest := 0x7fefffffffffffff#u64
  have codeBound : magnitudeCode word ≤ magnitudeCode largest := by
    have code : magnitudeCode largest + 1 = 2047 * 2 ^ 52 := by decide
    change magnitudeCode word < 2047 * 2 ^ 52 at finite
    omega
  have valueBound : |valueUnits word| ≤ |valueUnits largest| := by
    obtain lt | eq := lt_or_eq_of_le codeBound
    · exact ((abs_lt_iff_code_lt word largest).mpr lt).le
    · exact ((abs_eq_iff_code_eq word largest).mpr eq).le
  have natBound : (valueUnits word).natAbs ≤ (valueUnits largest).natAbs := by
    have castBound : ((valueUnits word).natAbs : Int) ≤ ((valueUnits largest).natAbs : Int) := by
      simpa only [Int.natCast_natAbs] using valueBound
    exact_mod_cast castBound
  exact natBound.trans_lt (by decide)

private theorem midpoint_bound : overflowMidpoint ≤ 2 ^ 2098 := by decide

private theorem channel_budget (channel : Channel) (admitted : Admitted channel.1) :
    ((signedTerms channel).map Int.natAbs).sum ≤ 2 ^ 2099 := by
  obtain ⟨state, negate⟩ := channel
  cases state with
  | Compact high low =>
    have highBound := word_bound high admitted.1.1
    have lowBound := word_bound low admitted.1.2
    simp only [signedTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      absolute_sign]
    rw [show (2 : Nat) ^ 2099 = 2 ^ 2098 + 2 ^ 2098 by decide]
    exact (Nat.add_lt_add highBound lowBound).le
  | Wide wide =>
    simp only [signedTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      absolute_sign]
    exact admitted.2.le.trans (midpoint_bound.trans (by decide))

private theorem total_budget (channels : List Channel)
    (admitted : ∀ channel ∈ channels, Admitted channel.1) :
    ((channels.flatMap signedTerms).map Int.natAbs).sum ≤ channels.length * 2 ^ 2099 := by
  induction channels with
  | nil => simp
  | cons channel channels ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    exact (Nat.add_le_add (channel_budget channel (admitted channel (by simp)))
      (ih (fun ch member => admitted ch (List.mem_cons_of_mem _ member)))).trans_eq (add_comm ..)

private theorem fits_of_budget (subtotal : Int) (terms : List Int)
    (budget : subtotal.natAbs + (terms.map Int.natAbs).sum < capacity) : Fits subtotal terms := by
  induction terms generalizing subtotal with
  | nil => trivial
  | cons term terms ih =>
    simp only [List.map_cons, List.sum_cons, ← add_assoc] at budget
    have restBudget := (Nat.add_le_add_right (Int.natAbs_add_le subtotal term) _).trans_lt budget
    exact ⟨(Nat.le_add_right ..).trans_lt restBudget, ih _ restBudget⟩

/-- Four individually finite channels can use at most eight finite word
magnitudes or their wide equivalents. This bounds all transient prefixes,
including those beyond binary64 range. -/
theorem admitted_channels_fit (channels : List Channel) (size : channels.length ≤ 4)
    (admitted : ∀ channel ∈ channels, Admitted channel.1) :
    Fits 0 (channels.flatMap signedTerms) := by
  apply fits_of_budget
  simp only [Int.natAbs_zero, zero_add]
  exact (total_budget channels admitted).trans_lt
    ((Nat.mul_le_mul_right _ size).trans_lt (by decide))

theorem signed_terms_sum (channels : List Channel) :
    (channels.flatMap signedTerms).sum =
      (channels.map (fun c => applySign c.2 (exactValue c.1))).sum := by
  induction channels with
  | nil => rfl
  | cons c channels ih => simp [List.flatMap_cons, List.sum_append, signedTerms_sum, ih]

/-- In the real three- and four-channel calls, a limb carry is impossible.
Their result is the one rounding of the signed represented channel totals. -/
theorem admitted_execution (channels : Slice Channel) (size : channels.length ≤ 4)
    (admitted : ∀ channel ∈ channels.val, Admitted channel.1) :
    ∃ result, combine channels = ok result ∧
      RoundReport (channels.val.map (fun c => applySign c.2 (exactValue c.1))).sum result := by
  obtain ⟨result, ran, report⟩ := combine_execution channels (fun c member => (admitted c member).1)
  refine ⟨result, ran, ?_⟩
  simpa only [zero_add, signed_terms_sum] using report.1 (admitted_channels_fit channels.val size admitted)

private theorem four_fits_index : 4 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h
  · rw [h, U32.max_eq]
    decide
  · rw [h, U64.max_eq]
    decide

/-- Signs and order of the balance in `Circuit::evaluate_with_sums`. -/
theorem circuit_balance (electrical mechanical ohmic : sum.ExactSum)
    (e : Admitted electrical) (m : Admitted mechanical) (o : Admitted ohmic) :
    ∃ result, combine ⟨[(electrical, false), (mechanical, true), (ohmic, true)], by change 3 ≤ Usize.max; exact (by decide : 3 ≤ 4).trans four_fits_index⟩ =
      ok result ∧ RoundReport (exactValue electrical - exactValue mechanical - exactValue ohmic) result := by
  let channels : Slice Channel := ⟨[(electrical, false), (mechanical, true), (ohmic, true)], by change 3 ≤ Usize.max; exact (by decide : 3 ≤ 4).trans four_fits_index⟩
  have admitted : ∀ c ∈ channels.val, Admitted c.1 := by
    intro c member
    simp [channels] at member
    rcases member with rfl | rfl | rfl <;> assumption
  obtain ⟨result, ran, report⟩ := admitted_execution channels (by simp [channels]) admitted
  exact ⟨result, ran, by simpa [channels, applySign, sub_eq_add_neg, add_assoc] using report⟩

/-- Signs and order of the balance in the solver's `account_trial`. -/
theorem trial_balance (electrode boundary residual faceElectrical : sum.ExactSum)
    (e : Admitted electrode) (b : Admitted boundary) (r : Admitted residual)
    (f : Admitted faceElectrical) :
    ∃ result, combine ⟨[(electrode, false), (boundary, false), (residual, true), (faceElectrical, true)],
      by change 4 ≤ Usize.max; exact four_fits_index⟩ = ok result ∧ RoundReport
      (exactValue electrode + exactValue boundary - exactValue residual - exactValue faceElectrical) result := by
  let channels : Slice Channel := ⟨[(electrode, false), (boundary, false), (residual, true),
    (faceElectrical, true)], by change 4 ≤ Usize.max; exact four_fits_index⟩
  have admitted : ∀ c ∈ channels.val, Admitted c.1 := by
    intro c member
    simp [channels] at member
    rcases member with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨result, ran, report⟩ := admitted_execution channels (by simp [channels]) admitted
  exact ⟨result, ran, by simpa [channels, applySign, sub_eq_add_neg, add_assoc] using report⟩

/-- A valid native fold can fail only at a capacity-crossing prefix or at
the final binary64 range check. Both are reported at PowerSum index zero. -/
theorem failure_iff (channels : Slice Channel)
    (allValid : ∀ channel ∈ channels.val, valid channel.1) :
    combine channels = ok (.Err powerError) ↔
      ¬ Fits 0 (channels.val.flatMap signedTerms) ∨
        overflowMidpoint ≤ ((channels.val.flatMap signedTerms).sum).natAbs := by
  obtain ⟨result, ran, report⟩ := combine_execution channels allValid
  rw [ran]
  by_cases fits : Fits 0 (channels.val.flatMap signedTerms)
  · have rounding := report.1 fits
    rw [zero_add] at rounding
    cases result with
    | Ok word =>
      exact iff_of_false (by simp) (fun refused => refused.elim (fun h => h fits)
        (Nat.not_le_of_lt rounding.1))
    | Err error =>
      obtain ⟨rfl, overflow⟩ := rounding
      simp [overflow]
  · rw [report.2 fits]
    simp [fits]

private theorem nearest_one {word : U64} (nearest : NearestEven 1 word) : word = 1#u64 := by
  have one : valueUnits 1#u64 = 1 := by decide
  have distance := nearest.nearest 1#u64 (by unfold FiniteWord; decide)
  rw [one, sub_self, abs_zero, abs_le] at distance
  have decoded : valueUnits word = 1 := by omega
  have sign : isNegative word = false := (valueUnits_pos_iff word).mp (by omega) |>.2
  have small : word.val < 2 ^ 63 := by
    rw [isNegative, BitVec.msb_eq_decide] at sign
    exact Nat.lt_of_not_ge (of_decide_eq_false sign)
  have code := (abs_eq_iff_code_eq word 1#u64).mp (by rw [decoded, one])
  rw [magnitudeCode_eq, Nat.mod_eq_of_lt small] at code
  exact UScalar.eq_of_val_eq code

private def highWord : U64 := 0xffefffffffffffff#u64
private def lowWord : U64 := 0xfc80000000000000#u64
private def c : Int := valueUnits highWord + valueUnits lowWord
private def compact : sum.ExactSum := .Compact highWord lowWord

/-- The mixed fixture has C = -MAX - 2^969 and W = C - 2^-1074.
The real trial sign order cancels C + C - W - C to one subnormal. -/
theorem mixed_balance_cancels_an_unrepresentable_prefix_to_one_subnormal :
    ∃ wide : sum.Wide, wide.negative = true ∧ exactValue (.Wide wide) = c - 1 ∧
      combine ⟨[(compact, false), (compact, false)],
        by change 2 ≤ Usize.max; exact (by decide : 2 ≤ 4).trans four_fits_index⟩ = ok (.Err powerError) ∧
      combine ⟨[(compact, false), (compact, false), (.Wide wide, true), (compact, true)],
        by change 4 ≤ Usize.max; exact four_fits_index⟩ = ok (.Ok 1#u64) := by
  let empty := (Array.repeat 34#usize (0#u64 : U64)).to_slice
  have emptyValue : limbValue empty.val = 0 := by
    change limbValue (Array.repeat 34#usize (0#u64 : U64)).to_slice.val = 0
    rw [Array.val_to_slice, Array.repeat_val, zero_limbs]
  have highFinite : FiniteWord highWord := by unfold FiniteWord; decide
  have lowFinite : FiniteWord lowWord := by unfold FiniteWord; decide
  let negativeTiny := 0x8000000000000001#u64
  obtain ⟨words, sign, _, size, value⟩ := Max.SignedUpdate.replay_promotion_bits_execution
    empty false highWord lowWord negativeTiny (array_size _) emptyValue highFinite lowFinite (by unfold FiniteWord; decide)
  let wide : sum.Wide := ⟨alloc.slice.Slice.into_vec words, sign⟩
  have wideValue : exactValue (.Wide wide) = c - 1 := by
    change storedValue words sign = c - 1
    have one : valueUnits negativeTiny = -1 := by decide
    simpa only [c, one, sub_eq_add_neg] using value
  have signTrue : wide.negative = true := by
    have strictlyNegative : c - 1 < 0 := by decide
    change sign = true
    by_cases positive : sign = false
    · have nonnegative : 0 ≤ (exactValue (.Wide wide)) := by
        change 0 ≤ signedUnits (limbValue words.val) sign
        simp [signedUnits, positive]
      rw [wideValue] at nonnegative
      omega
    · exact Bool.eq_true_of_not_eq_false positive
  have compactAdmitted : Admitted compact := ⟨⟨highFinite, lowFinite⟩, by change c.natAbs < _; decide⟩
  have wideAdmitted : Admitted (.Wide wide) := ⟨size, by rw [wideValue]; decide⟩
  refine ⟨wide, signTrue, wideValue, ?_, ?_⟩
  · let firstTwo : Slice Channel := ⟨[(compact, false), (compact, false)],
        by change 2 ≤ Usize.max; exact (by decide : 2 ≤ 4).trans four_fits_index⟩
    have accepted : ∀ channel ∈ firstTwo.val, Admitted channel.1 := by
      intro channel member
      simp [firstTwo] at member
      subst channel
      exact compactAdmitted
    obtain ⟨result, ran, report⟩ := admitted_execution firstTwo (by simp [firstTwo]) accepted
    have tooLarge : overflowMidpoint ≤ (c + c).natAbs := by decide
    have exactReport : RoundReport (c + c) result := by
      simpa [firstTwo, compact, c, exactValue, applySign] using report
    cases result with
    | Err error =>
      rw [exactReport.1] at ran
      exact ran
    | Ok word => exact (Nat.not_le_of_lt exactReport.1 tooLarge).elim
  · obtain ⟨result, ran, report⟩ :=
      trial_balance compact compact (.Wide wide) compact compactAdmitted compactAdmitted wideAdmitted compactAdmitted
    change RoundReport (c + c - exactValue (.Wide wide) - c) result at report
    rw [wideValue, show c + c - (c - 1) - c = 1 by omega] at report
    cases result with
    | Err error =>
      have outside : ¬ overflowMidpoint ≤ (1 : Int).natAbs := by decide
      exact (outside report.2).elim
    | Ok word =>
      rw [nearest_one report.2.1] at ran
      exact ran

end Max.Combine

/-- info: 'Max.Combine.combine_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Combine.combine_execution
/-- info: 'Max.Combine.of_successful_power_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Combine.of_successful_power_update
/-- info: 'Max.Combine.admitted_channels_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Combine.admitted_channels_fit
/-- info: 'Max.Combine.circuit_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Combine.circuit_balance
/-- info: 'Max.Combine.trial_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Combine.trial_balance
/-- info: 'Max.Combine.failure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Combine.failure_iff
/-- info: 'Max.Combine.mixed_balance_cancels_an_unrepresentable_prefix_to_one_subnormal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Max.Combine.mixed_balance_cancels_an_unrepresentable_prefix_to_one_subnormal
