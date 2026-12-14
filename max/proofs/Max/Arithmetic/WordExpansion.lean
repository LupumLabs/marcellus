import Max.Generated.WordExpansionSource.IteratorNext
import Max.Arithmetic.SignedUpdate
import Max.Arithmetic.WideRound

/-! Exact decoding and termination of the captured `ExactSum::words` iterator. -/

namespace Max.WordExpansion

open Aeneas Aeneas.Std Result WP Max.CompactBinary64 Max.WideNearest
open Max.SignedUpdate (capacity storedValue add_value_bits_execution)
open Max.WideMagnitude (limbValue)
open Max.WideRound (round_bits_execution round_bits_nearest_even round_bits_none_iff_overflow round_bits_zero)
open MaxWordExpansionSource.sum (ExactSum Representation Wide WordExpansion)

set_option exponentiation.threshold 2200

private abbrev Limbs := Std.Array U64 34#usize

private theorem array_size (a : Limbs) : a.to_slice.length = 34 := by rw [Array.length_to_slice]; rfl

private theorem array_from_slice (a : Limbs) (words : Slice U64) (size : words.length = 34) :
    (Array.from_slice a words).to_slice = words := by
  apply Subtype.ext
  rw [Array.val_to_slice, Array.from_slice_val _ _ size]

private theorem compact_test (word : U64) :
    (word &&& WordExpansion.next_bits.MAGNITUDE != 0#u64) = decide (magnitudeCode word ≠ 0) := by
  have code : (word &&& WordExpansion.next_bits.MAGNITUDE).val = magnitudeCode word := by
    unfold WordExpansion.next_bits.MAGNITUDE magnitudeCode
    rfl
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, decide_eq_true_eq]
  rw [← code]
  change (word &&& WordExpansion.next_bits.MAGNITUDE) ≠ 0#u64 ↔
    (word &&& WordExpansion.next_bits.MAGNITUDE).val ≠ (0#u64 : U64).val
  exact not_congr ⟨UScalar.val_eq_of_eq, UScalar.eq_of_val_eq⟩

theorem compact_next (high low : U64) :
    WordExpansion.next_bits (.Compact high low) =
      if magnitudeCode high ≠ 0 then ok (some high, .Compact 0#u64 low)
      else if magnitudeCode low ≠ 0 then ok (some low, .Compact high 0#u64)
      else ok (none, .Compact high low) := by
  simp only [WordExpansion.next_bits, lift, bind_tc_ok, compact_test, decide_eq_true_eq]

private theorem stored_abs (words : Slice U64) (negative : Bool) :
    (storedValue words negative).natAbs = limbValue words.val := by
  change (signedUnits (limbValue words.val) negative).natAbs = _
  cases negative <;> simp [signedUnits]

set_option maxRecDepth 4096 in
private theorem midpoint_bound : overflowMidpoint ≤ 2 ^ 2098 := by
  unfold overflowMidpoint
  calc
    (2 ^ 54 - 1) * 2 ^ 2044 ≤ 2 ^ 54 * 2 ^ 2044 :=
      Nat.mul_le_mul_right (2 ^ 2044) (Nat.sub_le (2 ^ 54) 1)
    _ = 2 ^ 2098 := (Nat.pow_add 2 54 2044).symm

private theorem midpoint_fits : overflowMidpoint ≤ capacity := by
  refine midpoint_bound.trans ?_
  unfold capacity
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by decide)

private theorem remainder_smaller (words : Slice U64) (negative : Bool) (word : U64)
    (positive : 0 < limbValue words.val) (nearest : NearestEven (storedValue words negative) word) :
    (storedValue words negative - valueUnits word).natAbs < limbValue words.val := by
  let candidate := if negative then 0x8000000000000001#u64 else 1#u64
  have finite : FiniteWord candidate := by cases negative <;> unfold candidate FiniteWord <;> decide
  have candidateValue : valueUnits candidate = if negative then -1 else 1 := by
    cases negative <;> simp only [candidate, Bool.false_eq_true, if_false, if_true] <;> decide
  have noFarther := nearest.nearest candidate finite
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.ofNat_le] at noFarther
  apply lt_of_le_of_lt noFarther
  rw [candidateValue]
  change (signedUnits (limbValue words.val) negative - (if negative then -1 else 1)).natAbs < _
  cases negative <;> simp only [signedUnits, Bool.false_eq_true, if_false, if_true] <;> omega

theorem wide_next_zero (magnitude : Limbs) (negative : Bool) (zero : limbValue magnitude.val = 0) :
    WordExpansion.next_bits (.Wide magnitude negative) = ok (none, .Wide magnitude negative) := by
  have rounded := round_bits_zero magnitude.to_slice negative (by simpa only [Array.val_to_slice] using zero)
  change MaxWordExpansionSource.sum.round_bits magnitude.to_slice negative = _ at rounded
  simp only [WordExpansion.next_bits, lift, bind_tc_ok, rounded, if_true]

/-- A nonzero admitted remainder emits a finite word and reduces its absolute magnitude. -/
theorem wide_next (magnitude : Limbs) (negative : Bool) (positive : 0 < limbValue magnitude.val)
    (admitted : limbValue magnitude.val < overflowMidpoint) :
    ∃ word remaining sign,
      WordExpansion.next_bits (.Wide magnitude negative) = ok (some word, .Wide remaining sign) ∧
      FiniteWord word ∧ magnitudeCode word ≠ 0 ∧
      storedValue remaining.to_slice sign = storedValue magnitude.to_slice negative - valueUnits word ∧
      limbValue remaining.val < limbValue magnitude.val := by
  let words := magnitude.to_slice
  have size : words.length = 34 := array_size magnitude
  obtain ⟨rounded, ran, _⟩ := spec_imp_exists (round_bits_execution words size negative)
  cases rounded with
  | none =>
    have overflow := (round_bits_none_iff_overflow words size negative).mp ran
    exact False.elim (Nat.not_le_of_gt admitted overflow)
  | some word =>
    have nearest : NearestEven (storedValue words negative) word := round_bits_nearest_even words size negative word ran
    have decreases := remainder_smaller words negative word positive nearest
    have wordNonzero : magnitudeCode word ≠ 0 := by
      intro zero
      have valueZero := (valueUnits_zero_iff word).mpr zero
      rw [valueZero, sub_zero, stored_abs] at decreases
      exact Nat.lt_irrefl _ decreases
    have nonzeroBits : word ≠ 0#u64 := fun bad => wordNonzero (bad ▸ rfl)
    obtain ⟨status, out, sign, update, result, _⟩ :=
      add_value_bits_execution words negative (opposite word) size ((finite_opposite word).mpr nearest.finite)
    rw [valueUnits_opposite, ← sub_eq_add_neg] at result
    have fits : (storedValue words negative - valueUnits word).natAbs < capacity :=
      lt_of_lt_of_le (lt_trans decreases admitted) midpoint_fits
    have success : status = some () := result.status_eq.trans (if_pos fits)
    have exactValue := result.value success
    let remaining := Array.from_slice magnitude out
    have remainingSlice : remaining.to_slice = out := array_from_slice magnitude out result.length
    have remainingValue : limbValue remaining.val < limbValue magnitude.val := by
      rw [← Array.val_to_slice, remainingSlice, ← stored_abs out sign, exactValue]
      exact decreases
    refine ⟨word, remaining, sign, ?_, nearest.finite, wordNonzero, ?_, remainingValue⟩
    · change MaxWordExpansionSource.sum.round_bits magnitude.to_slice negative = _ at ran
      change MaxWordExpansionSource.sum.add_value_bits magnitude.to_slice negative (opposite word) = _ at update
      have shift : (1#u64 <<< 63#i32 : Result U64) = ok 0x8000000000000000#u64 := rfl
      have negated : word ^^^ 0x8000000000000000#u64 = opposite word := rfl
      simp only [WordExpansion.next_bits, lift, bind_tc_ok, ran,
        if_neg nonzeroBits, Array.to_slice_mut, shift, negated]
      change (do
        let (status, changed, sign) ← MaxWordExpansionSource.sum.add_value_bits magnitude.to_slice negative (opposite word)
        match status with
        | none => fail .panic
        | some _ => ok (some word, WordExpansion.Wide (Array.from_slice magnitude changed) sign)) = _
      rw [update, bind_tc_ok]
      change (match status with
        | none => fail .panic
        | some _ => ok (some word, WordExpansion.Wide remaining sign)) = _
      rw [success]
    · rw [remainingSlice, exactValue]

/-- Run `next_bits` until its first `None`, retaining the words in emission order. -/
inductive Emits : WordExpansion → List U64 → Prop where
  | done {state} (stop : WordExpansion.next_bits state = ok (none, state)) : Emits state []
  | step {state next word tail} (run : WordExpansion.next_bits state = ok (some word, next))
      (rest : Emits next tail) : Emits state (word :: tail)

/-- The captured native `Iterator::next` forwards the optional emitted word and the updated state. -/
theorem iterator_next_execution (state : WordExpansion) :
    WordExpansion.iterator_next state = WordExpansion.next_bits state := by
  unfold WordExpansion.iterator_next
  cases WordExpansion.next_bits state with
  | fail error => rfl
  | div => rfl
  | ok result =>
    obtain ⟨word, updated⟩ := result
    cases word <;> rfl

/-- The exact integer decoded from a complete emitted list. -/
def emittedValue (words : List U64) : Int := (words.map valueUnits).sum

private def keep (word : U64) : Bool := decide (magnitudeCode word ≠ 0)

private theorem zero_code : magnitudeCode 0#u64 = 0 := rfl

private theorem filter_cons_code (word : U64) (words : List U64) :
    (word :: words).filter keep =
      if magnitudeCode word ≠ 0 then word :: words.filter keep else words.filter keep := by
  by_cases nonzero : magnitudeCode word ≠ 0
  · have selected : keep word = true := decide_eq_true nonzero
    rw [List.filter_cons, if_pos selected, if_pos nonzero]
  · have skipped : ¬ keep word = true := fun selected => nonzero (decide_eq_true_eq.mp selected)
    rw [List.filter_cons, if_neg skipped, if_neg nonzero]

private theorem compact_low_order (high low : U64) (highZero : magnitudeCode high = 0) :
    Emits (.Compact high low) ([low].filter keep) := by
  by_cases lowZero : magnitudeCode low = 0
  · rw [filter_cons_code, if_neg (not_not_intro lowZero), List.filter_nil]
    exact .done (by simp [compact_next, highZero, lowZero])
  · rw [filter_cons_code, if_pos lowZero, List.filter_nil]
    have run : WordExpansion.next_bits (.Compact high low) = ok (some low, .Compact high 0#u64) := by
      simp [compact_next, highZero, lowZero]
    exact .step run (.done (by simp [compact_next, highZero, zero_code]))

/-- The captured compact iterator preserves slot order and omits either zero encoding. -/
theorem compact_order (high low : U64) :
    Emits (.Compact high low) ([high, low].filter fun word => decide (magnitudeCode word ≠ 0)) := by
  change Emits (.Compact high low) ([high, low].filter keep)
  by_cases highZero : magnitudeCode high = 0
  · rw [filter_cons_code, if_neg (not_not_intro highZero)]
    exact compact_low_order high low highZero
  · rw [filter_cons_code, if_pos highZero]
    have run : WordExpansion.next_bits (.Compact high low) = ok (some high, .Compact 0#u64 low) := by
      simp [compact_next, highZero]
    exact .step run (compact_low_order 0#u64 low zero_code)

private theorem emitted_filter (words : List U64) : emittedValue (words.filter keep) = emittedValue words := by
  induction words with
  | nil => rfl
  | cons word tail ih =>
    by_cases zero : magnitudeCode word = 0
    · rw [filter_cons_code, if_neg (not_not_intro zero), ih]
      have zeroValue := (valueUnits_zero_iff word).mpr zero
      simp only [emittedValue, List.map_cons, List.sum_cons, zeroValue, zero_add]
    · rw [filter_cons_code, if_pos zero]
      change valueUnits word + emittedValue (List.filter keep tail) = valueUnits word + emittedValue tail
      rw [ih]

private theorem wide_emits (magnitude : Limbs) (negative : Bool)
    (admitted : limbValue magnitude.val < overflowMidpoint) :
    ∃ words, Emits (.Wide magnitude negative) words ∧
      (∀ word ∈ words, FiniteWord word ∧ magnitudeCode word ≠ 0) ∧
      emittedValue words = storedValue magnitude.to_slice negative ∧
      (∀ n, (emittedValue (words.drop n)).natAbs ≤ limbValue magnitude.val) := by
  by_cases zero : limbValue magnitude.val = 0
  · refine ⟨[], .done (wide_next_zero magnitude negative zero), by simp, ?_, ?_⟩
    · change (0 : Int) = signedUnits (limbValue magnitude.to_slice.val) negative
      rw [Array.val_to_slice, zero]
      simp [signedUnits]
    · intro n
      simp [emittedValue]
  · obtain ⟨word, remaining, sign, run, finite, nonzero, exact, decreases⟩ :=
      wide_next magnitude negative (Nat.pos_of_ne_zero zero) admitted
    obtain ⟨tail, rest, allFinite, decoded, suffix⟩ := wide_emits remaining sign (lt_trans decreases admitted)
    have whole : emittedValue (word :: tail) = storedValue magnitude.to_slice negative := by
      change valueUnits word + emittedValue tail = _
      rw [decoded, exact]
      omega
    refine ⟨word :: tail, .step run rest, ?_, whole, ?_⟩
    · intro candidate member
      rcases List.mem_cons.mp member with rfl | inTail
      · exact ⟨finite, nonzero⟩
      · exact allFinite candidate inTail
    · intro n
      cases n with
      | zero => rw [List.drop_zero, whole, stored_abs, Array.val_to_slice]
      | succ n => exact (suffix n).trans decreases.le
termination_by limbValue magnitude.val
decreasing_by exact decreases

/-- The native iterator's input domain. A wide total must round finite. -/
def Admitted : ExactSum → Prop
  | .Compact high low => FiniteWord high ∧ FiniteWord low
  | .Wide wide =>
      let words := alloc.vec.Vec.deref wide.words
      words.length = 34 ∧ limbValue words.val < overflowMidpoint

/-- The exact signed units carried by the source accumulator before iteration. -/
def exactValue : ExactSum → Int
  | .Compact high low => valueUnits high + valueUnits low
  | .Wide wide => storedValue (alloc.vec.Vec.deref wide.words) wide.negative

theorem wide_snapshot (wide : Wide) (size : (alloc.vec.Vec.deref wide.words).length = 34) :
    ∃ magnitude, ExactSum.word_expansion (.Wide wide) = ok (.Wide magnitude wide.negative) ∧
      magnitude.to_slice = alloc.vec.Vec.deref wide.words := by
  let original := alloc.vec.Vec.deref wide.words
  let zeros := Array.repeat 34#usize (0#u64 : U64)
  have same : zeros.to_slice.length = original.length := (array_size zeros).trans size.symm
  obtain ⟨_, copied, rfl⟩ := spec_imp_exists
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 zeros.to_slice original same)
  refine ⟨Array.from_slice zeros original, ?_, array_from_slice zeros original size⟩
  simp only [ExactSum.word_expansion, Array.to_slice_mut, lift, bind_tc_ok]
  change (do
    let copied ← core.slice.Slice.copy_from_slice core.marker.CopyU64 zeros.to_slice original
    ok (WordExpansion.Wide (Array.from_slice zeros copied) wide.negative)) = _
  rw [copied, bind_tc_ok]

private theorem finite_word_bound (word : U64) (finite : FiniteWord word) :
    (valueUnits word).natAbs < 2 ^ 2098 := by
  let exponent := (word.val / 2 ^ 52) % 2 ^ 11
  let fraction := word.val % 2 ^ 52
  let mantissa := if exponent = 0 then fraction else 2 ^ 52 + fraction
  have exponentCode : magnitudeCode word / 2 ^ 52 = exponent := by
    rw [magnitudeCode_eq, show (2 : Nat) ^ 63 = 2 ^ 52 * 2 ^ 11 by decide, Nat.mod_mul_right_div_self]
  have exponentBound : exponent < 2047 := by
    rw [← exponentCode, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 52)]
    exact finite
  have fractionBound : fraction < 2 ^ 52 := Nat.mod_lt _ (Nat.two_pow_pos 52)
  have mantissaBound : mantissa < 2 ^ 53 := by unfold mantissa; split <;> omega
  have decoded : (valueUnits word).natAbs = mantissa * 2 ^ (exponent - 1) := natAbs_valueUnits_fields word
  rw [decoded]
  calc
    mantissa * 2 ^ (exponent - 1) < 2 ^ 53 * 2 ^ (exponent - 1) :=
      Nat.mul_lt_mul_of_pos_right mantissaBound (Nat.two_pow_pos _)
    _ ≤ 2 ^ 53 * 2 ^ 2045 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 2 ^ 2098 := (Nat.pow_add 2 53 2045).symm

private theorem add_limit : (2 : Nat) ^ 2098 + 2 ^ 2098 = 2 ^ 2099 := by
  rw [← Nat.mul_two, ← Nat.pow_succ]

private theorem two_word_bound (words : List U64) (size : words.length ≤ 2)
    (finite : ∀ word ∈ words, FiniteWord word) : (emittedValue words).natAbs < 2 ^ 2099 := by
  cases words with
  | nil => exact Nat.two_pow_pos _
  | cons first rest =>
    have firstBound := finite_word_bound first (finite first (List.mem_cons_self ..))
    cases rest with
    | nil =>
      simpa [emittedValue] using firstBound.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 2098 < 2099))
    | cons second tail =>
      have tailEmpty : tail.length = 0 := by simpa using size
      have h : tail = [] := List.length_eq_zero_iff.mp tailEmpty
      subst tail
      have secondBound := finite_word_bound second (finite second (by simp))
      change (valueUnits first + (valueUnits second + 0)).natAbs < 2 ^ 2099
      rw [add_zero, ← add_limit]
      exact (Int.natAbs_add_le ..).trans_lt (Nat.add_lt_add firstBound secondBound)

private theorem prefix_from_suffix (words : List U64) (m : Nat)
    (whole : (emittedValue words).natAbs ≤ m)
    (suffix : ∀ n, (emittedValue (words.drop n)).natAbs ≤ m) (n : Nat) :
    (emittedValue (words.take n)).natAbs ≤ m + m := by
  have split : emittedValue (words.take n) + emittedValue (words.drop n) = emittedValue words := by
    unfold emittedValue
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have part : emittedValue (words.take n) = emittedValue words - emittedValue (words.drop n) := by omega
  rw [part]
  exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add whole (suffix n))

/-- Snapshotting and exhausting the native word expansion succeeds and decodes the accumulator exactly. -/
theorem word_expansion_bounded (input : ExactSum) (admitted : Admitted input) :
    ∃ state words, ExactSum.word_expansion input = ok state ∧ Emits state words ∧
      (∀ word ∈ words, FiniteWord word ∧ magnitudeCode word ≠ 0) ∧
      emittedValue words = exactValue input ∧
      (∀ n, (emittedValue (words.take n)).natAbs < 2 ^ 2099) := by
  cases input with
  | Compact high low =>
    have stateRun : ExactSum.word_expansion (.Compact high low) = ok (.Compact high low) := rfl
    have allFinite (word : U64) (member : word ∈ [high, low].filter keep) :
        FiniteWord word ∧ magnitudeCode word ≠ 0 := by
      obtain ⟨slot, included⟩ := List.mem_filter.mp member
      have nonzero : magnitudeCode word ≠ 0 := decide_eq_true_eq.mp included
      simp only [List.mem_cons, List.not_mem_nil, or_false] at slot
      rcases slot with rfl | rfl
      · exact ⟨admitted.1, nonzero⟩
      · exact ⟨admitted.2, nonzero⟩
    refine ⟨.Compact high low, [high, low].filter keep, stateRun, compact_order high low, allFinite, ?_, ?_⟩
    · rw [emitted_filter]
      simp [emittedValue, exactValue]
    · intro n
      refine two_word_bound _ ((List.length_take_le' ..).trans (List.length_filter_le ..)) ?_
      intro word member
      exact (allFinite word (List.mem_of_mem_take member)).1
  | Wide wide =>
    obtain ⟨magnitude, stateRun, preserved⟩ := wide_snapshot wide admitted.1
    have small : limbValue magnitude.val < overflowMidpoint := by
      rw [← Array.val_to_slice, preserved]
      exact admitted.2
    obtain ⟨words, emits, finite, exact, suffix⟩ := wide_emits magnitude wide.negative small
    refine ⟨.Wide magnitude wide.negative, words, stateRun, emits, finite, ?_, ?_⟩
    · rw [exact, preserved]
      rfl
    · intro n
      have whole : (emittedValue words).natAbs ≤ limbValue magnitude.val := by
        rw [exact, stored_abs, Array.val_to_slice]
      have bound := (prefix_from_suffix words _ whole suffix n)
      have small' := small.trans_le midpoint_bound
      rw [← add_limit]
      exact bound.trans_lt (Nat.add_lt_add small' small')

theorem word_expansion_execution (input : ExactSum) (admitted : Admitted input) :
    ∃ state words, ExactSum.word_expansion input = ok state ∧ Emits state words ∧
      (∀ word ∈ words, FiniteWord word ∧ magnitudeCode word ≠ 0) ∧
      emittedValue words = exactValue input := by
  obtain ⟨state, words, initialized, emits, finite, decoded, _⟩ := word_expansion_bounded input admitted
  exact ⟨state, words, initialized, emits, finite, decoded⟩

/-- The captured `words` entrypoint returns the same verified native iterator. -/
theorem words_execution (input : ExactSum) (admitted : Admitted input) :
    ∃ state words, ExactSum.words input = ok state ∧ Emits state words ∧
      (∀ word ∈ words, FiniteWord word ∧ magnitudeCode word ≠ 0) ∧
      emittedValue words = exactValue input := by
  simpa only [ExactSum.words] using word_expansion_execution input admitted

end Max.WordExpansion

/-- info: 'Max.WordExpansion.wide_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WordExpansion.wide_next

/-- info: 'Max.WordExpansion.iterator_next_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WordExpansion.iterator_next_execution

/-- info: 'Max.WordExpansion.compact_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WordExpansion.compact_order

/-- info: 'Max.WordExpansion.word_expansion_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WordExpansion.word_expansion_bounded

/-- info: 'Max.WordExpansion.words_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WordExpansion.words_execution
