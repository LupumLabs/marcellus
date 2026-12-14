import Navier.Arithmetic.FixedProbeCohort
import Mathlib.Algebra.BigOperators.Field

/-! Source cohort regressions: exact sums, admission, and raw-word equality. -/

namespace Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Arithmetic.UpperBoundWrappers
open Navier.SourceProofs.Arithmetic.FixedProbeCohort
open Navier.SourceProofs.Handoff.Rounding
open hybrid.reference_episode.fixed_probe.check

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local notation "q" => UpperBoundEnclosure.value

def singleton (word : Std.U64) : Slice Std.U64 := ⟨[word], by scalar_tac⟩

def pair (left right : Std.U64) : Slice Std.U64 := ⟨[left, right], by scalar_tac⟩

private theorem word_least (word : Std.U64) (finite : FiniteWord word) :
    LeastUpper (productUnits word) word := by
  refine ⟨finite, le_rfl, ?_⟩
  intro other other_finite before
  exact Nat.mul_lt_mul_of_pos_right
    (magnitude_strict_mono other word other_finite finite before) (Nat.two_pow_pos 1074)

private theorem checked_add_from_least (left right : reference.observation.upper.UpperBound)
    (word : Std.U64) (finite_left : FiniteWord left.bits) (finite_right : FiniteWord right.bits)
    (least : LeastUpper (productUnits left.bits + productUnits right.bits) word) :
    add left right = ok (.Ok ⟨word⟩) := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists (add_spec left right finite_left finite_right)
  have native : reference.observation.upper.UpperBound.add left right = ok (.Ok ⟨word⟩) := by
    cases reply with
    | Err error =>
      have bounded := least.2.1.trans (product_units_bounded word least.1)
      have outside := contract.2
      omega
    | Ok total =>
      have same_word := least_unique contract least
      have same : total = ⟨word⟩ := by
        cases total
        exact congrArg reference.observation.upper.UpperBound.mk same_word
      simpa only [same] using called
  simp! only [add, native, bind_tc_ok, core.result.Result.map_err, ↓reduceIte]

private theorem checked_zero_add (word : Std.U64) (finite : FiniteWord word) :
    add reference.observation.upper.UpperBound.ZERO ⟨word⟩ = ok (.Ok ⟨word⟩) := by
  have zero : productUnits reference.observation.upper.UpperBound.ZERO.bits = 0 := by
    norm_num [reference.observation.upper.UpperBound.ZERO, productUnits,
      Word.magnitude, Word.exponent, Word.fraction]
  apply checked_add_from_least _ _ word
    (by simpa only [reference.observation.upper.UpperBound.ZERO] using zero_least.1) finite
  simpa only [zero, Nat.zero_add] using word_least word finite

private theorem bound_admitted (word : Std.U64) (admitted : Word.Admitted word) :
    bound word .InitialAmount = ok (.Ok ⟨unsigned word⟩) := by
  simp! only [bound, from_bits_admitted word admitted, bind_tc_ok,
    core.result.Result.map_err, ↓reduceIte]

private theorem body_step (words : Slice Std.U64) (cell : Nat)
    (total amount next : reference.observation.upper.UpperBound)
    (inside : cell < words.val.length)
    (amount_call : bound words.val[cell]! .InitialAmount = ok (.Ok amount))
    (add_call : add total amount = ok (.Ok next)) :
    mass_loop.body ⟨words, cell⟩ total = ok (.cont (⟨words, cell + 1⟩, next)) := by
  have advanced : core.slice.iter.IteratorSliceIter.next ⟨words, cell⟩ =
      ok (some words.val[cell]!, ⟨words, cell + 1⟩) := by
    simp! [core.slice.iter.IteratorSliceIter.next, inside, getElem!_pos]
    rfl
  simp! only [mass_loop.body, advanced, amount_call, add_call,
    core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]

private theorem body_finished (words : Slice Std.U64) (cell : Nat)
    (total : reference.observation.upper.UpperBound) (outside : words.val.length ≤ cell) :
    mass_loop.body ⟨words, cell⟩ total = ok (.done (.Ok total)) := by
  have advanced : core.slice.iter.IteratorSliceIter.next ⟨words, cell⟩ =
      ok (none, ⟨words, cell⟩) := by
    simp! [core.slice.iter.IteratorSliceIter.next, show ¬cell < words.val.length from by omega]
  simp! only [mass_loop.body, advanced, bind_tc_ok]

private theorem loop_step {iter next_iter : core.slice.iter.Iter Std.U64}
    {total next : reference.observation.upper.UpperBound}
    (actual : mass_loop.body iter total = ok (.cont (next_iter, next))) :
    mass_loop iter total = mass_loop next_iter next := by
  unfold mass_loop
  rw [loop.eq_def]
  simp only [actual]

private theorem loop_finished {iter : core.slice.iter.Iter Std.U64}
    {total : reference.observation.upper.UpperBound}
    (actual : mass_loop.body iter total = ok (.done (.Ok total))) :
    mass_loop iter total = ok (.Ok total) := by
  unfold mass_loop
  rw [loop.eq_def]
  simp only [actual]

/-- A one-word source cohort returns that admitted word's canonical exact value. -/
theorem mass_singleton_admitted (word : Std.U64) (admitted : Word.Admitted word) :
    mass (singleton word) = ok (.Ok ⟨unsigned word⟩) := by
  have decoded := bound_admitted word admitted
  have added := checked_zero_add (unsigned word) (unsigned_finite word admitted.1)
  have first := body_step (singleton word) 0 reference.observation.upper.UpperBound.ZERO
    ⟨unsigned word⟩ ⟨unsigned word⟩ (by simp [singleton]) decoded added
  have last := body_finished (singleton word) 1 ⟨unsigned word⟩ (by simp [singleton])
  simp only [mass, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_tc_ok]
  rw [loop_step first, loop_finished last]

/-- Negative zero is admitted as an original word and sums to canonical positive zero. -/
theorem mass_signed_zero :
    mass (singleton 0x8000000000000000#u64) = ok (.Ok ⟨0#u64⟩) := by
  have clear : unsigned 0x8000000000000000#u64 = 0#u64 := by decide
  simpa only [clear] using mass_singleton_admitted 0x8000000000000000#u64
    (by norm_num [Word.Admitted, Word.exponent, Word.fraction])

/-- Native checked accumulation of one and two returns exactly three. -/
theorem mass_one_plus_two :
    mass (pair 0x3ff0000000000000#u64 0x4000000000000000#u64) =
      ok (.Ok ⟨0x4008000000000000#u64⟩) := by
  have one_finite : FiniteWord 0x3ff0000000000000#u64 := by unfold FiniteWord; decide
  have two_finite : FiniteWord 0x4000000000000000#u64 := by unfold FiniteWord; decide
  have three_finite : FiniteWord 0x4008000000000000#u64 := by unfold FiniteWord; decide
  have clear_one : unsigned 0x3ff0000000000000#u64 = 0x3ff0000000000000#u64 := by decide
  have clear_two : unsigned 0x4000000000000000#u64 = 0x4000000000000000#u64 := by decide
  have decoded_one : bound 0x3ff0000000000000#u64 .InitialAmount =
      ok (.Ok ⟨0x3ff0000000000000#u64⟩) := by
    simpa only [clear_one] using bound_admitted 0x3ff0000000000000#u64
      (finite_admitted _ one_finite)
  have decoded_two : bound 0x4000000000000000#u64 .InitialAmount =
      ok (.Ok ⟨0x4000000000000000#u64⟩) := by
    simpa only [clear_two] using bound_admitted 0x4000000000000000#u64
      (finite_admitted _ two_finite)
  have first_add := checked_zero_add 0x3ff0000000000000#u64 one_finite
  have scalar_sum : productUnits 0x3ff0000000000000#u64 + productUnits 0x4000000000000000#u64 =
      productUnits 0x4008000000000000#u64 := by
    norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction]
  have second_add : add ⟨0x3ff0000000000000#u64⟩ ⟨0x4000000000000000#u64⟩ =
      ok (.Ok ⟨0x4008000000000000#u64⟩) := by
    apply checked_add_from_least _ _ _ one_finite two_finite
    change LeastUpper (productUnits 0x3ff0000000000000#u64 + productUnits 0x4000000000000000#u64)
      0x4008000000000000#u64
    rw [scalar_sum]
    exact word_least _ three_finite
  have first := body_step (pair 0x3ff0000000000000#u64 0x4000000000000000#u64) 0
    reference.observation.upper.UpperBound.ZERO ⟨0x3ff0000000000000#u64⟩ ⟨0x3ff0000000000000#u64⟩
    (by simp [pair]) decoded_one first_add
  have second := body_step (pair 0x3ff0000000000000#u64 0x4000000000000000#u64) 1
    ⟨0x3ff0000000000000#u64⟩ ⟨0x4000000000000000#u64⟩ ⟨0x4008000000000000#u64⟩
    (by simp [pair]) decoded_two second_add
  have last := body_finished (pair 0x3ff0000000000000#u64 0x4000000000000000#u64) 2
    ⟨0x4008000000000000#u64⟩ (by simp [pair])
  simp only [mass, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_tc_ok]
  rw [loop_step first, loop_step second, loop_finished last]

theorem exact_mass_original_units (words : Slice Std.U64) :
    exactMass words =
      ((∑ cell ∈ Finset.range words.val.length, Word.magnitude words.val[cell]! : Nat) : ℚ) /
        2 ^ 1074 := by
  unfold exactMass prefixMass UpperBoundEnclosure.value
  rw [← Finset.sum_div, ← Nat.cast_sum]

/-- Successful accumulation encloses the exact sum of original decoded magnitudes. -/
theorem mass_successful_original_scalar_sum (words : Slice Std.U64)
    (total : reference.observation.upper.UpperBound) (actual : mass words = ok (.Ok total)) :
    (∑ cell ∈ Finset.range words.val.length, Word.magnitude words.val[cell]! : Nat) ≤
      Word.magnitude total.bits := by
  have enclosed := (mass_successful_account words total actual).enclosure
  rw [exact_mass_original_units, UpperBoundEnclosure.value] at enclosed
  exact_mod_cast (div_le_div_iff_of_pos_right (show (0 : ℚ) < 2 ^ 1074 by positivity)).mp enclosed

theorem mass_nonfinite_prevents_success (words : Slice Std.U64) (cell : Nat)
    (inside : cell < words.val.length) (nonfinite : 2047 ≤ Word.exponent words.val[cell]!)
    (total : reference.observation.upper.UpperBound) : mass words ≠ ok (.Ok total) := by
  intro actual
  have admitted := (mass_successful_account words total actual).admitted cell inside
  have finite := admitted.1
  omega

/-- Negative zero remains admissible; a negative word with positive magnitude cannot succeed. -/
theorem mass_negative_prevents_success (words : Slice Std.U64) (cell : Nat)
    (inside : cell < words.val.length) (negative : words.val[cell]!.val / 2 ^ 63 ≠ 0)
    (nonzero : 0 < Word.magnitude words.val[cell]!)
    (total : reference.observation.upper.UpperBound) : mass words ≠ ok (.Ok total) := by
  intro actual
  have admitted := (mass_successful_account words total actual).admitted cell inside
  rcases admitted.2 with clear | ⟨exponent, fraction⟩
  · exact negative clear
  · simp only [Word.magnitude, exponent, ↓reduceIte, fraction, lt_self_iff_false] at nonzero

theorem uniform_empty (field : Slice Std.U64) (empty : field.val.length = 0) :
    uniform field = ok true := by
  apply (uniform_true_iff field).mpr
  intro cell inside
  omega

/-- Repetition is tested on raw words, including signed or nonfinite words. -/
theorem uniform_repeated (field : Slice Std.U64) (count : Nat) (word : Std.U64)
    (repeated : field.val = List.replicate count word) : uniform field = ok true := by
  apply (uniform_true_iff field).mpr
  intro cell inside
  have within : cell < count := by simpa only [repeated, List.length_replicate] using inside
  have nonempty : 0 < count := by omega
  rw [repeated, List.getElem!_replicate word within, List.getElem!_replicate word nonempty]

theorem uniform_singleton (word : Std.U64) : uniform (singleton word) = ok true := by
  apply uniform_repeated (singleton word) 1 word
  rfl

/-- The last cell is included in the source equality check. -/
theorem uniform_mismatched_last (field : Slice Std.U64) (nonempty : 0 < field.val.length)
    (different : field.val[field.val.length - 1]! ≠ field.val[0]!) : uniform field = ok false := by
  obtain ⟨returned, called, checked⟩ := spec_imp_exists (uniform_spec field)
  cases returned with
  | false => exact called
  | true =>
    have same := checked.mp rfl (field.val.length - 1) (by omega)
    exact False.elim (different same)

def lastMismatch : Slice Std.U64 := ⟨[0#u64, 0#u64, 1#u64], by scalar_tac⟩

theorem uniform_last_cell_regression : uniform lastMismatch = ok false :=
  uniform_mismatched_last lastMismatch (by decide) (by decide)

/-- Canonically equal zeros are still different original words for uniformity. -/
theorem uniform_mixed_signed_zeros : uniform (pair 0#u64 0x8000000000000000#u64) = ok false :=
  uniform_mismatched_last (pair 0#u64 0x8000000000000000#u64) (by decide) (by decide)

end Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.mass_singleton_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.mass_singleton_admitted
/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.mass_signed_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.mass_signed_zero
/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.mass_one_plus_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.mass_one_plus_two
/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.exact_mass_original_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.exact_mass_original_units
/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.mass_successful_original_scalar_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.mass_successful_original_scalar_sum
/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.mass_nonfinite_prevents_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.mass_nonfinite_prevents_success
/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.mass_negative_prevents_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.mass_negative_prevents_success
/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.uniform_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.uniform_empty
/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.uniform_repeated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.uniform_repeated
/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.uniform_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.uniform_singleton
/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.uniform_mismatched_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.uniform_mismatched_last
/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.uniform_last_cell_regression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.uniform_last_cell_regression
/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.uniform_mixed_signed_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeCohortRegressions.uniform_mixed_signed_zeros
