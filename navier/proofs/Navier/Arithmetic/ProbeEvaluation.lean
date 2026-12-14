import Navier.Arithmetic.TentCoefficientValue
import Navier.Arithmetic.FiniteAddition
import Navier.Arithmetic.FiniteMultiplication
import Navier.Arithmetic.Signed

/-! Executed fixed-probe readout and its stored-word observation account. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.Signed
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Arithmetic.UpperBoundWrappers
open Navier.SourceProofs.Arithmetic.TentCoefficientValue
open Navier.SourceProofs.Handoff.Rounding
open reference.observation.probe reference.observation.upper reference.operations

namespace Navier.SourceProofs.Arithmetic.ProbeEvaluation

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

abbrev Coefficients := Array Std.U64 64#usize
abbrev Iter := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U64)
abbrev State := Iter × Coefficients × FiniteBinary64 × reference.signed.SignedSum × UpperBound × UpperBound

def prefixExact (field : Slice Std.U64) (coefficients : Coefficients) (count : Nat) : Int :=
  ∑ cell ∈ Finset.range count,
    (Word.magnitude coefficients.val[cell]! : Int) * signedWord field.val[cell]!

def prefixNorm (field : Slice Std.U64) (count : Nat) : Nat :=
  ∑ cell ∈ Finset.range count, Word.magnitude field.val[cell]!

def RoundedPrefix (field : Slice Std.U64) (coefficients : Coefficients) : Nat → Std.U64 → Prop
  | 0, scalar => scalar = 0#u64
  | count + 1, scalar => ∃ previous product : Std.U64,
      RoundedPrefix field coefficients count previous ∧
      Navier.Semantics.FiniteMultiplication.Product coefficients.val[count]!.val
        field.val[count]!.val product.val ∧
      Navier.Semantics.FiniteAddition.Evaluates .add previous.val product.val scalar.val

structure Prefix (field : Slice Std.U64) (state : State) : Prop where
  slice : state.1.iter.slice = field
  index : state.1.iter.i = state.1.count.val
  count : state.1.count.val ≤ field.val.length
  value : FiniteOperand.Valid state.2.2.1
  coefficient_finite : FiniteWord state.2.2.2.2.1.bits
  norm_finite : FiniteWord state.2.2.2.2.2.bits
  exact_size : sumSize state.2.2.2.1 ≤ state.1.count.val * 2 ^ 4196
  exact_value : sumValue state.2.2.2.1 = prefixExact field state.2.1 state.1.count.val
  norm : prefixNorm field state.1.count.val ≤ Word.magnitude state.2.2.2.2.2.bits
  rounded : RoundedPrefix field state.2.1 state.1.count.val state.2.2.1.bits
  coefficients : ∀ cell : Std.Usize, cell.val < state.1.count.val →
    Word.Admitted field.val[cell.val]! ∧ ∃ weight error,
      coefficient (Slice.len field) cell = ok (.Ok (weight, error)) ∧
      weight.bits = state.2.1.val[cell.val]! ∧ FiniteWord weight.bits ∧
      FiniteWord error.bits ∧ error.bits.val ≤ state.2.2.2.2.1.bits.val
  suffix : ∀ cell, state.1.count.val ≤ cell → cell < 64 → state.2.1.val[cell]! = 0#u64

structure Account (field : Slice Std.U64) (reading : Evaluation) : Prop where
  dimension : 3 ≤ field.val.length ∧ field.val.length ≤ 64
  finite_value : Word.exponent reading.value < 2047
  evaluation : denote reading.evaluation =
    (prefixExact field reading.coefficients field.val.length -
      (2 ^ 1074 : Int) * signedWord reading.value).natAbs
  coefficient_finite : FiniteWord reading.coefficient.bits
  norm_finite : FiniteWord reading.norm.bits
  norm : prefixNorm field field.val.length ≤ Word.magnitude reading.norm.bits
  rounded : RoundedPrefix field reading.coefficients field.val.length reading.value
  coefficients : ∀ cell : Std.Usize, cell.val < field.val.length →
    Word.Admitted field.val[cell.val]! ∧ ∃ weight error,
      coefficient (Slice.len field) cell = ok (.Ok (weight, error)) ∧
      weight.bits = reading.coefficients.val[cell.val]! ∧ FiniteWord weight.bits ∧
      FiniteWord error.bits ∧ error.bits.val ≤ reading.coefficient.bits.val
  suffix : ∀ cell, field.val.length ≤ cell → cell < 64 → reading.coefficients.val[cell]! = 0#u64

private theorem capacity (count : Nat) (small : count ≤ 65) : count * 2 ^ 4196 < radix ^ 66 := by
  calc
    _ ≤ 128 * 2 ^ 4196 := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ 4203 := by change 2 ^ 7 * 2 ^ 4196 = 2 ^ 4203; rw [← pow_add]
    _ < radix ^ 66 := by
      change 2 ^ 4203 < (2 ^ 64) ^ 66
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by decide)

private theorem decode_nonnegative (word : Std.U64) (finite : FiniteWord word) :
    ∃ decoded, binary64.Nonnegative.from_bits word = ok (.Ok decoded) ∧
      MagnitudeValid decoded ∧ scaledMagnitude decoded = Word.magnitude word := by
  obtain ⟨returned, called, contract⟩ := spec_imp_exists (Word.from_bits_spec word)
  rw [← decoder_shared] at called
  cases returned with
  | Ok decoded => exact ⟨decoded, called, contract.2.2, contract.2.1⟩
  | Err error =>
    have admitted := finite_admitted word finite
    cases error with
    | Nonfinite => have exponent := admitted.1; omega
    | Negative =>
      have sign : word.val / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by unfold FiniteWord at finite; omega)
      exact False.elim (contract.2.1 sign)

private theorem decode_signed (word : Std.U64) (finite : Word.exponent word < 2047) :
    ∃ decoded, binary64.Finite.from_bits word = ok (some decoded) ∧
      MagnitudeValid decoded.magnitude ∧ scaledFinite decoded = signedWord word := by
  obtain ⟨decoded, called, classified⟩ := spec_imp_exists (finite_from_bits_spec word)
  cases decoded with
  | none => omega
  | some decoded => exact ⟨decoded, called, decoded_valid _ _ classified,
      decoded_signed word decoded classified⟩

private theorem array_read (coefficients : Coefficients) (cell : Std.Usize) (inside : cell.val < 64) :
    Array.index_mut_usize coefficients cell =
      ok (coefficients.val[cell.val]!, coefficients.set cell) := by
  obtain ⟨⟨word, back⟩, called, same, setter⟩ := spec_imp_exists
    (Array.index_mut_usize_spec coefficients cell (by simpa using inside))
  rw [setter] at called
  simpa only [same, Coefficients, getElem!_pos coefficients.val cell.val (by simpa using inside)] using called

private theorem array_set_same (coefficients : Coefficients) (cell : Std.Usize)
    (inside : cell.val < 64) (word : Std.U64) :
    (coefficients.set cell word).val[cell.val]! = word := by
  simp [Array.set_val_eq, inside]

private theorem array_set_other (coefficients : Coefficients) (cell : Std.Usize)
    (other : Nat) (different : other ≠ cell.val) (word : Std.U64) :
    (coefficients.set cell word).val[other]! = coefficients.val[other]! := by
  simp [Array.set_val_eq, Ne.symm different]

private theorem exact_set_prefix (field : Slice Std.U64) (coefficients : Coefficients)
    (cell : Std.Usize) (word : Std.U64) :
    prefixExact field (coefficients.set cell word) cell.val = prefixExact field coefficients cell.val := by
  apply Finset.sum_congr rfl
  intro other member
  rw [array_set_other coefficients cell other (by have := Finset.mem_range.mp member; omega) word]

private theorem exact_succ (field : Slice Std.U64) (coefficients : Coefficients) (count : Nat) :
    prefixExact field coefficients (count + 1) = prefixExact field coefficients count +
      (Word.magnitude coefficients.val[count]! : Int) * signedWord field.val[count]! := by
  exact Finset.sum_range_succ _ count

private theorem rounded_congr (field : Slice Std.U64) (a b : Coefficients) (count : Nat)
    (same : ∀ cell < count, a.val[cell]! = b.val[cell]!) (scalar : Std.U64) :
    RoundedPrefix field a count scalar ↔ RoundedPrefix field b count scalar := by
  induction count generalizing scalar with
  | zero => rfl
  | succ count ih =>
    simp only [RoundedPrefix, same count (by omega), ih (fun cell before => same cell (by omega))]

private theorem one_value : Word.magnitude 0x3ff0000000000000#u64 = 2 ^ 1074 := by
  norm_num [Word.magnitude, Word.exponent, Word.fraction]

private theorem zero_operand : FiniteOperand.Valid FiniteBinary64.ZERO := by
  norm_num [FiniteOperand.Valid, FiniteBinary64.ZERO, binary64.Finite.ZERO,
    FiniteDecoded, Word.Decoded, scaledMagnitude,
    unsigned, Word.Admitted, Word.magnitude, Word.exponent, Word.fraction, MagnitudeValid]

private theorem iterator_finished (field : Slice Std.U64) (iter : Iter)
    (slice : iter.iter.slice = field) (index : iter.iter.i = iter.count.val)
    (finished : iter.count.val = field.val.length) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter Std.U64) iter = ok (none, iter) := by
  cases iter with
  | mk inner count =>
    cases inner
    simp_all! [core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next]

private theorem terminal_body (field : Slice Std.U64) (iter : Iter) (coefficients : Coefficients)
    (value : FiniteBinary64) (exact : reference.signed.SignedSum)
    (coefficient_error norm : UpperBound) (dimension : 3 ≤ field.val.length ∧ field.val.length ≤ 64)
    (prior : Prefix field (iter, coefficients, value, exact, coefficient_error, norm))
    (finished : iter.count.val = field.val.length) :
    evaluate_loop.body field iter coefficients value exact coefficient_error norm
      ⦃ returned => ∃ reading, returned = .done (.Ok reading) ∧ Account field reading ⦄ := by
  have advanced := iterator_finished field iter prior.slice prior.index finished
  have value_finite : Word.exponent value.bits < 2047 := by
    simpa only [unsigned_exponent] using prior.value.1.1.1
  obtain ⟨decoded, decoded_call, decoded_valid, decoded_value⟩ := decode_signed value.bits value_finite
  obtain ⟨difference, difference_call, _, difference_value⟩ :=
    product_bounded exact iter.count.val prior.exact_size one decoded true one_valid decoded_valid
      (capacity _ (by omega))
  obtain ⟨magnitude, magnitude_call, magnitude_value⟩ := spec_imp_exists (signed_magnitude_spec difference)
  simp! only [evaluate_loop.body, advanced, bind_tc_ok, FiniteBinary64.to_bits,
    decoded_call, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    one_call, difference_call, core.result.Result.map_err, magnitude_call,
    Bool.false_eq_true, ↓reduceIte, spec_ok]
  refine ⟨_, rfl, dimension, value_finite, ?_, prior.coefficient_finite, prior.norm_finite,
    ?_, ?_, ?_, ?_⟩
  · rw [magnitude_value, difference_value, prior.exact_value, decoded_value, finished]
    simp only [↓reduceIte, one_magnitude, Nat.cast_pow, Nat.cast_ofNat, sub_eq_add_neg]
  · simpa only [finished] using prior.norm
  · simpa only [finished] using prior.rounded
  · simpa only [finished] using prior.coefficients
  · simpa only [finished] using prior.suffix

def ReplyAccount (field : Slice Std.U64) : core.result.Result Evaluation ProbeError → Prop
  | .Ok reading => Account field reading
  | .Err _ => True

def BodyAccount (field : Slice Std.U64) (before : State) :
    ControlFlow State (core.result.Result Evaluation ProbeError) → Prop
  | .cont after => Prefix field after ∧ after.1.count.val = before.1.count.val + 1
  | .done reply => ReplyAccount field reply

private theorem active_body (field : Slice Std.U64) (iter : Iter) (coefficients : Coefficients)
    (value : FiniteBinary64) (exact : reference.signed.SignedSum)
    (coefficient_error norm : UpperBound) (dimension : 3 ≤ field.val.length ∧ field.val.length ≤ 64)
    (prior : Prefix field (iter, coefficients, value, exact, coefficient_error, norm))
    (inside : iter.count.val < field.val.length) :
    evaluate_loop.body field iter coefficients value exact coefficient_error norm
      ⦃ BodyAccount field (iter, coefficients, value, exact, coefficient_error, norm) ⦄ := by
  have iter_slice : iter.iter.slice = field := prior.slice
  have iter_index : iter.iter.i = iter.count.val := prior.index
  obtain ⟨⟨option, next⟩, advanced, some_eq, next_iter, next_count⟩ := spec_imp_exists
    (core.iter.adapters.enumerate.IteratorEnumerate.next_some_spec
      (core.iter.traits.iterator.IteratorSliceIter Std.U64) iter field.val[iter.count.val]!
      ⟨field, iter.count.val + 1⟩
      (by simp! [core.slice.iter.IteratorSliceIter.next, iter_slice, iter_index, inside])
      (by have := field.property; omega))
  subst option
  obtain ⟨amount_reply, amount_call, amount_contract⟩ :=
    spec_imp_exists (UpperBoundWrappers.from_bits_spec field.val[iter.count.val]!)
  simp! only [evaluate_loop.body, advanced, bind_tc_ok, amount_call]
  cases amount_reply with
  | Err error =>
    simp! [core.result.Result.map_err,
      evaluate.closure.Insts.CoreOpsFunctionFnOnceTupleBoundErrorProbeError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, BodyAccount, ReplyAccount, spec_ok]
  | Ok amount =>
    obtain ⟨weight, error, weight_call, weight_finite, error_finite, weight_bound, _, _⟩ :=
      coefficient_admitted (Slice.len field) iter.count ⟨dimension.1, dimension.2, inside⟩
    have indexed := array_read coefficients iter.count (inside.trans_le dimension.2)
    simp! only [core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, Slice.len, weight_call,
      UpperBound.impl.bits, indexed, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    let selected := if error.bits > coefficient_error.bits then error else coefficient_error
    have selected_finite : FiniteWord selected.bits := by
      dsimp only [selected]
      split
      · exact error_finite
      · exact prior.coefficient_finite
    have selected_prior : coefficient_error.bits.val ≤ selected.bits.val := by
      dsimp only [selected]
      split <;> scalar_tac
    have selected_error : error.bits.val ≤ selected.bits.val := by
      dsimp only [selected]
      split <;> scalar_tac
    obtain ⟨norm_reply, norm_call, norm_contract⟩ := spec_imp_exists
      (UpperBoundWrappers.add_spec norm amount prior.norm_finite amount_contract.2.2.1)
    have selection : (if error.bits > coefficient_error.bits then ok error else ok coefficient_error) =
        ok selected := by dsimp only [selected]; split <;> rfl
    rw [selection, bind_tc_ok, norm_call, bind_tc_ok]
    cases norm_reply with
    | Err norm_error =>
      simp! [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        ProbeError.Insts.CoreConvertFromBoundError.from, BodyAccount, ReplyAccount, spec_ok]
    | Ok next_norm =>
      obtain ⟨weight_operand, weight_decode, weight_bits, weight_valid⟩ :=
        FiniteOperand.admitted weight.bits (finite_admitted _ weight_finite).1
      obtain ⟨amount_operand, amount_decode, amount_bits, amount_valid⟩ :=
        FiniteOperand.admitted field.val[iter.count.val]! amount_contract.1.1
      obtain ⟨product_word, product_call, rounded_product⟩ :=
        FiniteMultiplication.multiply_spec weight_operand amount_operand weight_valid amount_valid
      obtain ⟨product_reply, product_decode, product_contract⟩ := spec_imp_exists
        (FiniteOperand.from_bits_spec product_word)
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        weight_decode, amount_decode, core.option.Option.ok_or, product_call, product_decode,
        Bool.false_eq_true, ↓reduceIte]
      cases product_reply with
      | none =>
        simp! [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          ProbeError.Insts.CoreConvertFromBoundError.from, BodyAccount, ReplyAccount, spec_ok]
      | some product_operand =>
        obtain ⟨sum_word, sum_call, rounded_sum⟩ :=
          FiniteAddition.add_spec value product_operand prior.value product_contract.2
        obtain ⟨sum_reply, sum_decode, sum_contract⟩ := spec_imp_exists
          (FiniteOperand.from_bits_spec sum_word)
        simp! only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          sum_call, sum_decode, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
        cases sum_reply with
        | none =>
          simp! [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            ProbeError.Insts.CoreConvertFromBoundError.from, BodyAccount, ReplyAccount, spec_ok]
        | some next_value =>
          obtain ⟨weight_decoded, weight_decoded_call, weight_decoded_valid, weight_decoded_value⟩ :=
            decode_nonnegative weight.bits weight_finite
          obtain ⟨amount_decoded, amount_decoded_call, amount_decoded_valid, amount_decoded_value⟩ :=
            decode_signed field.val[iter.count.val]! amount_contract.1.1
          obtain ⟨next_exact, exact_call, exact_size, exact_value⟩ :=
            product_bounded exact iter.count.val prior.exact_size weight_decoded amount_decoded false
              weight_decoded_valid amount_decoded_valid (capacity _ (by omega))
          simp! only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            weight_decoded_call, amount_decoded_call, core.result.Result.map_err, exact_call,
            bind_tc_ok, Bool.false_eq_true, ↓reduceIte, spec_ok, BodyAccount]
          refine ⟨?_, next_count⟩
          refine ⟨?_, ?_, ?_, sum_contract.2, selected_finite, norm_contract.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [next_iter]
          · rw [next_iter]
            exact next_count.symm
          · change next.count.val ≤ field.val.length
            omega
          · simpa only [next_count] using exact_size
          · rw [exact_value, prior.exact_value, weight_decoded_value, amount_decoded_value, next_count]
            simp only [Bool.false_eq_true, ↓reduceIte, exact_succ,
              exact_set_prefix, array_set_same coefficients iter.count (inside.trans_le dimension.2)]
          · have enclosed := norm_contract.2.1
            change productUnits norm.bits + productUnits amount.bits ≤ productUnits next_norm.bits at enclosed
            unfold productUnits at enclosed
            have enlarged : Word.magnitude norm.bits + Word.magnitude amount.bits ≤
                Word.magnitude next_norm.bits := by
              exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.add_mul] using enclosed)
                (Nat.two_pow_pos 1074)
            rw [next_count, prefixNorm, Finset.sum_range_succ]
            exact (Nat.add_le_add_right prior.norm _).trans (by simpa only [amount_contract.2.2.2] using enlarged)
          · rw [next_count, RoundedPrefix]
            refine ⟨value.bits, product_word, ?_, ?_, ?_⟩
            · exact (rounded_congr field coefficients (coefficients.set iter.count weight.bits)
                iter.count.val (fun cell before =>
                  (array_set_other coefficients iter.count cell (by omega) weight.bits).symm) value.bits).mp prior.rounded
            · simpa only [array_set_same coefficients iter.count (inside.trans_le dimension.2),
                weight_bits, amount_bits] using rounded_product
            · simpa only [product_contract.1, sum_contract.1] using rounded_sum
          · intro cell processed
            rw [next_count] at processed
            by_cases earlier : cell.val < iter.count.val
            · obtain ⟨admitted, w, e, called, stored, wf, ef, charged⟩ := prior.coefficients cell earlier
              exact ⟨admitted, w, e, called,
                stored.trans (array_set_other coefficients iter.count cell.val (by omega) weight.bits).symm,
                wf, ef, charged.trans selected_prior⟩
            · have same : cell = iter.count := by scalar_tac
              subst cell
              exact ⟨amount_contract.1, weight, error, weight_call,
                (array_set_same coefficients iter.count (inside.trans_le dimension.2) weight.bits).symm,
                weight_finite, error_finite, selected_error⟩
          · intro cell later bounded
            rw [next_count] at later
            rw [array_set_other coefficients iter.count cell (by omega) weight.bits]
            exact prior.suffix cell (by change iter.count.val ≤ cell; omega) bounded

private theorem loop_spec (field : Slice Std.U64) (state : State)
    (dimension : 3 ≤ field.val.length ∧ field.val.length ≤ 64) (prior : Prefix field state) :
    evaluate_loop state.1 field state.2.1 state.2.2.1 state.2.2.2.1 state.2.2.2.2.1 state.2.2.2.2.2
      ⦃ ReplyAccount field ⦄ := by
  unfold evaluate_loop
  apply loop.spec_decr_nat
    (measure := fun current : State => field.val.length - current.1.count.val)
    (inv := Prefix field)
    (post := ReplyAccount field)
    (body := fun current : State => evaluate_loop.body field current.1 current.2.1 current.2.2.1
      current.2.2.2.1 current.2.2.2.2.1 current.2.2.2.2.2)
    (x := state)
  · rintro ⟨iter, coefficients, value, exact, coefficient_error, norm⟩ valid
    dsimp only
    by_cases inside : iter.count.val < field.val.length
    · obtain ⟨reply, called, contract⟩ := spec_imp_exists
        (active_body field iter coefficients value exact coefficient_error norm dimension valid inside)
      rw [called, spec_ok]
      cases reply with
      | done reply => exact contract
      | cont after =>
        refine ⟨contract.1, ?_⟩
        change field.val.length - after.1.count.val < field.val.length - iter.count.val
        have advanced : after.1.count.val = iter.count.val + 1 := contract.2
        omega
    · have finished : iter.count.val = field.val.length := by
        have counted : iter.count.val ≤ field.val.length := valid.count
        omega
      obtain ⟨reply, called, reading, returned, account⟩ := spec_imp_exists
        (terminal_body field iter coefficients value exact coefficient_error norm dimension valid finished)
      subst reply
      rw [called, spec_ok]
      exact account
  · exact prior

private theorem initial_prefix (field : Slice Std.U64) :
    Prefix field (⟨⟨field, 0⟩, 0#usize⟩, Array.repeat 64#usize 0#u64, FiniteBinary64.ZERO,
      ⟨reference.Register.ZERO 66#usize, reference.Register.ZERO 66#usize⟩,
      UpperBound.ZERO, UpperBound.ZERO) := by
  have zero_finite : FiniteWord UpperBound.ZERO.bits := by
    simpa only [UpperBound.ZERO] using zero_least.1
  refine ⟨rfl, rfl, Nat.zero_le _, zero_operand, zero_finite, zero_finite,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [reference.Register.ZERO]
    change sumSize emptySum ≤ 0 * 2 ^ 4196
    rw [empty_sum_size]
    exact Nat.zero_le _
  · simp only [reference.Register.ZERO]
    change sumValue emptySum = prefixExact field (Array.repeat 64#usize 0#u64) 0
    rw [empty_sum_value]
    simp only [prefixExact, Finset.range_zero, Finset.sum_empty]
  · simp only [UpperBound.ZERO]
    change prefixNorm field 0 ≤ Word.magnitude 0#u64
    simp only [prefixNorm, Finset.range_zero, Finset.sum_empty, Nat.zero_le]
  · simp only [FiniteBinary64.ZERO]
    change RoundedPrefix field (Array.repeat 64#usize 0#u64) 0 0#u64
    rfl
  · intro cell impossible
    change cell.val < 0 at impossible
    omega
  · intro cell _ inside
    change (List.replicate 64 0#u64)[cell]! = 0#u64
    exact List.getElem!_replicate 0#u64 inside

/-- Normal Rust refusals remain available outcomes; successful values carry the complete account. -/
theorem evaluate_spec (field : Slice Std.U64) : evaluate field ⦃ ReplyAccount field ⦄ := by
  by_cases too_small : (Slice.len field).val < 3
  · have refused : Slice.len field < 3#usize := by scalar_tac
    simp only [evaluate, if_pos refused, spec_ok, ReplyAccount]
  · have minimum : ¬Slice.len field < 3#usize := by scalar_tac
    by_cases too_large : 64 < (Slice.len field).val
    · have refused : Slice.len field > 64#usize := by scalar_tac
      simp only [evaluate, if_neg minimum, if_pos refused, spec_ok, ReplyAccount]
    · have maximum : ¬Slice.len field > 64#usize := by scalar_tac
      simp! only [evaluate, if_neg minimum, if_neg maximum, core.slice.Slice.iter,
        core.iter.traits.iterator.Iterator.enumerate.trait_default,
        core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
      exact loop_spec field _ ⟨by scalar_tac, by scalar_tac⟩ (initial_prefix field)

theorem successful_account (field : Slice Std.U64) (reading : Evaluation)
    (actual : evaluate field = ok (.Ok reading)) : Account field reading := by
  have checked := evaluate_spec field
  simpa only [actual, spec_ok, ReplyAccount] using checked

theorem dimension_refused (field : Slice Std.U64)
    (invalid : field.val.length < 3 ∨ 64 < field.val.length) :
    evaluate field = ok (.Err .Dimension) := by
  rcases invalid with small | large
  · have refused : Slice.len field < 3#usize := by scalar_tac
    simp only [evaluate, if_pos refused]
  · by_cases small : Slice.len field < 3#usize
    · simp only [evaluate, if_pos small]
    · have refused : Slice.len field > 64#usize := by scalar_tac
      simp only [evaluate, if_neg small, if_pos refused]

theorem Account.coefficient_enclosure (field : Slice Std.U64) (reading : Evaluation)
    (account : Account field reading) (cell : Std.Usize) (inside : cell.val < field.val.length) :
    FiniteWord reading.coefficients.val[cell.val]! ∧
      Word.magnitude reading.coefficients.val[cell.val]! ≤ 2 ^ 1074 ∧
      TentCoefficient.numerator field.val.length (min cell.val (field.val.length - cell.val)) * 2 ^ 1074 ≤
        (8 * field.val.length) * Word.magnitude reading.coefficients.val[cell.val]! ∧
      (8 * field.val.length) * Word.magnitude reading.coefficients.val[cell.val]! ≤
        TentCoefficient.numerator field.val.length (min cell.val (field.val.length - cell.val)) * 2 ^ 1074 +
          (8 * field.val.length) * Word.magnitude reading.coefficient.bits := by
  obtain ⟨_, weight, error, called, stored, weight_finite, error_finite, charged⟩ := account.coefficients cell inside
  obtain ⟨known_weight, known_error, known_call, _, _, bound, lower, upper⟩ :=
    coefficient_admitted (Slice.len field) cell ⟨account.dimension.1, account.dimension.2, inside⟩
  have same : known_weight = weight ∧ known_error = error := by
    simpa only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] using known_call.symm.trans called
  rcases same with ⟨same_weight, same_error⟩
  subst known_weight
  subst known_error
  have error_bound := magnitude_mono error.bits reading.coefficient.bits error_finite account.coefficient_finite charged
  rw [← stored]
  refine ⟨weight_finite, bound, ?_, ?_⟩
  · simpa using lower
  · have upper' : (8 * field.val.length) * Word.magnitude weight.bits ≤
        TentCoefficient.numerator field.val.length (min cell.val (field.val.length - cell.val)) * 2 ^ 1074 +
          (8 * field.val.length) * Word.magnitude error.bits := by simpa using upper
    exact upper'.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left (8 * field.val.length) error_bound) _)

end Navier.SourceProofs.Arithmetic.ProbeEvaluation

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeEvaluation.evaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeEvaluation.evaluate_spec
/-- info: 'Navier.SourceProofs.Arithmetic.ProbeEvaluation.successful_account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeEvaluation.successful_account
/-- info: 'Navier.SourceProofs.Arithmetic.ProbeEvaluation.dimension_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeEvaluation.dimension_refused
/-- info: 'Navier.SourceProofs.Arithmetic.ProbeEvaluation.Account.coefficient_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeEvaluation.Account.coefficient_enclosure
