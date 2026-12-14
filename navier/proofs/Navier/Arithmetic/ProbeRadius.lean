import Navier.Arithmetic.UpperBoundWrappers
import Aeneas.Std.RangeIter

/-! Exact placement and mutable overflow behavior of the source fixed-probe radius helper. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Arithmetic.UpperBoundWrappers
open Navier.SourceProofs.Handoff.Rounding

namespace Navier.SourceProofs.Arithmetic.ProbeRadius

set_option exponentiation.threshold 16384

private theorem value_set_adjust {N : Std.Usize} (words : Array Std.U64 N)
    (index : Std.Usize) (replacement : Std.U64) (count : Nat)
    (inside : index.val < count) (bounded : count ≤ N.val) :
    value (words.set index replacement).val count + words.val[index.val]!.val * radix ^ index.val =
      value words.val count + replacement.val * radix ^ index.val := by
  induction count with
  | zero => omega
  | succ count ih =>
    by_cases last : index.val = count
    · rw [← last, value_set_next _ _ _ (by omega), value_succ]
      omega
    · have earlier : index.val < count := by omega
      have unchanged : (words.set index replacement).val[count]! = words.val[count]! := by
        simpa only [Array.getElem!_Nat_eq] using
          Array.getElem!_Nat_set_ne words index count replacement (by omega)
      rw [value_succ, value_succ, unchanged]
      have before := ih earlier (by omega)
      omega

private theorem joined_radius_digit (previous word low : Std.U64)
    (small : previous.val < 2 ^ 37)
    (shifted : low.val = (word.val * 2 ^ 37) % radix) :
    (previous ||| low).val = previous.val + low.val := by
  have base : radix = 2 ^ 37 * 2 ^ 27 := by rw [← pow_add]
  have multiple : low.val = 2 ^ 37 * (word.val % 2 ^ 27) := by
    rw [shifted, base, Nat.mul_comm word.val (2 ^ 37), Nat.mul_mod_mul_left]
  rw [UScalar.val_or, multiple, Nat.or_comm]
  exact (Nat.two_pow_add_eq_or_of_lt small _).symm.trans (Nat.add_comm _ _)

private theorem radius_limb_split (word low high : Std.U64) (index destination : Std.Usize)
    (placed : destination.val = index.val + 33)
    (low_value : low.val = (word.val * 2 ^ 37) % radix)
    (high_value : high.val = word.val / 2 ^ 27) :
    low.val * radix ^ destination.val + high.val * radix ^ (destination.val + 1) =
      word.val * radix ^ index.val * 2 ^ 2149 := by
  have split := Word.scaled_limb_split word.val destination.val 37 (by decide)
  rw [low_value, high_value]
  have exponent : 64 * destination.val + 37 = 64 * index.val + 2149 := by omega
  have power : 2 ^ (64 * index.val + 2149) = radix ^ index.val * 2 ^ 2149 := by
    rw [pow_add, pow_mul]
  rw [show 64 - 37 = 27 by decide, exponent, power] at split
  simpa only [Nat.mul_assoc] using split

/-- All 66 source limbs are shifted exactly by 2149 bits into the 132-limb radius lattice. -/
theorem add_radius_loop_spec (magnitude : reference.Register 66#usize) :
    reference.observation.probe.add_radius_loop
      { start := 0#usize, «end» := 66#usize } magnitude (Array.repeat 132#usize 0#u64)
      ⦃ returned => value returned.val 132 = denote magnitude * 2 ^ 2149 ⦄ := by
  unfold reference.observation.probe.add_radius_loop
  apply loop.spec_decr_nat
    (measure := fun (state : core.ops.range.Range Std.Usize × Array Std.U64 132#usize) =>
      66 - state.1.start.val)
    (inv := fun (state : core.ops.range.Range Std.Usize × Array Std.U64 132#usize) =>
      let iter := state.1
      let words := state.2
      iter.end = 66#usize ∧ iter.start.val ≤ 66 ∧
      value words.val 132 = value magnitude.limbs.val iter.start.val * 2 ^ 2149 ∧
      words.val[iter.start.val + 33]!.val < 2 ^ 37 ∧
      ∀ j, iter.start.val + 34 ≤ j → j < 132 → words.val[j]!.val = 0)
    (post := fun (returned : Array Std.U64 132#usize) =>
      value returned.val 132 = denote magnitude * 2 ^ 2149)
    (body := fun (state : core.ops.range.Range Std.Usize × Array Std.U64 132#usize) =>
      reference.observation.probe.add_radius_loop.body magnitude state.1 state.2)
    (x := ({ start := 0#usize, «end» := 66#usize }, Array.repeat 132#usize 0#u64))
  · rintro ⟨iter, words⟩ ⟨last, bound, arithmetic, pending, untouched⟩
    dsimp only at last bound arithmetic pending untouched ⊢
    by_cases inside : iter.start.val < 66
    · obtain ⟨⟨opt, next⟩, iter_call, yielded, advanced, same_end⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec iter (by
          rw [last]
          change iter.start.val < 66
          exact inside))
      rw [yielded] at iter_call
      obtain ⟨destination, placed_call, destination_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := iter.start) (y := 33#usize) (by scalar_tac))
      have destination_nat : destination.val = iter.start.val + 33 := by scalar_tac
      obtain ⟨word, read_word, word_value⟩ := spec_imp_exists
        (Array.index_usize_spec magnitude.limbs iter.start (by scalar_tac))
      have source_digit : magnitude.limbs.val[iter.start.val]!.val = word.val := by
        have within : iter.start.val < magnitude.limbs.val.length := by scalar_tac
        simp only [getElem!_pos magnitude.limbs.val iter.start.val within, word_value]
      obtain ⟨low, left_call, low_value, _⟩ := spec_imp_exists
        (Std.U64.ShiftLeft_IScalar_spec word 37#i32 (by decide) (by decide))
      have low_nat : low.val = (word.val * 2 ^ 37) % radix := by
        simpa [Nat.shiftLeft_eq, U64.size, U64.numBits, radix] using low_value
      obtain ⟨previous, read_previous, previous_value⟩ := spec_imp_exists
        (Array.index_usize_spec words destination (by scalar_tac))
      have previous_digit : words.val[destination.val]!.val = previous.val := by
        have within : destination.val < words.val.length := by scalar_tac
        simp only [getElem!_pos words.val destination.val within, previous_value]
      have previous_small : previous.val < 2 ^ 37 := by
        simpa only [← destination_nat, previous_digit] using pending
      have joined := joined_radius_digit previous word low previous_small low_nat
      obtain ⟨first, first_call, first_value⟩ := spec_imp_exists
        (Array.update_spec words destination (previous ||| low) (by scalar_tac))
      subst first
      obtain ⟨high, right_call, high_value, _⟩ := spec_imp_exists
        (Std.U64.ShiftRight_IScalar_spec word 27#i32 (by decide) (by decide))
      have high_nat : high.val = word.val / 2 ^ 27 := by
        simpa [Nat.shiftRight_eq_div_pow] using high_value
      have high_small : high.val < 2 ^ 37 := by
        rw [high_nat]
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
        have word_bound : word.val < 2 ^ 64 := word.bv.isLt
        simpa only [← pow_add] using word_bound
      obtain ⟨upper, upper_call, upper_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := destination) (y := 1#usize) (by scalar_tac))
      have upper_nat : upper.val = destination.val + 1 := by scalar_tac
      have first_upper : (words.set destination (previous ||| low)).val[upper.val]!.val = 0 := by
        have same : (words.set destination (previous ||| low)).val[upper.val]! = words.val[upper.val]! := by
          simpa only [Array.getElem!_Nat_eq] using
            Array.getElem!_Nat_set_ne words destination upper.val (previous ||| low) (by omega)
        rw [same]
        exact untouched upper.val (by omega) (by omega)
      obtain ⟨empty, read_upper, empty_value⟩ := spec_imp_exists
        (Array.index_usize_spec (words.set destination (previous ||| low)) upper (by scalar_tac))
      have empty_zero : empty = 0#u64 := by
        have within : upper.val < (words.set destination (previous ||| low)).val.length := by scalar_tac
        have digit : (words.set destination (previous ||| low)).val[upper.val]!.val = empty.val := by
          simp only [getElem!_pos (words.set destination (previous ||| low)).val upper.val within,
            empty_value]
        scalar_tac
      obtain ⟨second, second_call, second_value⟩ := spec_imp_exists
        (Array.update_spec (words.set destination (previous ||| low)) upper (empty ||| high) (by scalar_tac))
      subst second
      have empty_or : empty ||| high = high := by
        rw [empty_zero]
        apply UScalar.eq_of_val_eq
        rw [UScalar.val_or]
        exact Nat.zero_or _
      rw [empty_or] at second_call
      have body_call : reference.observation.probe.add_radius_loop.body magnitude iter words =
          ok (.cont (next, (words.set destination (previous ||| low)).set upper high)) := by
        unfold reference.observation.probe.add_radius_loop.body
        rw [iter_call, bind_tc_ok]
        change (do
          let destination ← iter.start + 33#usize
          let a ← reference.Register.impl.limbs magnitude
          let word ← Array.index_usize a iter.start
          let low ← word <<< 37#i32
          let previous ← Array.index_usize words destination
          let first ← Array.update words destination (previous ||| low)
          let word ← Array.index_usize a iter.start
          let high ← word >>> 27#i32
          let upper ← destination + 1#usize
          let empty ← Array.index_usize first upper
          let second ← Array.update first upper (empty ||| high)
          ok (ControlFlow.cont (next, second))) = _
        simp only [placed_call, limbs_spec, read_word, left_call, read_previous, first_call,
          right_call, upper_call, read_upper, empty_or, second_call, bind_tc_ok]
      rw [body_call]
      simp only [spec_ok]
      refine ⟨⟨same_end.trans last, by omega, ?_, ?_, ?_⟩, by omega⟩
      · have first_adjust := value_set_adjust words destination (previous ||| low) 132 (by omega) (by decide)
        rw [previous_digit, joined] at first_adjust
        have first_sum : value (words.set destination (previous ||| low)).val 132 =
            value words.val 132 + low.val * radix ^ destination.val := by
          nlinarith only [first_adjust]
        have second_adjust := value_set_adjust (words.set destination (previous ||| low)) upper high 132 (by omega) (by decide)
        rw [first_upper, zero_mul, Nat.add_zero, first_sum, upper_nat] at second_adjust
        have split := radius_limb_split word low high iter.start destination destination_nat low_nat high_nat
        rw [advanced, value_succ magnitude.limbs.val iter.start.val, source_digit]
        rw [arithmetic] at second_adjust
        nlinarith only [second_adjust, split]
      · have changed : ((words.set destination (previous ||| low)).set upper high).val[upper.val]! = high := by
          simpa only [Array.getElem!_Nat_eq] using
            Array.getElem!_Nat_set_eq (words.set destination (previous ||| low)) upper upper.val high
              ⟨rfl, by scalar_tac⟩
        have same : next.start.val + 33 = upper.val := by omega
        rw [same, changed]
        exact high_small
      · intro j after within
        have after_second : ((words.set destination (previous ||| low)).set upper high).val[j]! =
            (words.set destination (previous ||| low)).val[j]! := by
          simpa only [Array.getElem!_Nat_eq] using
            Array.getElem!_Nat_set_ne (words.set destination (previous ||| low)) upper j high (by omega)
        have after_first : (words.set destination (previous ||| low)).val[j]! = words.val[j]! := by
          simpa only [Array.getElem!_Nat_eq] using
            Array.getElem!_Nat_set_ne words destination j (previous ||| low) (by omega)
        rw [after_second, after_first]
        exact untouched j (by omega) within
    · obtain ⟨⟨opt, next⟩, iter_call, yielded, same⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_none_spec iter (by
          rw [last]
          change 66 ≤ iter.start.val
          exact Nat.le_of_not_lt inside))
      rw [yielded, same] at iter_call
      have final_count : iter.start.val = 66 := by omega
      simp! only [reference.observation.probe.add_radius_loop.body, iter_call, bind_tc_ok, spec_ok]
      change value words.val 132 = value magnitude.limbs.val 66 * 2 ^ 2149
      simpa only [final_count] using arithmetic
  · have all_zero : ∀ j < 132, (Array.repeat 132#usize 0#u64).val[j]!.val = 0 := by
      intro j within
      rw [Array.repeat_val]
      change (List.replicate 132 (0#u64))[j]!.val = 0
      rw [List.getElem!_replicate]
      · rfl
      · exact within
    dsimp only
    refine ⟨rfl, by decide, ?_, ?_, ?_⟩
    · change value (Array.repeat 132#usize 0#u64).val 132 = value magnitude.limbs.val 0 * 2 ^ 2149
      rw [(value_zero_iff _ _).mpr all_zero, value_zero, zero_mul]
    · simpa only [show (0#usize).val = 0 from rfl, Nat.zero_add, all_zero 33 (by decide)] using
        (Nat.two_pow_pos 37)
    · intro j _ within
      exact all_zero j within

def contribution (value : reference.observation.upper.UpperBound) : Nat :=
  Word.magnitude value.bits * 2 ^ 3223

private theorem decoded_radius_call (radius : reference.Register 132#usize)
    (value : reference.observation.upper.UpperBound) (decoded : binary64.Nonnegative)
    (decoded_call : binary64.Nonnegative.from_bits value.bits = ok (.Ok decoded))
    (valid : MagnitudeValid decoded) (word_value : scaledMagnitude decoded = Word.magnitude value.bits) :
    ∃ (carry : Bool) (next : reference.Register 132#usize),
      reference.observation.probe.add_radius radius value =
      ok (if carry then (.Err .Overflow, next) else (.Ok (), next)) ∧
      denote next + carry.toNat * radix ^ 132 = denote radius + contribution value := by
  obtain ⟨magnitude, product_call, product_value⟩ := spec_imp_exists
    (product_spec decoded one valid one_valid)
  obtain ⟨words, placement_call, placement_value⟩ := spec_imp_exists (add_radius_loop_spec magnitude)
  let shifted : reference.Register 132#usize := ⟨words⟩
  have shifted_value : denote shifted = contribution value := by
    change Navier.SourceProofs.Inventory.value words.val 132 = Word.magnitude value.bits * 2 ^ 3223
    rw [product_value, one_magnitude, word_value, Nat.mul_assoc, ← pow_add] at placement_value
    exact placement_value
  obtain ⟨⟨carry, next⟩, addition_call, addition_value⟩ := spec_imp_exists
    (overflowing_add_spec radius shifted)
  refine ⟨carry, next, ?_, ?_⟩
  · unfold reference.observation.probe.add_radius
    simp! only [bits_spec, decoded_call, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, one_call, product_call,
      placement_call, from_limbs_spec, bind_tc_ok, ↓reduceIte]
    change (do
      let (carry, next) ← reference.Register.overflowing_add radius shifted
      if carry then ok (core.result.Result.Err reference.observation.upper.BoundError.Overflow, next)
      else ok (core.result.Result.Ok (), next)) = _
    rw [addition_call, bind_tc_ok]
    cases carry <;> rfl
  · change denote next + carry.toNat * radix ^ 132 = denote radius + denote shifted at addition_value
    rw [shifted_value] at addition_value
    exact addition_value

/-- Invalid stored words return the Rust error and retain the input radius. -/
theorem add_radius_invalid_word (radius : reference.Register 132#usize)
    (value : reference.observation.upper.UpperBound) (invalid : ¬Word.Admitted value.bits) :
    reference.observation.probe.add_radius radius value = ok (.Err .InvalidWord, radius) := by
  obtain ⟨returned, decoded_call, contract⟩ := spec_imp_exists (Word.from_bits_spec value.bits)
  rw [← decoder_shared] at decoded_call
  cases returned with
  | Ok decoded => exact False.elim (invalid contract.1)
  | Err error =>
    cases error <;>
      simp! only [reference.observation.probe.add_radius, bits_spec, decoded_call,
        core.result.Result.map_err,
        reference.observation.probe.add_radius.closure.Insts.CoreOpsFunctionFnOnceTupleInvalidWordBoundError,
        reference.observation.probe.add_radius.closure.Insts.CoreOpsFunctionFnOnceTupleInvalidWordBoundError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok,
        Bool.false_eq_true, ↓reduceIte]

/- Classify the carry over an arbitrary capacity, avoiding expansion of the 8448-bit constant. -/
private theorem addition_result_contract (capacity total result : Nat) (carry : Bool)
    (bounded : result < capacity) (arithmetic : result + carry.toNat * capacity = total) :
    result = total % capacity ∧
      (if carry then
        (core.result.Result.Err reference.observation.upper.BoundError.Overflow :
          core.result.Result Unit reference.observation.upper.BoundError)
      else .Ok ()) = if total < capacity then .Ok () else .Err .Overflow := by
  have wrapped : result = total % capacity := by
    rw [← arithmetic, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt bounded]
  cases carry with
  | false =>
    simp only [Bool.toNat_false, zero_mul, Nat.add_zero] at arithmetic
    have fits : total < capacity := arithmetic ▸ bounded
    simp only [Bool.false_eq_true, ↓reduceIte, if_pos fits]
    exact ⟨wrapped, trivial⟩
  | true =>
    simp only [Bool.toNat_true, one_mul] at arithmetic
    have exhausted : ¬total < capacity :=
      Nat.not_lt_of_ge (arithmetic ▸ Nat.le_add_left capacity result)
    simp only [↓reduceIte, if_neg exhausted]
    exact ⟨wrapped, trivial⟩

/-- Decoding, exact product placement, and actual mutable addition all return normally. -/
theorem add_radius_admitted_spec (radius : reference.Register 132#usize)
    (value : reference.observation.upper.UpperBound) (admitted : Word.Admitted value.bits) :
    reference.observation.probe.add_radius radius value ⦃ returned =>
      denote returned.2 = (denote radius + contribution value) % radix ^ 132 ∧
      returned.1 = if denote radius + contribution value < radix ^ 132
        then .Ok () else .Err .Overflow ⦄ := by
  obtain ⟨returned, decoded_call, contract⟩ := spec_imp_exists (Word.from_bits_spec value.bits)
  rw [← decoder_shared] at decoded_call
  cases returned with
  | Err error =>
    cases error with
    | Nonfinite => have finite := admitted.1; omega
    | Negative =>
      rcases admitted.2 with sign | ⟨exponent, fraction⟩
      · exact False.elim (contract.2.1 sign)
      · rcases contract.2.2 with exponent_ne | fraction_ne
        · exact False.elim (exponent_ne exponent)
        · exact False.elim (fraction_ne fraction)
  | Ok decoded =>
    obtain ⟨carry, next, actual, arithmetic⟩ := decoded_radius_call radius value decoded
      decoded_call contract.2.2 contract.2.1
    have bounded : denote next < radix ^ 132 := denote_bound next
    have result := addition_result_contract (radix ^ 132) (denote radius + contribution value)
      (denote next) carry bounded arithmetic
    rw [actual]
    cases carry <;> exact result

/-- Every stored input returns an ordinary Rust result, with each possible error kept explicit. -/
theorem add_radius_spec (radius : reference.Register 132#usize)
    (value : reference.observation.upper.UpperBound) :
    reference.observation.probe.add_radius radius value ⦃ returned =>
      match returned.1 with
      | .Ok _ => Word.Admitted value.bits ∧
          denote returned.2 = denote radius + contribution value ∧
          denote radius + contribution value < radix ^ 132
      | .Err error =>
          (error = .InvalidWord ∧ ¬Word.Admitted value.bits ∧ returned.2 = radius) ∨
          (error = .Overflow ∧ Word.Admitted value.bits ∧
            denote returned.2 = (denote radius + contribution value) % radix ^ 132 ∧
            radix ^ 132 ≤ denote radius + contribution value) ⦄ := by
  by_cases admitted : Word.Admitted value.bits
  · obtain ⟨⟨status, next⟩, actual, wrapped, outcome⟩ := spec_imp_exists
      (add_radius_admitted_spec radius value admitted)
    dsimp only at wrapped outcome
    by_cases fits : denote radius + contribution value < radix ^ 132
    · rw [if_pos fits] at outcome
      rw [outcome] at actual
      rw [actual]
      exact ⟨admitted, wrapped.trans (Nat.mod_eq_of_lt fits), fits⟩
    · rw [if_neg fits] at outcome
      rw [outcome] at actual
      rw [actual]
      exact Or.inr ⟨rfl, admitted, wrapped, Nat.le_of_not_lt fits⟩
  · rw [add_radius_invalid_word radius value admitted]
    exact Or.inl ⟨rfl, admitted, rfl⟩

/-- `InvalidWord` and `Overflow` are Rust refusals inside outer Aeneas `ok`. -/
theorem add_radius_returns (radius : reference.Register 132#usize)
    (value : reference.observation.upper.UpperBound) :
    ∃ returned, reference.observation.probe.add_radius radius value = ok returned := by
  obtain ⟨returned, actual, _⟩ := spec_imp_exists (add_radius_spec radius value)
  exact ⟨returned, actual⟩

/-- Canonical finite bounds contribute their binary64 lattice magnitude times `2^3223`. -/
theorem add_radius_finite_spec (radius : reference.Register 132#usize)
    (value : reference.observation.upper.UpperBound) (finite : FiniteWord value.bits) :
    reference.observation.probe.add_radius radius value ⦃ returned =>
      denote returned.2 = (denote radius + Word.magnitude value.bits * 2 ^ 3223) % 2 ^ (64 * 132) ∧
      returned.1 = if denote radius + Word.magnitude value.bits * 2 ^ 3223 < 2 ^ (64 * 132)
        then .Ok () else .Err .Overflow ⦄ := by
  have capacity : radix ^ 132 = 2 ^ (64 * 132) := (pow_mul _ _ _).symm
  simpa only [contribution, capacity] using
    add_radius_admitted_spec radius value (finite_admitted value.bits finite)

theorem add_radius_success (radius : reference.Register 132#usize)
    (value : reference.observation.upper.UpperBound) (finite : FiniteWord value.bits)
    (fits : denote radius + contribution value < radix ^ 132) :
    ∃ next, reference.observation.probe.add_radius radius value = ok (.Ok (), next) ∧
      denote next = denote radius + contribution value := by
  obtain ⟨⟨returned, next⟩, actual, arithmetic, outcome⟩ := spec_imp_exists
    (add_radius_admitted_spec radius value (finite_admitted value.bits finite))
  dsimp only at arithmetic outcome
  rw [if_pos fits] at outcome
  rw [outcome] at actual
  exact ⟨next, actual, arithmetic.trans (Nat.mod_eq_of_lt fits)⟩

/-- Overflow retains the wrapped working radius produced by `overflowing_add`. -/
theorem add_radius_overflow (radius : reference.Register 132#usize)
    (value : reference.observation.upper.UpperBound) (finite : FiniteWord value.bits)
    (exhausted : radix ^ 132 ≤ denote radius + contribution value) :
    ∃ next, reference.observation.probe.add_radius radius value = ok (.Err .Overflow, next) ∧
      denote next = (denote radius + contribution value) % radix ^ 132 := by
  obtain ⟨⟨returned, next⟩, actual, arithmetic, outcome⟩ := spec_imp_exists
    (add_radius_admitted_spec radius value (finite_admitted value.bits finite))
  dsimp only at arithmetic outcome
  rw [if_neg (Nat.not_lt_of_ge exhausted)] at outcome
  rw [outcome] at actual
  exact ⟨next, actual, arithmetic⟩

theorem zero_radius_input (radius : reference.Register 132#usize) :
    ∃ next, reference.observation.probe.add_radius radius reference.observation.upper.UpperBound.ZERO =
      ok (.Ok (), next) ∧ denote next = denote radius := by
  have finite : FiniteWord reference.observation.upper.UpperBound.ZERO.bits := by
    unfold FiniteWord reference.observation.upper.UpperBound.ZERO
    change (0 : Nat) ≤ 9218868437227405311
    decide
  have zero : contribution reference.observation.upper.UpperBound.ZERO = 0 := by
    rw [contribution]
    have zero_word : Word.magnitude reference.observation.upper.UpperBound.ZERO.bits = 0 := by
      unfold reference.observation.upper.UpperBound.ZERO Word.magnitude Word.exponent Word.fraction
      rfl
    rw [zero_word, zero_mul]
  have bound := denote_bound radius
  change denote radius < radix ^ 132 at bound
  have fits : denote radius + contribution reference.observation.upper.UpperBound.ZERO < radix ^ 132 := by
    rw [zero, Nat.add_zero]
    exact bound
  obtain ⟨next, actual, magnitude⟩ := add_radius_success radius reference.observation.upper.UpperBound.ZERO finite fits
  rw [zero, Nat.add_zero] at magnitude
  exact ⟨next, actual, magnitude⟩

theorem negative_one_refusal (radius : reference.Register 132#usize) :
    reference.observation.probe.add_radius radius ⟨13830554455654793216#u64⟩ =
      ok (.Err .InvalidWord, radius) :=
  add_radius_invalid_word radius ⟨13830554455654793216#u64⟩ (by
    unfold Word.Admitted Word.exponent Word.fraction
    decide)

end Navier.SourceProofs.Arithmetic.ProbeRadius

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeRadius.add_radius_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeRadius.add_radius_loop_spec

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeRadius.add_radius_invalid_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeRadius.add_radius_invalid_word

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeRadius.add_radius_admitted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeRadius.add_radius_admitted_spec

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeRadius.add_radius_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeRadius.add_radius_spec

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeRadius.add_radius_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeRadius.add_radius_returns

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeRadius.add_radius_finite_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeRadius.add_radius_finite_spec

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeRadius.add_radius_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeRadius.add_radius_success

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeRadius.add_radius_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeRadius.add_radius_overflow

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeRadius.zero_radius_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeRadius.zero_radius_input

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeRadius.negative_one_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeRadius.negative_one_refusal
