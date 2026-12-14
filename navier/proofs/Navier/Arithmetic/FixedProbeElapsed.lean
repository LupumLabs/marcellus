import Navier.Arithmetic.FixedProbeInterval
import Aeneas.Std.RangeIter
import Navier.Arithmetic.ObservationAge

/-! Exact accumulated-age placement into the native upper-bound encoder. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Arithmetic.UpperBoundWrappers
open Navier.SourceProofs.Handoff.Rounding

namespace Navier.SourceProofs.Arithmetic.FixedProbeElapsed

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

private theorem joined_elapsed_digit (previous word low : Std.U64)
    (small : previous.val < 2 ^ 50)
    (shifted : low.val = (word.val * 2 ^ 50) % radix) :
    (previous ||| low).val = previous.val + low.val := by
  have base : radix = 2 ^ 50 * 2 ^ 14 := by rw [← pow_add]
  have multiple : low.val = 2 ^ 50 * (word.val % 2 ^ 14) := by
    rw [shifted, base, Nat.mul_comm word.val (2 ^ 50), Nat.mul_mod_mul_left]
  rw [UScalar.val_or, multiple, Nat.or_comm]
  exact (Nat.two_pow_add_eq_or_of_lt small _).symm.trans (Nat.add_comm _ _)

private theorem elapsed_limb_split (word low high : Std.U64) (index destination : Std.Usize)
    (placed : destination.val = index.val + 16)
    (low_value : low.val = (word.val * 2 ^ 50) % radix)
    (high_value : high.val = word.val / 2 ^ 14) :
    low.val * radix ^ destination.val + high.val * radix ^ (destination.val + 1) =
      word.val * radix ^ index.val * 2 ^ 1074 := by
  have split := Word.scaled_limb_split word.val destination.val 50 (by decide)
  rw [low_value, high_value]
  have exponent : 64 * destination.val + 50 = 64 * index.val + 1074 := by omega
  have power : 2 ^ (64 * index.val + 1074) = radix ^ index.val * 2 ^ 1074 := by
    rw [pow_add, pow_mul]
  rw [show 64 - 50 = 14 by decide, exponent, power] at split
  simpa only [Nat.mul_assoc] using split

/-- All 34 source limbs are shifted exactly by 1074 bits into the 66-limb product-unit lattice. -/
theorem elapsed_upper_loop_spec (magnitude : reference.Register 34#usize) :
    hybrid.reference_episode.fixed_probe.check.elapsed_upper_loop
      { start := 0#usize, «end» := 34#usize } magnitude (Array.repeat 66#usize 0#u64)
      ⦃ returned => value returned.val 66 = denote magnitude * 2 ^ 1074 ⦄ := by
  unfold hybrid.reference_episode.fixed_probe.check.elapsed_upper_loop
  apply loop.spec_decr_nat
    (measure := fun (state : core.ops.range.Range Std.Usize × Array Std.U64 66#usize) =>
      34 - state.1.start.val)
    (inv := fun (state : core.ops.range.Range Std.Usize × Array Std.U64 66#usize) =>
      let iter := state.1
      let words := state.2
      iter.end = 34#usize ∧ iter.start.val ≤ 34 ∧
      value words.val 66 = value magnitude.limbs.val iter.start.val * 2 ^ 1074 ∧
      words.val[iter.start.val + 16]!.val < 2 ^ 50 ∧
      ∀ j, iter.start.val + 17 ≤ j → j < 66 → words.val[j]!.val = 0)
    (post := fun (returned : Array Std.U64 66#usize) =>
      value returned.val 66 = denote magnitude * 2 ^ 1074)
    (body := fun (state : core.ops.range.Range Std.Usize × Array Std.U64 66#usize) =>
      hybrid.reference_episode.fixed_probe.check.elapsed_upper_loop.body magnitude state.1 state.2)
    (x := ({ start := 0#usize, «end» := 34#usize }, Array.repeat 66#usize 0#u64))
  · rintro ⟨iter, words⟩ ⟨last, bound, arithmetic, pending, untouched⟩
    dsimp only at last bound arithmetic pending untouched ⊢
    by_cases inside : iter.start.val < 34
    · obtain ⟨⟨opt, next⟩, iter_call, yielded, advanced, same_end⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec iter (by
          rw [last]
          change iter.start.val < 34
          exact inside))
      rw [yielded] at iter_call
      obtain ⟨destination, placed_call, destination_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := iter.start) (y := 16#usize) (by scalar_tac))
      have destination_nat : destination.val = iter.start.val + 16 := by scalar_tac
      obtain ⟨word, read_word, word_value⟩ := spec_imp_exists
        (Array.index_usize_spec magnitude.limbs iter.start (by scalar_tac))
      have source_digit : magnitude.limbs.val[iter.start.val]!.val = word.val := by
        have within : iter.start.val < magnitude.limbs.val.length := by scalar_tac
        simp only [getElem!_pos magnitude.limbs.val iter.start.val within, word_value]
      obtain ⟨low, left_call, low_value, _⟩ := spec_imp_exists
        (Std.U64.ShiftLeft_spec word 50#usize (by decide))
      have low_nat : low.val = (word.val * 2 ^ 50) % radix := by
        simpa [Nat.shiftLeft_eq, U64.size, U64.numBits, radix] using low_value
      obtain ⟨previous, read_previous, previous_value⟩ := spec_imp_exists
        (Array.index_usize_spec words destination (by scalar_tac))
      have previous_digit : words.val[destination.val]!.val = previous.val := by
        have within : destination.val < words.val.length := by scalar_tac
        simp only [getElem!_pos words.val destination.val within, previous_value]
      have previous_small : previous.val < 2 ^ 50 := by
        simpa only [← destination_nat, previous_digit] using pending
      have joined := joined_elapsed_digit previous word low previous_small low_nat
      obtain ⟨first, first_call, first_value⟩ := spec_imp_exists
        (Array.update_spec words destination (previous ||| low) (by scalar_tac))
      subst first
      obtain ⟨high, right_call, high_value, _⟩ := spec_imp_exists
        (Std.U64.ShiftRight_spec word 14#usize (by decide))
      have high_nat : high.val = word.val / 2 ^ 14 := by
        simpa [Nat.shiftRight_eq_div_pow] using high_value
      have high_small : high.val < 2 ^ 50 := by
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
      have body_call : hybrid.reference_episode.fixed_probe.check.elapsed_upper_loop.body magnitude iter words =
          ok (.cont (next, (words.set destination (previous ||| low)).set upper high)) := by
        unfold hybrid.reference_episode.fixed_probe.check.elapsed_upper_loop.body
        rw [iter_call, bind_tc_ok]
        have quotient : 1074#usize / 64#usize = ok 16#usize := rfl
        have remainder : 1074#usize % 64#usize = ok 50#usize := rfl
        have inverse : 64#usize - 50#usize = ok 14#usize := by
          obtain ⟨result, called, exact_value⟩ := spec_imp_exists
            (Std.Usize.sub_spec (x := 64#usize) (y := 50#usize) (by scalar_tac))
          have same : result = 14#usize := by scalar_tac
          simpa only [same] using called
        change (do
          let a ← reference.Register.impl.limbs magnitude
          let word ← Array.index_usize a iter.start
          let position ← 1074#usize / 64#usize
          let destination ← iter.start + position
          let offset ← 1074#usize % 64#usize
          let low ← word <<< offset
          let previous ← Array.index_usize words destination
          let joined ← lift (previous ||| low)
          let first ← Array.update words destination joined
          let distance ← 64#usize - offset
          let high ← word >>> distance
          let upper ← destination + 1#usize
          let empty ← Array.index_usize first upper
          let joined ← lift (empty ||| high)
          let second ← Array.update first upper joined
          ok (ControlFlow.cont (next, second))) = _
        simp only [limbs_spec, read_word, quotient, remainder, inverse, placed_call,
          left_call, read_previous, first_call, right_call, upper_call, read_upper,
          empty_or, second_call, bind_tc_ok, lift]

      rw [body_call]
      simp only [spec_ok]
      refine ⟨⟨same_end.trans last, by omega, ?_, ?_, ?_⟩, by omega⟩
      · have first_adjust := value_set_adjust words destination (previous ||| low) 66 (by omega) (by decide)
        rw [previous_digit, joined] at first_adjust
        have first_sum : value (words.set destination (previous ||| low)).val 66 =
            value words.val 66 + low.val * radix ^ destination.val := by
          nlinarith only [first_adjust]
        have second_adjust := value_set_adjust (words.set destination (previous ||| low)) upper high 66 (by omega) (by decide)
        rw [first_upper, zero_mul, Nat.add_zero, first_sum, upper_nat] at second_adjust
        have split := elapsed_limb_split word low high iter.start destination destination_nat low_nat high_nat
        rw [advanced, value_succ magnitude.limbs.val iter.start.val, source_digit]
        rw [arithmetic] at second_adjust
        nlinarith only [second_adjust, split]
      · have changed : ((words.set destination (previous ||| low)).set upper high).val[upper.val]! = high := by
          simpa only [Array.getElem!_Nat_eq] using
            Array.getElem!_Nat_set_eq (words.set destination (previous ||| low)) upper upper.val high
              ⟨rfl, by scalar_tac⟩
        have same : next.start.val + 16 = upper.val := by omega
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
          change 34 ≤ iter.start.val
          exact Nat.le_of_not_lt inside))
      rw [yielded, same] at iter_call
      have final_count : iter.start.val = 34 := by omega
      simp! only [hybrid.reference_episode.fixed_probe.check.elapsed_upper_loop.body, iter_call, bind_tc_ok, spec_ok]
      change value words.val 66 = value magnitude.limbs.val 34 * 2 ^ 1074
      simpa only [final_count] using arithmetic
  · have all_zero : ∀ j < 66, (Array.repeat 66#usize 0#u64).val[j]!.val = 0 := by
      intro j within
      rw [Array.repeat_val]
      change (List.replicate 66 (0#u64))[j]!.val = 0
      rw [List.getElem!_replicate]
      · rfl
      · exact within
    dsimp only
    refine ⟨rfl, by decide, ?_, ?_, ?_⟩
    · change value (Array.repeat 66#usize 0#u64).val 66 = value magnitude.limbs.val 0 * 2 ^ 1074
      rw [(value_zero_iff _ _).mpr all_zero, value_zero, zero_mul]
    · simpa only [show (0#usize).val = 0 from rfl, Nat.zero_add, all_zero 16 (by decide)] using
        (Nat.two_pow_pos 50)
    · intro j _ within
      exact all_zero j within

open hybrid.reference_episode.fixed_probe.check
open Navier.SourceProofs.Arithmetic.UpperBoundEnclosure

theorem elapsed_upper_placement (elapsed : reference.Register 34#usize) :
    ∃ numerator, elapsed_upper elapsed = (do
      let result ← reference.observation.upper.UpperBound.from_product_units numerator
      core.result.Result.map_err
        elapsed_upper.closure.Insts.CoreOpsFunctionFnOnceTupleBoundErrorFault result ()) ∧
      denote numerator = denote elapsed * 2 ^ 1074 := by
  obtain ⟨words, placed, exact_value⟩ := spec_imp_exists (elapsed_upper_loop_spec elapsed)
  refine ⟨⟨words⟩, ?_, exact_value⟩
  simp only [elapsed_upper, placed, bind_tc_ok, from_limbs_spec]

theorem elapsed_upper_spec (elapsed : reference.Register 34#usize) :
    elapsed_upper elapsed ⦃ returned =>
      match returned with
      | .Ok bound => LeastUpper (denote elapsed * 2 ^ 1074) bound.bits
      | .Err error => error = .Arithmetic .ElapsedTime ∧
          productUnits reference.observation.upper.MAX_FINITE_BITS < denote elapsed * 2 ^ 1074 ⦄ := by
  obtain ⟨numerator, call, placement⟩ := elapsed_upper_placement elapsed
  obtain ⟨reply, encoded, contract⟩ := UpperBound.from_product_units_spec numerator
  rw [call, encoded, bind_tc_ok]
  rw [placement] at contract
  cases reply with
  | Ok bound =>
    simp only [core.result.Result.map_err]
    exact contract
  | Err error =>
    simp only [core.result.Result.map_err,
      elapsed_upper.closure.Insts.CoreOpsFunctionFnOnceTupleBoundErrorFault.call_once,
      arithmetic, bind_tc_ok]
    exact ⟨rfl, contract.2⟩

theorem elapsed_upper_enclosure (elapsed : reference.Register 34#usize)
    (returned : reference.observation.upper.UpperBound)
    (actual : elapsed_upper elapsed = ok (.Ok returned)) :
    FiniteWord returned.bits ∧ (denote elapsed : ℚ) / 2 ^ 1074 ≤ value returned.bits := by
  obtain ⟨numerator, call, placement⟩ := elapsed_upper_placement elapsed
  rw [call] at actual
  have encoded := FixedProbeInterval.map_error_success _ _ _ actual
  have least := UpperBound.returned_least numerator returned encoded
  refine ⟨least.1, ?_⟩
  have bound := least_upper least
  rw [placement] at bound
  convert bound using 1
  unfold productValue
  push_cast
  norm_num
  ring


theorem elapsed_upper_exact_word (elapsed : reference.Register 34#usize) (word : Std.U64)
    (finite : FiniteWord word) (exact_value : denote elapsed = Word.magnitude word) :
    elapsed_upper elapsed = ok (.Ok ⟨word⟩) := by
  obtain ⟨numerator, call, placement⟩ := elapsed_upper_placement elapsed
  have encoded := UpperBound.exact_product_units numerator word finite (by
    rw [placement, exact_value]; rfl)
  simp! only [call, encoded, bind_tc_ok, core.result.Result.map_err, ↓reduceIte]

theorem elapsed_upper_overflow_iff (elapsed : reference.Register 34#usize) :
    elapsed_upper elapsed = ok (.Err (.Arithmetic .ElapsedTime)) ↔
      Word.magnitude reference.observation.upper.MAX_FINITE_BITS < denote elapsed := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists (elapsed_upper_spec elapsed)
  rw [called]
  cases reply with
  | Ok bound =>
    have bounded := contract.2.1.trans (UpperBoundWrappers.product_units_bounded bound.bits contract.1)
    change denote elapsed * 2 ^ 1074 ≤
      Word.magnitude reference.observation.upper.MAX_FINITE_BITS * 2 ^ 1074 at bounded
    have ordered : denote elapsed ≤ Word.magnitude reference.observation.upper.MAX_FINITE_BITS := by
      by_contra contrary
      have above : Word.magnitude reference.observation.upper.MAX_FINITE_BITS < denote elapsed := by omega
      have strict := Nat.mul_lt_mul_of_pos_right above (Nat.two_pow_pos 1074)
      omega
    constructor
    · intro impossible; cases impossible
    · intro outside; omega
  | Err error =>
    rw [contract.1]
    have outside := contract.2
    change Word.magnitude reference.observation.upper.MAX_FINITE_BITS * 2 ^ 1074 <
      denote elapsed * 2 ^ 1074 at outside
    have strict := (Nat.mul_lt_mul_right (Nat.two_pow_pos 1074)).mp outside
    exact ⟨fun _ => strict, fun _ => rfl⟩

theorem actual_age_enclosure (now cut : reference.history.ElapsedTime)
    (age : reference.Register 34#usize) (returned : reference.observation.upper.UpperBound)
    (aged : reference.history.delay.ElapsedTime.age_since now cut = ok (some age))
    (encoded : elapsed_upper age = ok (.Ok returned)) :
    denote cut ≤ denote now ∧ FiniteWord returned.bits ∧
      (denote now : ℚ) / 2 ^ 1074 - (denote cut : ℚ) / 2 ^ 1074 ≤ value returned.bits := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists (ObservationAge.age_since_spec now cut)
  have same := Result.ok.inj (called.symm.trans aged)
  rw [same] at contract
  obtain ⟨ordered, exact_age⟩ := contract
  obtain ⟨finite, enclosed⟩ := elapsed_upper_enclosure age returned encoded
  refine ⟨ordered, finite, ?_⟩
  have cast_age : (denote age : ℚ) + (denote cut : ℚ) = (denote now : ℚ) := by
    exact_mod_cast exact_age
  have age_value : (denote now : ℚ) / 2 ^ 1074 - (denote cut : ℚ) / 2 ^ 1074 =
      (denote age : ℚ) / 2 ^ 1074 := by rw [← cast_age]; ring
  simpa only [age_value] using enclosed

theorem zero_age_exact (elapsed : reference.Register 34#usize)
    (returned : reference.observation.upper.UpperBound) (zero : denote elapsed = 0)
    (actual : elapsed_upper elapsed = ok (.Ok returned)) : returned.bits = 0#u64 := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists (elapsed_upper_spec elapsed)
  have same := Result.ok.inj (called.symm.trans actual)
  rw [same, zero, zero_mul] at contract
  apply UScalar.eq_of_val_eq
  change returned.bits.val = 0
  by_contra nonzero
  have positive : (0#u64).val < returned.bits.val := by change 0 < returned.bits.val; omega
  have impossible := contract.2.2 (0#u64) (by unfold FiniteWord; decide) positive
  omega

end Navier.SourceProofs.Arithmetic.FixedProbeElapsed

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeElapsed.elapsed_upper_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeElapsed.elapsed_upper_loop_spec

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeElapsed.elapsed_upper_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeElapsed.elapsed_upper_enclosure

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeElapsed.elapsed_upper_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeElapsed.elapsed_upper_spec

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeElapsed.actual_age_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeElapsed.actual_age_enclosure

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeElapsed.zero_age_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeElapsed.zero_age_exact

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeElapsed.elapsed_upper_exact_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeElapsed.elapsed_upper_exact_word

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeElapsed.elapsed_upper_overflow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeElapsed.elapsed_upper_overflow_iff
