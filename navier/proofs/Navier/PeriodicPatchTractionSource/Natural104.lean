import Navier.PeriodicPatchTractionSource.SharedArithmetic

/-! Scalar and abstract-array contacts for the two-limb constructor. Keep
scalar rewriting outside a context containing a concrete 104-element array. -/

open Aeneas Aeneas.Std Result WP NavierPeriodicPatchTractionSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Accumulation Navier.SourceProofs.Tolerance

namespace Navier.PeriodicPatchTractionSource.Natural104

open SharedArithmetic (natDenote intDenote intDenote_eq signed Normalized)
open cartesian.stokes3.stress.patch.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem low_word_value (word : U128) :
    (UScalar.cast .U64 word).val = word.val % radix := by
  simpa only [UScalarTy.U64_numBits_eq] using UScalar.cast_val_eq .U64 word

theorem scalar_split (word : U128) :
    ∃ shifted, word >>> 64#i32 = ok shifted ∧
      (UScalar.cast .U64 word).val + (UScalar.cast .U64 shifted).val * radix = word.val := by
  obtain ⟨shifted,called,shift_value,_⟩ := spec_imp_exists
    (Std.U128.ShiftRight_IScalar_spec word 64#i32 (by decide) (by decide))
  have shifted_value : shifted.val = word.val / radix := by
    simpa only [Nat.shiftRight_eq_div_pow, show (64#i32).toNat = 64 by decide] using shift_value
  have bound : word.val < 2 ^ 128 := by
    simpa only [UScalarTy.U128_numBits_eq] using word.hBounds
  have shifted_bound : shifted.val < 2 ^ 64 := by
    rw [shifted_value]
    change word.val / 2 ^ 64 < 2 ^ 64
    omega
  have high_value : (UScalar.cast .U64 shifted).val = shifted.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    simpa only [UScalarTy.U64_numBits_eq] using shifted_bound
  refine ⟨shifted,called,?_⟩
  rw [low_word_value,high_value,shifted_value]
  simpa only [Nat.mul_comm] using Nat.mod_add_div word.val radix

theorem two_digit_value {N : Usize} (words : Array U64 N) (low high : U64)
    (width : 2 ≤ N.val) (zero : value words.val N.val = 0) :
    value ((words.set 0#usize low).set 1#usize high).val N.val = low.val + high.val * radix := by
  have zero_first : words.val[0]!.val = 0 :=
    (value_zero_iff words.val N.val).mp zero 0 (by omega)
  have zero_second : words.val[1]!.val = 0 :=
    (value_zero_iff words.val N.val).mp zero 1 (by omega)
  have preserved : (words.set 0#usize low).val[1]! = words.val[1]! := by
    simpa only [Array.getElem!_Nat_eq] using
      Array.getElem!_Nat_set_ne words 0#usize 1 low (by decide)
  have changed_zero : (words.set 0#usize low).val[1]!.val = 0 := by
    rw [preserved,zero_second]
  have first := value_set_weight words 0#usize low N.val (by change 0 < N.val; omega) (Nat.le_refl _)
  change value (words.set 0#usize low).val N.val + words.val[0]!.val * radix ^ 0 =
    value words.val N.val + low.val * radix ^ 0 at first
  have first_value : value (words.set 0#usize low).val N.val = low.val := by
    simpa only [zero_first,zero,pow_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add] using first
  have second := value_set_weight (words.set 0#usize low) 1#usize high N.val
    (by change 1 < N.val; omega) (Nat.le_refl _)
  change value ((words.set 0#usize low).set 1#usize high).val N.val +
    (words.set 0#usize low).val[1]!.val * radix ^ 1 =
      value (words.set 0#usize low).val N.val + high.val * radix ^ 1 at second
  simpa only [changed_zero,pow_one,Nat.zero_mul,Nat.add_zero,first_value] using second

theorem update_call {N : Usize} (words : Array U64 N) (index : Usize) (word : U64)
    (within : index.val < words.length) :
    Array.update words index word = ok (words.set index word) := by
  obtain ⟨updated,called,equation⟩ := spec_imp_exists (Array.update_spec words index word within)
  simpa only [equation] using called

theorem natural_call (word shifted : U128) (shifted_call : word >>> 64#i32 = ok shifted) :
    Integer.natural word = ok { negative := false, magnitude := ⟨
      ((Array.repeat 104#usize 0#u64).set 0#usize (UScalar.cast .U64 word)).set
        1#usize (UScalar.cast .U64 shifted)⟩ } := by
  let initial : Array U64 104#usize := Array.repeat 104#usize 0#u64
  let first := initial.set 0#usize (UScalar.cast .U64 word)
  have first_call : Array.update initial 0#usize (UScalar.cast .U64 word) = ok first := by
    apply update_call
    change (0#usize).val < initial.val.length
    rw [initial.property]
    decide
  have second_call : Array.update first 1#usize (UScalar.cast .U64 shifted) =
      ok (first.set 1#usize (UScalar.cast .U64 shifted)) := by
    apply update_call
    change (1#usize).val < first.val.length
    rw [first.property]
    decide
  unfold Integer.natural
  change (do
    let first ← Array.update initial 0#usize (UScalar.cast .U64 word)
    let shifted ← word >>> 64#i32
    let second ← Array.update first 1#usize (UScalar.cast .U64 shifted)
    let register ← reference.Register.from_limbs second
    ok ({ negative := false, magnitude := register } : Integer)) = _
  rw [first_call,bind_tc_ok,shifted_call,bind_tc_ok,second_call,bind_tc_ok]
  rfl

theorem natural_spec (word : U128) :
    Integer.natural word ⦃ output =>
      intDenote output = (word.val : ℤ) ∧ natDenote output.magnitude = word.val ∧ Normalized output ⦄ := by
  obtain ⟨shifted,shifted_call,scalar_value⟩ := scalar_split word
  have zero : value (Array.repeat 104#usize 0#u64).val (104#usize).val = 0 :=
    value_repeat_zero (N := 104#usize) _ (Nat.le_refl _)
  have words_value := two_digit_value (Array.repeat 104#usize 0#u64)
    (UScalar.cast .U64 word) (UScalar.cast .U64 shifted) (by decide) zero
  have magnitude := words_value.trans scalar_value
  rw [natural_call word shifted shifted_call,spec_ok]
  change signed false (value _ (104#usize).val) = (word.val : ℤ) ∧
    value _ (104#usize).val = word.val ∧ _
  refine ⟨?_,magnitude,?_⟩
  · change (value _ (104#usize).val : ℤ) = _
    exact_mod_cast magnitude
  · intro _
    rfl

end Navier.PeriodicPatchTractionSource.Natural104
