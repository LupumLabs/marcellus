import Navier.Arithmetic.Register
import Mathlib.Data.Nat.Log

/-! The highest-bit scan keeps its coordinate split until a caller supplies a width bound. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory

namespace Navier.SourceProofs.Arithmetic

def HighestBit (number width : Nat) : Option reference.BitPosition → Prop
  | none => number = 0
  | some position => position.limb.val < width ∧ position.bit.val < 64 ∧
      2 ^ (64 * position.limb.val + position.bit.val) ≤ number ∧
      number < 2 ^ (64 * position.limb.val + position.bit.val + 1)

private theorem word_top (word : Std.U64) (positive : 0 < word.val) :
    ∃ bit, 63#u32 - core.num.U64.leading_zeros word = ok bit ∧
      bit.val < 64 ∧ 2 ^ bit.val ≤ word.val ∧ word.val < 2 ^ (bit.val + 1) := by
  have nonzero : word.bv ≠ 0 := by
    intro zero
    have equal := congrArg BitVec.toNat zero
    change word.val = 0 at equal
    omega
  have log_bound : Nat.log 2 word.val < 64 := Nat.log_lt_of_lt_pow (by omega) word.hBounds
  have zeros : (core.num.U64.leading_zeros word).val = 64 - Nat.log 2 word.val - 1 := by
    change (BitVec.ofNat 32 (BitVec.leadingZeros word.bv)).toNat = _
    rw [BitVec.toNat_ofNat]
    simp only [BitVec.leadingZeros, if_neg nonzero]
    change (64 - Nat.log 2 word.val - 1) % 2 ^ 32 = _
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨bit, actual, value⟩ := spec_imp_exists
    (Std.U32.sub_spec (x := 63#u32) (y := core.num.U64.leading_zeros word) (by scalar_tac))
  have exact_bit : bit.val = Nat.log 2 word.val := by scalar_tac
  refine ⟨bit, actual, ?_, ?_, ?_⟩
  · omega
  · rw [exact_bit]; exact Nat.pow_log_le_self 2 (by omega)
  · rw [exact_bit]; exact Nat.lt_pow_succ_log_self (by decide) _

private theorem highest_bit_loop_spec {N : Std.Usize} (source : reference.Register N) :
    reference.Register.highest_bit_loop source N ⦃ result => HighestBit (denote source) N.val result ⦄ := by
  unfold reference.Register.highest_bit_loop
  apply loop.spec_decr_nat
    (measure := fun index : Std.Usize => index.val)
    (inv := fun index => index.val ≤ N.val ∧ value source.limbs.val index.val = denote source)
    (post := fun result => HighestBit (denote source) N.val result)
    (body := fun index => reference.Register.highest_bit_loop.body source index)
    (x := N)
  · intro index invariant
    obtain ⟨bound, total⟩ := invariant
    unfold reference.Register.highest_bit_loop.body
    by_cases empty : index = 0#usize
    · subst index
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok, HighestBit]
      simpa [value_zero] using total.symm
    · have positive : 0 < index.val := by scalar_tac
      obtain ⟨previous, decreased, previous_value⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := index) (y := 1#usize) (by scalar_tac))
      have within : previous.val < N.val := by scalar_tac
      have successor : index.val = previous.val + 1 := by scalar_tac
      obtain ⟨word, read, read_value⟩ := spec_imp_exists
        (Array.index_usize_spec source.limbs previous (by simpa using within))
      have digit : source.limbs.val[previous.val]!.val = word.val := by
        have h : previous.val < source.limbs.val.length := by simpa using within
        simp only [getElem!_pos source.limbs.val previous.val h, read_value]
      have flag : (index != 0#usize) = true := by simp [empty]
      simp only [flag, ↓reduceIte, decreased, bind_tc_ok, read]
      rw [successor, value_succ, digit] at total
      by_cases zero : word = 0#u64
      · simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        simpa [zero] using total
      · have nonzero : (word != 0#u64) = true := by simp [zero]
        have word_positive : 0 < word.val := Nat.pos_of_ne_zero (fun h => zero (UScalar.eq_of_val_eq h))
        obtain ⟨bit, called, bit_bound, lower, upper⟩ := word_top word word_positive
        simp only [nonzero, ↓reduceIte, lift, bind_tc_ok, called, spec_ok, HighestBit]
        refine ⟨within, bit_bound, ?_, ?_⟩
        · have weighted := Nat.mul_le_mul_right (radix ^ previous.val) lower
          rw [pow_add, pow_mul]
          change radix ^ previous.val * 2 ^ bit.val ≤ denote source
          nlinarith
        · have prefix_bound := value_bound source.limbs.val previous.val
          have weighted := Nat.mul_le_mul_right (radix ^ previous.val) (show word.val + 1 ≤ 2 ^ (bit.val + 1) by omega)
          rw [Nat.add_assoc, pow_add, pow_mul]
          change denote source < radix ^ previous.val * 2 ^ (bit.val + 1)
          nlinarith
  · exact ⟨Nat.le_refl _, rfl⟩

theorem highest_bit_spec {N : Std.Usize} (source : reference.Register N) :
    reference.Register.highest_bit source ⦃ result => HighestBit (denote source) N.val result ⦄ :=
  highest_bit_loop_spec source

theorem bit_position_limb (position : reference.BitPosition) :
    reference.BitPosition.impl.limb position = ok position.limb := rfl

theorem bit_position_bit (position : reference.BitPosition) :
    reference.BitPosition.impl.bit position = ok position.bit := rfl

end Navier.SourceProofs.Arithmetic

/-- info: 'Navier.SourceProofs.Arithmetic.highest_bit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.highest_bit_spec

/-- info: 'Navier.SourceProofs.Arithmetic.bit_position_limb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.bit_position_limb

/-- info: 'Navier.SourceProofs.Arithmetic.bit_position_bit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.bit_position_bit
