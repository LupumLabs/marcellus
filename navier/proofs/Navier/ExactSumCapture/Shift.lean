import Navier.ExactSumCapture.Columns
import Navier.ExactSumCapture.Decode

/-! Exact alignment of the little-endian product or scalar before accumulation. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierExactSumCapture
open Navier.UnitSignCapture (radix value digit_lt read_limb write_limb value_succ value_set_next)

set_option autoImplicit false
set_option exponentiation.threshold 8192

abbrev Buffer := Array U64 5#usize

/-- Stripping high zero words preserves all bits and returns a minimal length. -/
theorem used_spec (words : Buffer) (len : Usize) (small : len.val ≤ 5) :
    kulisch.used words len ⦃ out => out.val ≤ len.val ∧
      value words.val out.val = value words.val len.val ∧
      (0 < out.val → words.val[out.val - 1]! ≠ 0#u64) ⦄ := by
  unfold kulisch.used kulisch.used_loop
  apply loop.spec_decr_nat (measure := fun n : Usize => n.val)
    (inv := fun n => n.val ≤ len.val ∧ value words.val n.val = value words.val len.val)
  · rintro n ⟨bound, eq⟩
    rw [kulisch.used_loop.body]
    by_cases positive : n > 0#usize
    · obtain ⟨p, call, _⟩ := spec_imp_exists
        (Usize.sub_spec (x := n) (y := 1#usize) (by scalar_tac))
      have prev : p.val + 1 = n.val := by scalar_tac
      simp only [if_pos positive, call, read_limb words p (by scalar_tac), bind_tc_ok]
      by_cases zero : words.val[p.val]! = 0#u64
      · simp only [if_pos zero, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [← eq, ← prev, value_succ, zero]
        simp
      · simp only [if_neg zero, spec_ok]
        exact ⟨bound, eq, fun _ => by rwa [show n.val - 1 = p.val by omega]⟩
    · simp only [if_neg positive, spec_ok]
      exact ⟨bound, eq, fun h => by scalar_tac⟩
  · exact ⟨le_rfl, rfl⟩

private theorem split_digit (x : U64) (bits : U32) (carry : U128)
    (hb : bits.val < 64) (hc : carry.val < 2 ^ bits.val) :
    ∃ shifted high,
      (core.convert.num.FromU128U64.from x <<< bits) = ok shifted ∧
      ((shifted ||| carry) >>> 64#i32) = ok high ∧
      high.val < 2 ^ bits.val ∧
      (UScalar.cast .U64 (shifted ||| carry)).val + high.val * radix =
        x.val * 2 ^ bits.val + carry.val := by
  obtain ⟨shifted, shift, left, _⟩ := spec_imp_exists
    (U128.ShiftLeft_spec (core.convert.num.FromU128U64.from x) bits (by omega))
  obtain ⟨high, split, right, _⟩ := spec_imp_exists
    (U128.ShiftRight_IScalar_spec (shifted ||| carry) 64#i32 (by decide) (by decide))
  have room : 2 ^ bits.val ≤ radix := Nat.pow_le_pow_right (by decide) hb.le
  have fits : x.val * 2 ^ bits.val + carry.val < radix * 2 ^ bits.val := by
    have digit := Nat.mul_le_mul_right (2 ^ bits.val) (digit_lt x)
    rw [Nat.succ_mul] at digit
    omega
  have wide : (shifted ||| carry).val = x.val * 2 ^ bits.val + carry.val := by
    have size : x.val * 2 ^ bits.val < U128.size := by
      rw [show U128.size = radix * radix by norm_num [U128.size, U128.numBits, radix]]
      exact (lt_of_le_of_lt (Nat.le_add_right _ _) fits).trans_le (Nat.mul_le_mul_left radix room)
    rw [UScalar.val_or, left, core.convert.num.FromU128U64.from_val_eq,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt size, Nat.mul_comm x.val,
      Nat.two_pow_add_eq_or_of_lt hc x.val]
  have highEq : high.val = (shifted ||| carry).val / radix := by
    simpa [Nat.shiftRight_eq_div_pow, radix] using right
  refine ⟨shifted, high, shift, split, ?_, ?_⟩
  · rw [highEq, wide, Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm (2 ^ bits.val)]
    exact fits
  · rw [highEq, UScalar.cast_val_eq, wide, Nat.mul_comm _ radix]
    exact Nat.mod_add_div _ _

private theorem run_shift (src : Words) (bits : U32) (size : src.val.length ≤ 4)
    (hb : bits.val < 64) :
    kulisch.shift_loop src bits (Array.repeat 5#usize 0#u64) 0#u128 0#usize ⦃ r =>
      r.2.2.val = src.val.length ∧ r.2.1.val < 2 ^ bits.val ∧
      value r.1.val r.2.2.val + r.2.1.val * radix ^ r.2.2.val =
        value src.val src.val.length * 2 ^ bits.val ⦄ := by
  unfold kulisch.shift_loop
  apply loop.spec_decr_nat
    (measure := fun s : Buffer × U128 × Usize => src.val.length - s.2.2.val)
    (inv := fun s => s.2.2.val ≤ src.val.length ∧ s.2.1.val < 2 ^ bits.val ∧
      value s.1.val s.2.2.val + s.2.1.val * radix ^ s.2.2.val =
        value src.val s.2.2.val * 2 ^ bits.val)
  · rintro ⟨words, carry, i⟩ ⟨bound, small, eq⟩
    dsimp only at bound small eq ⊢
    rw [kulisch.shift_loop.body]
    by_cases inside : i < src.len
    · have hi : i.val < src.val.length := by scalar_tac
      have slot : i.val < words.val.length := by rw [words.length_eq]; scalar_tac
      obtain ⟨_, read, rfl⟩ := spec_imp_exists (Slice.index_usize_spec src i hi)
      rw [← getElem!_pos src.val i.val hi] at read
      obtain ⟨shifted, high, shift, split, lower, balance⟩ :=
        split_digit src.val[i.val]! bits carry hb small
      obtain ⟨j, add, _⟩ := spec_imp_exists
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hj : j.val = i.val + 1 := by scalar_tac
      simp only [if_pos inside, read, lift, shift, write_limb words i _ (by scalar_tac),
        split, add, bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, lower, ?_⟩, by omega⟩
      rw [hj, Array.set_val_eq, value_set_next _ _ _ slot, value_succ src.val, pow_succ]
      calc
        _ = value words.val i.val + (src.val[i.val]!.val * 2 ^ bits.val + carry.val) *
            radix ^ i.val := by rw [← balance]; ring
        _ = (value words.val i.val + carry.val * radix ^ i.val) +
            src.val[i.val]!.val * radix ^ i.val * 2 ^ bits.val := by ring
        _ = _ := by rw [eq, add_mul]
    · simp only [if_neg inside, spec_ok]
      have endEq : src.val.length = i.val := by scalar_tac
      exact ⟨endEq.symm, small, by rwa [endEq]⟩
  · exact ⟨Nat.zero_le _, Nat.two_pow_pos _, by simp [value]⟩

/-- All input limbs survive shifting, even when the last one spills into a fifth word. -/
theorem shift_spec (src : Words) (bits : U32) (size : src.val.length ≤ 4) (hb : bits.val < 64) :
    kulisch.shift src bits ⦃ r =>
      r.2.val ≤ src.val.length + 1 ∧
      value r.1.val r.2.val = value src.val src.val.length * 2 ^ bits.val ∧
      (0 < r.2.val → r.1.val[r.2.val - 1]! ≠ 0#u64) ∧
      value r.1.val r.2.val = value r.1.val (src.val.length + 1) ⦄ := by
  obtain ⟨⟨words, carry, n⟩, shift, len, small, eq⟩ := spec_imp_exists (run_shift src bits size hb)
  dsimp only at len small eq
  let digit := UScalar.cast .U64 carry
  have cast : digit.val = carry.val := by
    have fit : carry.val < radix := small.trans_le (Nat.pow_le_pow_right (by decide) hb.le)
    exact (UScalar.cast_val_eq .U64 carry).trans (Nat.mod_eq_of_lt fit)
  obtain ⟨next, add, _⟩ := spec_imp_exists
    (Usize.add_spec (x := n) (y := 1#usize) (by scalar_tac))
  have index : next.val = n.val + 1 := by scalar_tac
  obtain ⟨used, call, bound, unchanged, minimal⟩ := spec_imp_exists
    (used_spec (words.set n digit) next (by omega))
  simp! only [kulisch.shift, shift, lift, write_limb words n _ (by scalar_tac), add, bind_tc_ok,
    ← show digit = UScalar.cast .U64 carry from rfl, call, spec_ok]
  refine ⟨by omega, ?_, minimal, by rwa [index, len] at unchanged⟩
  rw [unchanged, index, Array.set_val_eq, value_set_next _ _ _ (by rw [words.length_eq]; scalar_tac),
    cast, eq]

/-- info: 'Navier.ExactSumCapture.shift_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shift_spec

end Navier.ExactSumCapture
