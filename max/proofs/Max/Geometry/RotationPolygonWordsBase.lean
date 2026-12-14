import Max.Generated.RotationPolygonSource
import Mathlib.Data.Nat.Digits.Defs

/-! Interpretation, width checks, conversion and ordering of polygon certificate limbs. -/

namespace Max.RotationPolygonWords

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxRotationPolygonSource.rotation_polygon.words

set_option autoImplicit false

/-- Both public magnitudes and private arithmetic use little-endian 32-bit digits. -/
abbrev radix : Nat := 2 ^ 32

def digitsValue (words : List U32) : Nat := Nat.ofDigits radix (words.map UScalar.val)

def wordValue (word : PolygonWord) : Nat := digitsValue word.limbs.val

def wideValue (word : Wide) : Nat := digitsValue word.limbs.val

/-- Exclusive upper bound for the 28-limb temporaries. -/
def capacity : Nat := radix ^ 28

namespace Digits

theorem bounded (words : List U32) : ∀ x ∈ words.map UScalar.val, x < radix := by
  intro x h
  obtain ⟨digit, _, rfl⟩ := List.mem_map.mp h
  exact U32.lt_succ_max digit

theorem value_lt (words : List U32) : digitsValue words < radix ^ words.length := by
  simpa [digitsValue] using Nat.ofDigits_lt_base_pow_length (by decide : 1 < radix) (bounded words)

@[simp] theorem zeros (n : Nat) : digitsValue (List.replicate n 0#u32) = 0 := by
  simp [digitsValue]

theorem value_append (a b : List U32) :
    digitsValue (a ++ b) = digitsValue a + radix ^ a.length * digitsValue b := by
  simp [digitsValue, Nat.ofDigits_append]

/-- The first i digits already read or written by an ascending loop. -/
def low {n : Usize} (a : Std.Array U32 n) (i : Nat) : Nat := digitsValue (a.val.take i)

def digit {n : Usize} (a : Std.Array U32 n) (i : Nat) : U32 := a.val[i]?.getD 0#u32

theorem digit_eq {n : Usize} (a : Std.Array U32 n) {i : Nat} (h : i < a.val.length) :
    digit a i = a.val[i] := by simp [digit, List.getElem?_eq_getElem h]

@[simp] theorem low_zero {n : Usize} (a : Std.Array U32 n) : low a 0 = 0 := rfl

theorem low_full {n : Usize} (a : Std.Array U32 n) : low a n.val = digitsValue a.val := by
  rw [low, List.take_of_length_le a.property.le]

theorem low_lt {n : Usize} (a : Std.Array U32 n) (i : Nat) (h : i ≤ n.val) :
    low a i < radix ^ i := by
  simpa only [low, List.length_take, a.property, Nat.min_eq_left h] using value_lt (a.val.take i)

theorem low_succ {n : Usize} (a : Std.Array U32 n) (i : Nat) (h : i < n.val) :
    low a (i + 1) = low a i + radix ^ i * (digit a i).val := by
  have bound : i < a.val.length := by simpa only [a.property] using h
  rw [low, List.take_succ_eq_append_getElem bound, value_append, List.length_take,
    Nat.min_eq_left bound.le, digit_eq a bound]
  simp [digitsValue, low]

theorem low_set_succ {n : Usize} (a : Std.Array U32 n) (i : Usize) (x : U32)
    (h : i.val < n.val) :
    low (a.set i x) (i.val + 1) = low a i.val + radix ^ i.val * x.val := by
  have bound : i.val < (a.set i x).val.length := by simpa only [(a.set i x).property] using h
  rw [low_succ _ _ h, digit_eq _ bound]
  simp only [low, Std.Array.set_val_eq, List.take_set_of_le (Nat.le_refl _), List.getElem_set_self]

theorem index {n : Usize} (a : Std.Array U32 n) (i : Usize) (h : i.val < n.val) :
    a.index_usize i = ok (digit a i.val) := by
  have bound : i.val < a.val.length := by simpa only [a.property] using h
  obtain ⟨_, run, rfl⟩ := spec_imp_exists (Std.Array.index_usize_spec a i bound)
  rwa [digit_eq a bound]

theorem update {n : Usize} (a : Std.Array U32 n) (i : Usize) (x : U32)
    (h : i.val < n.val) : a.update i x = ok (a.set i x) := by
  obtain ⟨_, run, rfl⟩ := spec_imp_exists (Std.Array.update_spec a i x (by simpa only [Std.Array.length, a.property] using h))
  exact run

theorem increment (i : Usize) (h : i.val < 28) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have fit : i.val + (1#usize : Usize).val ≤ Usize.max := by scalar_tac
  exact spec_imp_exists (Usize.add_spec fit)

theorem drop_step {n : Usize} (a : Std.Array U32 n) (i : Nat) (h : i < n.val) :
    digitsValue (a.val.drop i) = (digit a i).val + radix * digitsValue (a.val.drop (i+1)) := by
  have bound : i < a.val.length := by simpa only [a.property] using h
  rw [List.drop_eq_getElem_cons bound, digit_eq a bound]
  rfl

end Digits

open Digits

theorem word_bound (x : PolygonWord) : wordValue x < radix ^ 10 := by
  simpa [wordValue, wideValue, capacity, x.limbs.property] using value_lt x.limbs.val

theorem wide_bound (x : Wide) : wideValue x < capacity := by
  simpa [wordValue, wideValue, capacity, x.limbs.property] using value_lt x.limbs.val

@[simp] theorem zero_value : wideValue Wide.ZERO = 0 := by
  simp only [Wide.ZERO, wideValue, Std.Array.repeat_val, zeros]

@[simp] theorem one_value : wideValue Wide.ONE = 1 := by
  rw [Wide.ONE]
  rfl

private theorem fits_loop_spec (x : PolygonWord) (i : Usize) :
    x.fits_loop i = ok (decide (digitsValue (x.limbs.val.drop i.val) = 0)) := by
  by_cases more : i.val < 10
  · let d := digit x.limbs i.val
    have read := index x.limbs i more
    have step := drop_step x.limbs i.val more
    change digitsValue _ = d.val + radix * _ at step
    by_cases zero : d = 0#u32
    · obtain ⟨j, inc, jv⟩ := increment i (by omega)
      have body : PolygonWord.fits_loop.body x i = ok (cont j) := by
        simp only [PolygonWord.fits_loop.body, if_pos (show i < 10#usize from more), read, bind_tc_ok,
          ← show d = digit x.limbs i.val from rfl, zero, bne_self_eq_false, Bool.false_eq_true,
          if_false, inc]
      change loop _ i = _
      rw [loop.eq_1]
      simp only [body]
      change x.fits_loop j = _
      rw [fits_loop_spec x j]
      simp [step, zero, jv]
    · have nz : d.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      have nz' : digitsValue (x.limbs.val.drop i.val) ≠ 0 := by rw [step]; omega
      change loop _ i = _
      rw [loop.eq_1]
      simp only [PolygonWord.fits_loop.body, UScalar.lt_equiv, show (10#usize : Usize).val = 10 by simp,
        more, if_true, read, bind_tc_ok, ← show d = digit x.limbs i.val from rfl]
      simp [zero, nz']
  · have empty : x.limbs.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa [x.limbs.property] using Nat.le_of_not_gt more)
    change loop _ i = _
    rw [loop.eq_1]
    simp [PolygonWord.fits_loop.body, UScalar.lt_equiv, more, empty, digitsValue]
termination_by 10 - i.val
decreasing_by omega

/-- The public width is counted in full 32-bit limbs, including widths above ten. -/
theorem fits_spec (x : PolygonWord) (width : U8) :
    x.fits width = ok (decide (wordValue x < radix ^ width.val)) := by
  have divide := Nat.ofDigits_div_pow_eq_ofDigits_drop width.val (by decide : 0 < radix)
    _ (bounded x.limbs.val)
  rw [← List.map_drop] at divide
  change wordValue x / radix ^ width.val = digitsValue _ at divide
  simp [PolygonWord.fits, lift, fits_loop_spec, ← divide, Nat.div_eq_zero_iff]

theorem is_zero_spec (x : PolygonWord) : x.is_zero = ok (decide (wordValue x = 0)) := by
  simp [PolygonWord.is_zero, fits_spec]

private theorem copy_loop (x : PolygonWord) (a : Std.Array U32 28#usize) (i : Usize)
    (h : i.val ≤ 10)
    (copied : a.val = x.limbs.val.take i.val ++ List.replicate (28 - i.val) 0#u32) :
    ∃ out, Wide.from_word_loop x a i = ok out ∧
      out.val = x.limbs.val ++ List.replicate 18 0#u32 := by
  by_cases more : i.val < 10
  · obtain ⟨j, inc, jv⟩ := increment i (by omega)
    let d := digit x.limbs i.val
    have outBound : i.val < (28#usize : Usize).val := by change i.val < 28; omega
    have inBound : i.val < x.limbs.val.length := by simpa [x.limbs.property] using more
    have read := index x.limbs i more
    have write := update a i d outBound
    have pref : (x.limbs.val.take i.val).length = i.val := by rw [List.length_take, Nat.min_eq_left inBound.le]
    have nextCopied : (a.set i d).val = x.limbs.val.take j.val ++ List.replicate (28 - j.val) 0#u32 := by
      rw [Std.Array.set_val_eq, copied, List.set_append_right _ _ (by omega), pref, Nat.sub_self,
        jv, List.take_succ_eq_append_getElem inBound,
        show 28 - i.val = (28 - (i.val + 1)) + 1 by omega, List.replicate_succ, List.set_cons_zero]
      simp only [List.append_assoc, List.singleton_append, d, digit_eq _ inBound]
    obtain ⟨out, run, value⟩ := copy_loop x (a.set i d) j (by omega) nextCopied
    refine ⟨out, ?_, value⟩
    change loop _ (a, i) = _
    rw [loop.eq_1]
    have body : Wide.from_word_loop.body x a i = ok (cont (a.set i d, j)) := by
      simp only [Wide.from_word_loop.body, if_pos (show i < 10#usize from more), read, bind_tc_ok,
        ← show d = digit x.limbs i.val from rfl, write, inc]
    simp only [body]
    exact run
  · have finish : i.val = 10 := by omega
    refine ⟨a, ?_, ?_⟩
    · change loop _ (a, i) = _
      rw [loop.eq_1]
      simp [Wide.from_word_loop.body, UScalar.lt_equiv, more]
    · simpa only [finish, show 28 - 10 = 18 by decide, List.take_of_length_le (show x.limbs.val.length ≤ 10 from x.limbs.property.le)] using copied
termination_by 10 - i.val
decreasing_by omega

theorem from_word_spec (x : PolygonWord) :
    ∃ y, Wide.from_word x = ok y ∧ wideValue y = wordValue x := by
  obtain ⟨out, run, shape⟩ := copy_loop x (Std.Array.repeat 28#usize 0#u32) 0#usize
    (by decide) (by simp)
  exact ⟨⟨out⟩, by simp [Wide.from_word, run], by simp only [wideValue, wordValue, shape, value_append, zeros, mul_zero, add_zero]⟩

private theorem extend_order {a b scale x y : Nat} (ha : a < scale) (hb : b < scale) :
    a + scale * x ≤ b + scale * y ↔ x < y ∨ x = y ∧ a ≤ b := by
  rcases lt_trichotomy x y with h | rfl | h
  · have step := Nat.mul_le_mul_left scale (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at step
    omega
  · simp
  · have step := Nat.mul_le_mul_left scale (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at step
    omega

private theorem compare_loop (x y : Wide) (flag : Bool) (i : Usize) (h : i.val ≤ 28)
    (past : flag = decide (low x.limbs i.val ≤ low y.limbs i.val)) :
    x.at_most_loop y flag i = ok (decide (wideValue x ≤ wideValue y)) := by
  by_cases more : i.val < 28
  · obtain ⟨j, inc, jv⟩ := increment i more
    let a := digit x.limbs i.val
    let b := digit y.limbs i.val
    let next := if a != b then decide (a < b) else flag
    have nextPast : next = decide (low x.limbs j.val ≤ low y.limbs j.val) := by
      simp only [jv, low_succ x.limbs i.val more, low_succ y.limbs i.val more,
        extend_order (low_lt x.limbs _ h) (low_lt y.limbs _ h)]
      change next = decide (a.val < b.val ∨ a.val = b.val ∧ _)
      by_cases same : a = b
      · simp [next, same, past]
      · have distinct : a.val ≠ b.val := fun hv => same (UScalar.eq_of_val_eq hv)
        simp [next, same, distinct, UScalar.lt_equiv]
    have body : Wide.at_most_loop.body x y flag i = ok (cont (next, j)) := by
      simp only [Wide.at_most_loop.body, UScalar.lt_equiv, show (28#usize : Usize).val = 28 by simp,
        more, if_true, index x.limbs i more, index y.limbs i more, bind_tc_ok]
      by_cases same : a = b <;>
        simp [← show a = digit x.limbs i.val from rfl, ← show b = digit y.limbs i.val from rfl,
          next, same, inc, UScalar.lt_equiv]
    change loop _ (flag, i) = _
    rw [loop.eq_1]
    simp only [body]
    exact compare_loop x y next j (by omega) nextPast
  · have fin : i.val = (28#usize : Usize).val := by change i.val = 28; omega
    rw [fin, low_full, low_full] at past
    change loop _ (flag, i) = _
    rw [loop.eq_1]
    simp [Wide.at_most_loop.body, UScalar.lt_equiv, more, past, wideValue]
termination_by 28 - i.val
decreasing_by omega

theorem at_most_spec (x y : Wide) : x.at_most y = ok (decide (wideValue x ≤ wideValue y)) :=
  compare_loop x y true 0#usize (by decide) (by simp)

end Max.RotationPolygonWords
