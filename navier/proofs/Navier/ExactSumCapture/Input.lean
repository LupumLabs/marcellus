import Navier.ExactSumCapture.Unique

/-! Finite branch of `ExactSum::add`, `merge` and `merge_negated`. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.SourceProofs.Word (exponent magnitude)
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.UnitSignCapture (value_eq_zero_iff)

set_option autoImplicit false
set_option exponentiation.threshold 8192

theorem empty_value {xs : Storage} (h : Canonical xs empty) : stored xs empty = 0 := by
  have zeros : below xs 136 := h.lowZeros
  have low := (value_eq_zero_iff xs.val 1).mpr fun i hi => zeros i (by omega)
  change atWidth xs 1 0#u64 = 0
  simp [atWidth, low, sign]

private theorem segment (xs : Storage) (w : Window) (hw : Canonical xs w)
    (src : Words) (active : w.lo.val ≤ w.hi.val)
    (slice : src.val = xs.val.slice w.lo.val (w.hi.val + 1)) :
    signed src w.sign_ext * base ^ w.lo.val = stored xs w := by
  have endFits : w.hi.val + 1 ≤ xs.val.length := by rw [store_size]; exact hw.high
  have startFits : w.lo.val ≤ xs.val.length := le_trans active (Nat.le_of_succ_le endFits)
  have join : xs.val.take w.lo.val ++ src.val = (front xs w).val := by
    rw [slice, List.slice, ← List.take_add, Nat.add_sub_of_le (by omega)]
    rfl
  change number src.val w.sign_ext * base ^ w.lo.val = _
  rw [← front_value hw]
  change _ = number (front xs w).val w.sign_ext
  rw [← join, number_append, take_value _ startFits, (value_eq_zero_iff _ _).mpr hw.lowZeros,
    List.length_take, min_eq_left startFits, Nat.cast_zero, zero_add]

private theorem empty_test : kulisch.Window.is_empty empty = ok true := by
  simp [kulisch.Window.is_empty, empty]

private theorem live_test {w : Window} (order : w.lo.val ≤ w.hi.val) :
    kulisch.Window.is_empty w = ok false := by
  have test : ¬w.lo > w.hi := by scalar_tac
  simp [kulisch.Window.is_empty, test]

/-- Merging a negative partial sum includes its high sign words. The fast
copy and both empty cases have the same integer semantics as the loop. -/
theorem merge_spec (xs ys : Storage) (w v : Window) (sub : Bool)
    (hw : Valid xs w) (hv : Valid ys v) :
    kulisch.merge xs w ys v sub ⦃ r => Canonical r.2 r.1 ∧
      stored r.2 r.1 = stored xs w + direction sub * stored ys v ⦄ := by
  rcases hv.1.active with rfl | active
  · simp only [kulisch.merge, empty_test, bind_tc_ok, ↓reduceIte, spec_ok]
    exact ⟨hw.1, by rw [empty_value hv.1, mul_zero, add_zero]⟩
  have order := active.1
  have high := hv.2
  let start := UScalar.cast .Usize v.lo
  have first : start.val = v.lo.val := index_cast _
  obtain ⟨stop, add, last⟩ := spec_imp_exists (Usize.add_spec
    (x := UScalar.cast .Usize v.hi) (y := 1#usize) (by rw [index_cast]; scalar_tac))
  rw [index_cast] at last
  change stop.val = v.hi.val + 1 at last
  obtain ⟨src, pick, slice, size⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start, «end» := stop } ys.to_slice
      (by dsimp; scalar_tac) (by change stop.val ≤ ys.val.length; rw [store_size]; omega))
  change src.val = ys.val.slice start.val stop.val at slice
  change src.val.length = stop.val - start.val at size
  rw [first, last] at slice
  obtain ⟨r, call, canonical, eq⟩ := spec_imp_exists
    (update_spec xs w start src v.sign_ext sub hw hv.1.ext (by omega))
  rw [first, mul_assoc, segment ys v hv.1 src order slice] at eq
  have result : Canonical r.2 r.1 ∧
      stored r.2 r.1 = stored xs w + direction sub * stored ys v := ⟨canonical, eq⟩
  dsimp only [start] at pick call
  cases sub
  · rcases hw.1.active with rfl | left
    · simp only [kulisch.merge, live_test order, empty_test, bind_tc_ok, Bool.false_eq_true,
        ↓reduceIte, spec_ok]
      exact ⟨hv.1, by simp [empty_value hw.1, direction]⟩
    · simpa only [kulisch.merge, live_test order, live_test left.1, bind_tc_ok, Bool.false_eq_true,
        ↓reduceIte, lift, add, Array.index_SliceIndexRangeUsizeSlice, pick, call, spec_ok] using result
  · simpa only [kulisch.merge, live_test order, bind_tc_ok, Bool.false_eq_true, ↓reduceIte,
      lift, add, Array.index_SliceIndexRangeUsizeSlice, pick, call, spec_ok] using result

private theorem binary_point :
    (64#i32 * UScalar.hcast .I32 kulisch.ZERO_WORD) = ok 4352#i32 := by
  have cast : UScalar.hcast .I32 kulisch.ZERO_WORD = 68#i32 := by
    unfold kulisch.ZERO_WORD
    apply IScalar.eq_of_val_eq
    have spec := UScalar.hcast_inBounds_spec .I32 68#usize (by scalar_tac)
    simp only [lift, spec_ok] at spec
    exact spec.trans (by simp)
  rw [cast]
  rfl

theorem sign_bit (bits : U64) :
    ∃ high, (bits >>> 63#i32) = ok high ∧ (high != 0#u64) = negative bits := by
  obtain ⟨high, shift, value, _⟩ := spec_imp_exists
    (U64.ShiftRight_IScalar_spec bits 63#i32 (by decide) (by decide))
  have div : high.val = bits.val / 2 ^ 63 := by simpa [Nat.shiftRight_eq_div_pow] using value
  refine ⟨high, shift, ?_⟩
  unfold negative
  rw [← div]
  by_cases zero : high = 0#u64
  · simp [zero]
  · have nz : high.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    simp [zero, nz]

/-- Exact signed insertion from the binary64 encoding, through both word-index
conversions and the actual slice selected from the five-word buffer. -/
theorem add_bits_spec (xs : Storage) (w : Window) (bits : U64)
    (hw : Valid xs w) (finite : exponent bits < 2047) :
    kulisch.add_bits xs w bits ⦃ r =>
      Canonical r.2 r.1 ∧ stored r.2 r.1 = stored xs w + units bits ⦄ := by
  obtain ⟨m, e, data, len, unpack, shift, fits, short, placed⟩ := placement bits finite
  have decoded : 3278 ≤ e.val + 4352 ∧ e.val + 4352 ≤ 5323 ∧
      m.val * 2 ^ (e.val + 4352).toNat = magnitude bits * 2 ^ 3278 := by
    obtain ⟨n, p, call, _, info⟩ := unpack_fixed bits finite
    have eq := Result.ok.inj (call.symm.trans unpack)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact info
  simp! only [kulisch.add_bits, unpack, lift, bind_tc_ok]
  by_cases zero : m = 0#u64
  · have mag : magnitude bits = 0 := by
      have eq := decoded.2.2
      rw [zero, show (0#u64).val = 0 by rfl, zero_mul] at eq
      exact (Nat.mul_eq_zero.mp eq.symm).resolve_right (Nat.two_pow_pos _).ne'
    rw [if_pos zero, spec_ok]
    exact ⟨hw.1, by simp [units, signedWord, mag]⟩
  obtain ⟨total, add, totalEq⟩ := spec_imp_exists
    (I32.add_spec (x := e) (y := 4352#i32) (by scalar_tac) (by scalar_tac))
  change total.val = e.val + 4352 at totalEq
  let bit := IScalar.hcast .Usize total
  have atPos : bit.val = position e := by
    have cast := IScalar.hcast_inBounds_spec .Usize total (by scalar_tac)
    simp only [lift, spec_ok] at cast
    unfold position
    rw [← totalEq, ← cast, Int.toNat_natCast]
  obtain ⟨r, rem, offsetEq⟩ := spec_imp_exists
    (Usize.rem_spec bit (y := 64#usize) (by scalar_tac))
  obtain ⟨start, div, index⟩ := spec_imp_exists
    (Usize.div_spec bit (y := 64#usize) (by scalar_tac))
  have offsetCast : UScalar.cast .U32 r = offset e := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, offset, UScalar.ofNatCore_val_eq, offsetEq, atPos]
    exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide : 0 < 64)).trans (by decide))
  rw [atPos] at index
  change start.val = position e / 64 at index
  obtain ⟨s, pick, region, width⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := len } data.to_slice
      (by change len.val ≤ data.val.length; rw [data.length_eq]; scalar_tac))
  have selected : s = packet data len := by
    apply Subtype.ext
    change s.val = data.val.take len.val
    simpa [List.slice, Array.to_slice] using region
  change s.val.length = len.val at width
  obtain ⟨high, signCall, neg⟩ := sign_bit bits
  obtain ⟨result, call, canonical, eq⟩ := spec_imp_exists
    (update_spec xs w start s 0#u64 (negative bits) hw (Or.inl rfl) (by omega))
  have one : Array.to_slice (Array.make 1#usize [m]) = singleton m := rfl
  dsimp only [bit] at rem div
  simp! only [if_neg zero, binary_point, add, one, rem, offsetCast, shift, div,
    Array.index_SliceIndexRangeToUsizeSlice, pick, signCall, neg, call, bind_tc_ok, spec_ok]
  refine ⟨canonical, ?_⟩
  rw [eq, selected, packet_value _ _ (by omega), index, placed]

/-- info: 'Navier.ExactSumCapture.add_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms add_bits_spec

/-- info: 'Navier.ExactSumCapture.merge_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms merge_spec

end Navier.ExactSumCapture
