import Navier.ExactSumCapture.SquareColumns

/-! Untrimmed shift, full-width accumulation and a single normalization of each slab. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.UnitSignCapture (radix value)
open Navier.SourceProofs.Word (exponent)

namespace Squares

/-- The optimized loop reads three words even for a zero input.
The untrimmed shift buffer contains exactly the square. -/
private theorem shifted (p : kulisch.Product 2#usize) :
    ∃ data len src,
      kulisch.shift p.limbs.to_slice (offset p.exponent) = ok (data, len) ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U64)) data { «end» := 3#usize } = ok src ∧
      src.val.length = 3 ∧ signed src 0#u64 * base^(position p.exponent / 64) = |encoded p| := by
  have bits : (offset p.exponent).val = position p.exponent % 64 := UScalar.ofNatCore_val_eq _
  have length : p.limbs.to_slice.val.length = 2 := p.limbs.length_eq
  obtain ⟨⟨data, len⟩, run, _, eq, _, full⟩ := spec_imp_exists
    (shift_spec p.limbs.to_slice (offset p.exponent) (by omega) (by rw [bits]; omega))
  obtain ⟨src, pick, region, size⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 3#usize } data.to_slice
      (by change 3 ≤ data.val.length; rw [data.length_eq]; decide))
  have selected : src = packet data 3#usize := by
    apply Subtype.ext
    change src.val = data.val.take 3
    simpa [List.slice, Array.to_slice] using region
  refine ⟨data, len, src, run, by rwa [Array.index_SliceIndexRangeToUsizeSlice], size, ?_⟩
  change value data.val len.val = value p.limbs.val p.limbs.to_slice.val.length *
    2^(offset p.exponent).val at eq
  rw [length, bits] at eq
  rw [length] at full
  change value data.val len.val = value data.val 3 at full
  rw [selected, packet_value _ _ (by decide), show (3#usize).val = 3 by rfl, ← full, eq,
    base, ← Nat.cast_pow, ← Nat.cast_mul, mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div]
  simp only [encoded, coefficient, digits, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, abs_mul,
    abs_of_nonneg (show 0 ≤ (2 : ℤ)^position p.exponent by positivity), Int.abs_natCast]
  unfold direction
  split <;> simp

theorem add_square (xs : Storage) (x : U64) (hx : exponent x < 2047)
    (high : above xs 135) (fits : mass xs + integer x < base^135) :
    kulisch.add_square xs x ⦃ ys =>
      above ys 135 ∧ mass ys = mass xs + integer x ⦄ := by
  obtain ⟨p, prod, lo, hi, eq⟩ := spec_imp_exists (pair_encoded x x .Full hx hx)
  have exactEq : encoded p = integer x := by simpa [integer, discount] using eq
  obtain ⟨bit, origin, add, loc⟩ := binary_position p.exponent
  obtain ⟨r, start, rem, cast, div, index⟩ := shift_amount p.exponent bit loc (by omega)
  obtain ⟨data, len, src, shift, pick, width, digitEq⟩ := shifted p
  rw [← index, exactEq, abs_of_nonneg (nonnegative x)] at digitEq
  have room : start.val + src.val.length ≤ 135 := by unfold position at index; omega
  obtain ⟨dst, back, next, select, update, keep, result⟩ :=
    columns xs start src room high (by rwa [digitEq])
  rw [digitEq] at result
  simp! only [kulisch.add_square, prod, lift, origin, add, rem, cast, shift, div,
    Worker.guard_index, select, pick, update, bind_tc_ok, massert, spec_ok]
  exact ⟨keep, result⟩

theorem finish (xs : Storage) (high : above xs 135) (fits : mass xs < base^135) :
    kulisch.squares_window xs ⦃ out =>
      Valid out.2 out.1 ∧ stored out.2 out.1 = mass xs ⦄ := by
  obtain ⟨⟨w, ys⟩, close, canonical, eq⟩ := spec_imp_exists
    (close_spec xs 0#usize 135#usize 0#u64 0#u64 (by decide) (by decide)
      (by intro i h; exact absurd h (Nat.not_lt_zero _)) high (Or.inl rfl) (fun _ => rfl))
  have total : stored ys w = mass xs := by simpa [mass, sign] using eq
  simp! only [kulisch.squares_window, Worker.guard_index, close, bind_tc_ok, spec_ok]
  refine ⟨⟨canonical, (guard_iff _ _ canonical).mpr ?_⟩, total⟩
  rw [Fits, total, mass, Int.natAbs_natCast]
  unfold mass base at fits
  exact_mod_cast fits

end Squares

/-- info: 'Navier.ExactSumCapture.Squares.add_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Squares.add_square

/-- info: 'Navier.ExactSumCapture.Squares.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Squares.finish

end
end Navier.ExactSumCapture
