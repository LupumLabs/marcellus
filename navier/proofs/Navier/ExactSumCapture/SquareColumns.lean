import Navier.ExactSumCapture.WorkerInput

/-! Unsigned addition of a face square into the whole accumulator below its guard. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.UnitSignCapture (value)
open Navier.SourceProofs.Word (exponent)

namespace Squares

/-- The active interval need not be known during a positive reduction. -/
def mass (xs : Storage) : ℤ := value xs.val 135

def integer (x : U64) := productUnits [x, x]

theorem nonnegative (x : U64) : 0 ≤ integer x := by
  simp only [integer, productUnits, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, ← sq]
  positivity

theorem entry (x : U64) : (Worker.Entry.pair x x .Full).integer = integer x := by
  simp [Worker.Entry.integer, Contribution.integer, integer, discount]

theorem size (x : U64) (hx : exponent x < 2047) : integer x ≤ 2^6400 := by
  have small := (Worker.Entry.pair x x .Full).bound ⟨hx, hx⟩
  rw [entry] at small
  exact (le_abs_self _).trans (by rw [← Int.natCast_natAbs]; exact_mod_cast small)

theorem square (x : U64) (hx : exponent x < 2047) :
    (integer x : ℝ) / 2^4352 = realValue x ^ 2 := by
  rw [← entry, (Worker.Entry.pair x x .Full).represents ⟨hx, hx⟩]
  simp [Worker.Entry.real, Contribution.real, discount, sq]

/-- Even if propagation reaches the last column the outgoing carry
is false. The guard stays untouched until final normalization. -/
theorem columns (xs : Storage) (start : Usize) (src : Words)
    (width : start.val + src.val.length ≤ 135) (high : above xs 135)
    (fits : mass xs + signed src 0#u64 * base^start.val < base^135) :
    ∃ dst back next,
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U64)) xs { start, «end» := 135#usize } =
          ok (dst, back) ∧
      kulisch.accumulate dst src 0#u64 false = ok (false, next) ∧
      above (back next) 135 ∧
      mass (back next) = mass xs + signed src 0#u64 * base^start.val := by
  obtain ⟨⟨dst, back⟩, select, region, length, put⟩ := spec_imp_exists
    (Array.index_mut_SliceIndexRangeUsizeSlice.step xs { start, «end» := 135#usize }
      (by dsimp; scalar_tac) (by dsimp; scalar_tac))
  change dst.val = xs.val.slice start.val 135 at region
  change dst.val.length = 135 - start.val at length
  obtain ⟨next, carry, word, ext, add, finish, len, _, eq⟩ :=
    aligned_update (xs.val.take start.val) dst src 0#u64 0#u64 false
      (Or.inl rfl) (Or.inl rfl) (by omega)
  have final : kulisch.extend 0#u64 0#u64 carry false = ok
      (if carry then 1#u64 else 0#u64, 0#u64) := by cases carry <;> rfl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj (finish.symm.trans final))
  have writes : (back next).val = xs.val.setSlice! start.val next.val := put next
  have order : start.val ≤ 135 := by omega
  have original : xs.val.take start.val ++ dst.val = xs.val.take 135 := by
    rw [region, List.slice, ← List.take_add, Nat.add_sub_of_le order]
  have after : (back next).val.take 135 = xs.val.take start.val ++ next.val := by
    rw [writes, restored _ _ _ _ order le_rfl (by omega)]
  have room : 135 ≤ xs.val.length := by rw [store_size]; decide
  rw [original, ← after, List.length_take, min_eq_left (order.trans room),
    closed_value _ _ _ _ le_rfl, number, take_value xs.val room] at eq
  have keep : above (back next) 135 := by
    intro i past hi
    rw [writes, List.getElem!_setSlice!_suffix _ _ _ _ (by omega), high i past hi]
  simp only [sign, direction, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, one_mul] at eq
  cases carry
  · exact ⟨dst, back, next, select, add, keep, by simpa [mass] using eq⟩
  · have bad : mass (back next) + base^135 = mass xs + signed src 0#u64 * base^start.val := by
      simpa [mass] using eq
    exact False.elim (fits.not_ge (bad ▸ le_add_of_nonneg_left (show 0 ≤ mass (back next)
      from Int.natCast_nonneg _)))

end Squares

/-- info: 'Navier.ExactSumCapture.Squares.columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Squares.columns

/-- info: 'Navier.ExactSumCapture.Squares.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Squares.square

end
end Navier.ExactSumCapture
