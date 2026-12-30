import Navier.ExactSumCapture.MagnitudeLoop
import Navier.ExactRoundCapture.Correct

/-! The borrowed or freshly negated slice has the exact signed value of the 136-word window. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (amount signedBy magnitude)
open Navier.UnitSignCapture (radix value prefix_bound)

/-- Bounds also cover the later product with two finite scale factors. -/
structure Represents (xs : Storage) (w : Window) (m : kulisch.SignedMagnitude) : Prop where
  width : m.words.val.length ≤ 135
  bit : -4352 ≤ m.base.val ∧ m.base.val ≤ 4224
  origin : w.lo.val ≤ w.hi.val → m.base.val = 64 * (w.lo.val : ℤ) - 4352
  sign : m.negative = Worker.neg w
  exact : signedBy m.negative (amount m.words m.base.val 0) = (stored xs w : ℝ) / 2^4352

private theorem weight (lo : Usize) (bound : lo.val < 135) :
    ∃ offset power : I64,
      UScalar.hcast .I64 lo - UScalar.hcast .I64 kulisch.ZERO_WORD = ok offset ∧
      offset * 64#i64 = ok power ∧ power.val = 64 * (lo.val : ℤ) - 4352 := by
  have digits : (UScalar.hcast .I64 lo).val = lo.val := by
    simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 lo (by scalar_tac)
  have unit : (UScalar.hcast .I64 kulisch.ZERO_WORD).val = 68 := by
    unfold kulisch.ZERO_WORD
    have eq := UScalar.hcast_inBounds_spec .I64 68#usize (by scalar_tac)
    simp only [lift, spec_ok] at eq
    exact eq.trans (show ((68#usize).val : ℤ) = 68 by rfl)
  obtain ⟨offset, sub, h⟩ := spec_imp_exists (I64.sub_spec
    (x := UScalar.hcast .I64 lo) (y := UScalar.hcast .I64 kulisch.ZERO_WORD)
    (by scalar_tac) (by scalar_tac))
  obtain ⟨power, mul, p⟩ := spec_imp_exists (I64.mul_spec
    (x := offset) (y := 64#i64) (by scalar_tac) (by scalar_tac))
  change power.val = offset.val * 64 at p
  exact ⟨offset, power, sub, mul, by omega⟩

private theorem actual (words : Words) (neg : Bool) (lo : ℕ) (power : I64)
    (e : power.val = 64 * (lo : ℤ) - 4352) :
    signedBy neg (amount words power.val 0) =
      (↑(direction neg * (unsigned words.val * base^lo)) : ℝ) / 2^4352 := by
  have scale : (2 : ℝ)^power.val = (radix : ℝ)^lo / 2^4352 := by
    rw [e, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
      show 64 * (lo : ℤ) = ↑(64 * lo) by omega, zpow_natCast,
      show (4352 : ℤ) = ↑(4352 : ℕ) by rfl, zpow_natCast, pow_mul,
      radix, Nat.cast_pow, Nat.cast_ofNat]
  simp only [amount, add_zero, scale, magnitude, Int.cast_mul, unsigned, Int.cast_natCast,
    Int.cast_pow, base]
  cases neg <;> simp [signedBy, direction, mul_div_assoc, neg_div]

private theorem active_slice (xs ys : Storage) (w : Window) (lo stop : Usize) (power : I64)
    (live : lo.val < stop.val) (bound : stop.val ≤ 135) (first : lo.val = w.lo.val)
    (e : power.val = 64 * (lo.val : ℤ) - 4352)
    (eq : direction (Worker.neg w) * Worker.interval ys lo.val stop.val = stored xs w) :
    ∃ words, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U64)) ys { start := lo, «end» := stop } =
        ok words ∧ Represents xs w ⟨words, power, Worker.neg w⟩ := by
  obtain ⟨words, call, slice, size⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := lo, «end» := stop } ys.to_slice (by dsimp; scalar_tac)
      (by change stop.val ≤ ys.val.length; rw [store_size]; omega))
  change words.val = ys.val.slice lo.val stop.val at slice
  change words.val.length = stop.val - lo.val at size
  rw [Worker.interval_slice ys _ _ live.le (by omega) _ slice] at eq
  refine ⟨words, by rwa [Array.index_SliceIndexRangeUsizeSlice], ?_⟩
  exact ⟨show words.val.length ≤ 135 by omega,
    show -4352 ≤ power.val ∧ power.val ≤ 4224 by omega,
    fun _ => show power.val = 64 * (w.lo.val : ℤ) - 4352 by rw [← first, e], rfl,
    by rw [← eq]; exact actual words _ _ _ e⟩

private theorem empty_slice (xs scratch : Storage) (valid : Valid xs empty) :
    kulisch.magnitude xs empty scratch ⦃ out => Represents xs empty out.1 ⦄ := by
  obtain ⟨words, pick, _, size⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 0#usize }
      xs.to_slice (by change 0 ≤ xs.val.length; omega))
  have zero : words.val.length = 0 := size
  have blank : kulisch.Window.is_empty empty = ok true := by simp [kulisch.Window.is_empty, empty]
  simp only [kulisch.magnitude, blank, bind_tc_ok, ↓reduceIte,
    Array.index_SliceIndexRangeToUsizeSlice, pick, spec_ok]
  refine ⟨by dsimp; omega, by dsimp; decide, by intro h; exact absurd h (by decide), rfl, ?_⟩
  simp [signedBy, amount, magnitude, zero, Navier.UnitSignCapture.value_zero, empty_value valid.1]

theorem magnitude_spec (xs : Storage) (w : Window) (scratch : Storage) (valid : Valid xs w) :
    kulisch.magnitude xs w scratch ⦃ out => Represents xs w out.1 ⦄ := by
  rcases valid.1.active with rfl | active
  · exact empty_slice xs scratch valid
  have live := active.1
  have high := valid.2
  have nonempty : kulisch.Window.is_empty w = ok false := by
    simp [kulisch.Window.is_empty, show ¬w.lo > w.hi by scalar_tac]
  let lo := UScalar.cast .Usize w.lo
  have first : lo.val = w.lo.val := index_cast _
  obtain ⟨stop, add, last⟩ := spec_imp_exists (Usize.add_spec
    (x := UScalar.cast .Usize w.hi) (y := 1#usize) (by rw [index_cast]; scalar_tac))
  rw [index_cast] at last
  change stop.val = w.hi.val + 1 at last
  obtain ⟨offset, power, sub, mul, he⟩ := weight lo (by omega)
  have select := active_slice xs (w := w) (lo := lo) (stop := stop) (power := power)
    (live := by omega) (bound := by omega) (first := first) (e := he)
  simp only [kulisch.magnitude, nonempty, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, lift, add]
  cases sign : Worker.neg w with
  | false =>
    have src := Worker.positive_interval xs w valid.1 sign
    obtain ⟨words, call, result⟩ := select xs (by rwa [first, last])
    rw [sign] at result
    simp only [Worker.neg] at sign
    dsimp only [lo] at call sub
    simp only [sign, Bool.false_eq_true, ↓reduceIte, call, bind_tc_ok, sub, mul, spec_ok]
    exact result
  | true =>
    obtain ⟨ys, run, eq⟩ := spec_imp_exists
      (Worker.magnitude_loop_spec xs w scratch valid live sign lo stop first last)
    obtain ⟨words, call, result⟩ := select ys eq
    rw [sign] at result
    simp only [Worker.neg] at sign
    dsimp only [lo] at call run sub
    simp only [sign, ↓reduceIte, run, call, bind_tc_ok, sub, mul, spec_ok]
    exact result

/-- info: 'Navier.ExactSumCapture.magnitude_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms magnitude_spec

end
end Navier.ExactSumCapture
