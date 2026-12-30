import Navier.ExactSumCapture.Window

/-! The full Rust update, including the array borrow and restoration of its untouched words. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.UnitSignCapture (value value_succ value_eq_zero_iff value_of_zero_above)

set_option autoImplicit false

theorem index_cast (i : U16) : (UScalar.cast .Usize i).val = i.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  have small : i.val < 65536 := i.hmax
  have width := Usize.cMax_bound_concrete
  change i.val < 2 ^ System.Platform.numBits
  omega

private theorem extra_sign (left right w ext : U64) (carry sub : Bool)
    (hl : Extension left) (hr : Extension right)
    (call : kulisch.extend left right carry sub = ok (w, ext))
    (zero : w = 0#u64) : ext = 0#u64 := by
  have check : (do
      let pair ← kulisch.extend left right carry sub
      ok (pair.1 != 0#u64 || pair.2 == 0#u64)) = ok true := by
    rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;> cases carry <;> cases sub <;> rfl
  simpa [call, zero] using check

private theorem prepare (xs : Storage) (w : Window) (old top lo : Usize)
    (valid : Canonical xs w) (was : old.val = w.hi.val + 1)
    (order : old.val ≤ top.val) (room : top.val ≤ 135) (lower : lo.val ≤ w.lo.val) :
    ∃ ys, (if w.sign_ext != 0#u64 then kulisch.widen xs old top else ok xs) = ok ys ∧
      atWidth ys top.val w.sign_ext = stored xs w ∧ below ys lo.val ∧ above ys top.val := by
  rcases valid.ext with pos | neg
  · refine ⟨xs, by simp [pos], ?_, ?_, ?_⟩
    · have same := value_of_zero_above xs.val (show w.hi.val + 1 ≤ top.val by omega)
        (fun i hi inside => valid.highZeros i hi (by omega))
      simp only [stored, atWidth, same, pos, sign, ↓reduceIte, zero_mul]
    · exact fun i hi => valid.lowZeros i (by omega)
    · exact fun i past hi => valid.highZeros i (by omega) hi
  · obtain ⟨ys, call, eq, other⟩ := spec_imp_exists (widen_spec xs old top order room)
    have nz : core.num.U64.MAX ≠ 0#u64 := by decide
    have active : w.lo.val ≤ w.hi.val := by
      rcases valid.active with rfl | h
      · exact (nz neg.symm).elim
      · exact h.1
    refine ⟨ys, by simp [neg, nz, call], ?_, ?_, ?_⟩
    · rwa [stored, neg, ← was]
    · intro i hi
      rw [other i (by omega) (Or.inl (by omega)), valid.lowZeros i (by omega)]
    · intro i past hi
      rw [other i hi (Or.inr past), valid.highZeros i (by omega) hi]

theorem restored (xs : Storage) (ys : Words) (start top : ℕ)
    (order : start ≤ top) (room : top ≤ 135) (len : ys.val.length = top - start) :
    (xs.val.setSlice! start ys.val).take top = xs.val.take start ++ ys.val := by
  have width : ys.val.length ≤ xs.val.length - start := by rw [store_size]; omega
  have size : (xs.val.take start ++ ys.val).length = top := by
    rw [List.length_append, List.length_take, store_size]; omega
  simp only [List.setSlice!, min_eq_left width, List.take_length]
  exact size ▸ List.take_left

theorem closed_value (xs : Storage) (top : ℕ) (w ext : U64) (room : top ≤ 135) :
    number (xs.val.take top ++ [w]) ext =
      (value xs.val top : ℤ) + ((w.val : ℤ) + sign ext * base) * base ^ top := by
  have fits : top ≤ xs.val.length := by rw [store_size]; omega
  rw [number_append, take_value _ fits, List.length_take, min_eq_left fits]
  have one : number [w] ext = (w.val : ℤ) + sign ext * base := by simp [number, unsigned, value]
  rw [one]

private theorem upper_index (old stop : Usize) :
    ∃ top, (if stop > old then ok stop else ok old) = ok top ∧
      top.val = max old.val stop.val := by
  split
  · exact ⟨stop, rfl, (max_eq_right (by scalar_tac)).symm⟩
  · exact ⟨old, rfl, (max_eq_left (by scalar_tac)).symm⟩

private theorem lower_index (start old : Usize) :
    ∃ lo, (if start < old then ok start else ok old) = ok lo ∧
      lo.val = min start.val old.val := by
  split
  · exact ⟨start, rfl, (min_eq_left (by scalar_tac)).symm⟩
  · exact ⟨old, rfl, (min_eq_right (by scalar_tac)).symm⟩

/-- Exact storage update even when the sum activates the guard word. Both
operands must fit below the guard, with sign words outside their windows. -/
theorem update_spec (xs : Storage) (w : Window) (start : Usize) (src : Words)
    (fill : U64) (sub : Bool) (valid : Valid xs w) (hr : Extension fill)
    (fits : start.val + src.val.length ≤ 135) :
    kulisch.update xs w start src fill sub ⦃ r =>
      Canonical r.2 r.1 ∧ stored r.2 r.1 =
        stored xs w + direction sub * signed src fill * base ^ start.val ⦄ := by
  obtain ⟨hw, bound⟩ := valid
  obtain ⟨old, oldCall, oldVal⟩ := spec_imp_exists
    (Usize.add_spec (x := UScalar.cast .Usize w.hi) (y := 1#usize) (by rw [index_cast]; scalar_tac))
  obtain ⟨stop, stopCall, stopVal⟩ := spec_imp_exists
    (Usize.add_spec (x := start) (y := src.len) (by scalar_tac))
  rw [index_cast] at oldVal
  change old.val = w.hi.val + 1 at oldVal
  change stop.val = start.val + src.val.length at stopVal
  obtain ⟨top, topCall, upper⟩ := upper_index old stop
  obtain ⟨lo, loCall, lower⟩ := lower_index start (UScalar.cast .Usize w.lo)
  rw [index_cast] at lower
  have room : top.val ≤ 135 := by omega
  have order : start.val ≤ top.val := by omega
  obtain ⟨a, init, initial, low, high⟩ := prepare xs w old top lo hw oldVal (by omega) room (by omega)
  obtain ⟨⟨dst, back⟩, select, region, length, put⟩ := spec_imp_exists
    (Array.index_mut_SliceIndexRangeUsizeSlice.step a { start, «end» := top }
      (by dsimp; scalar_tac) (by dsimp; scalar_tac))
  change dst.val = a.val.slice start.val top.val at region
  change dst.val.length = top.val - start.val at length
  obtain ⟨next, carry, word, ext, add, finish, size, validExt, eq⟩ :=
    aligned_update (a.val.take start.val) dst src w.sign_ext fill sub hw.ext hr (by omega)
  have writes : (back next).val = a.val.setSlice! start.val next.val := put next
  have belowLo : below (back next) lo.val := by
    intro i hi
    rw [writes, List.getElem!_setSlice!_prefix _ _ _ _ (by omega), low i hi]
  have aboveHi : above (back next) top.val := by
    intro i past hi
    rw [writes, List.getElem!_setSlice!_suffix _ _ _ _ (by omega), high i past hi]
  obtain ⟨result, close, canonical, resultEq⟩ := spec_imp_exists
    (close_spec (back next) lo top word ext (by omega) (by omega) belowLo aboveHi validExt
      (extra_sign _ _ _ _ _ _ hw.ext hr finish))
  simp! only [kulisch.update, lift, oldCall, stopCall, topCall, loCall, init, select, add, finish,
    close, bind_tc_ok, spec_ok]
  refine ⟨canonical, ?_⟩
  have original : a.val.take start.val ++ dst.val = a.val.take top.val := by
    rw [region, List.slice, ← List.take_add, Nat.add_sub_of_le order]
  have available : top.val ≤ a.val.length := by rw [store_size]; omega
  have after : (back next).val.take top.val = a.val.take start.val ++ next.val := by
    rw [writes, restored _ _ _ _ order room (by omega)]
  rw [original, ← after, List.length_take, min_eq_left (order.trans available), closed_value _ _ _ _ room,
    number, take_value a.val available, List.length_take, min_eq_left available] at eq
  rw [resultEq, eq, ← initial]
  rfl

/-- info: 'Navier.ExactSumCapture.update_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms update_spec

def Fits (z : ℤ) : Prop := z.natAbs < Navier.UnitSignCapture.radix ^ 135

private theorem inside_digit (lo q scale : ℤ) (hlo : 0 ≤ lo) (hlt : lo < scale)
    (small : -scale < lo + q * scale ∧ lo + q * scale < scale) :
    q = 0 ∨ (q = -1 ∧ 0 < lo) := by
  have pos : 0 < scale := by omega
  by_cases big : 1 ≤ q
  · have := mul_le_mul_of_nonneg_right big pos.le
    rw [one_mul] at this
    omega
  by_cases neg : q ≤ -2
  · have := mul_le_mul_of_nonneg_right neg pos.le
    linarith
  rcases (show q = 0 ∨ q = -1 by omega) with h | h
  · exact Or.inl h
  · rw [h, neg_one_mul] at small
    exact Or.inr ⟨h, by omega⟩

/-- An active guard word exactly detects the two open endpoints, including
the asymmetric two's-complement case at the negative power of two. -/
theorem guard_iff (xs : Storage) (w : Window) (hw : Canonical xs w) :
    w.hi.val < 135 ↔ Fits (stored xs w) := by
  have equi : Fits (stored xs w) ↔ -base ^ 135 < stored xs w ∧ stored xs w < base ^ 135 := by
    unfold Fits
    have power : (Navier.UnitSignCapture.radix ^ 135 : ℕ) = (base ^ 135 : ℤ) := by
      rw [Nat.cast_pow]
    omega
  rw [equi]
  constructor
  · intro h
    have lower : (value xs.val (w.hi.val + 1) : ℤ) < base ^ (w.hi.val + 1) := by
      exact_mod_cast Navier.UnitSignCapture.prefix_bound xs.val (w.hi.val + 1)
    have limit : base ^ (w.hi.val + 1) ≤ base ^ 135 := pow_le_pow_right₀ (by decide) h
    unfold stored atWidth
    rcases hw.ext with positive | negative
    · rw [positive, show sign 0#u64 = 0 by decide, zero_mul, add_zero]
      omega
    · have nz : value xs.val (w.hi.val + 1) ≠ 0 := by
        intro zero
        rcases hw.active with rfl | live
        · exact (show (0#u64) ≠ core.num.U64.MAX by decide) negative
        · exact live.2.1 ((value_eq_zero_iff _ _).mp zero _ (Nat.lt_succ_of_le live.1))
      rw [negative, show sign core.num.U64.MAX = -1 by decide, neg_one_mul]
      omega
  · intro interior
    by_contra outside
    have guard : w.hi.val = 135 := by have := hw.high; omega
    rcases hw.active with rfl | ⟨order, live, last⟩
    · exact (show (0#u16).val ≠ 135 by decide) guard
    rw [guard] at order last
    have lower : (value xs.val 135 : ℤ) < base ^ 135 := by
      exact_mod_cast Navier.UnitSignCapture.prefix_bound xs.val 135
    have eq : stored xs w = (value xs.val 135 : ℤ) +
        ((xs.val[135]!.val : ℤ) + sign w.sign_ext * base) * base ^ 135 := by
      rw [stored, guard, atWidth, value_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ]
      unfold base
      ring
    rw [eq] at interior
    have top := inside_digit _ _ _ (Int.natCast_nonneg _) lower interior
    have bound : (xs.val[135]!.val : ℤ) < base := by
      exact_mod_cast Navier.UnitSignCapture.digit_lt xs.val[135]!
    rcases hw.ext with pos | neg
    · rw [pos, show sign 0#u64 = 0 by decide, zero_mul] at top
      have zero : xs.val[135]! = 0#u64 := UScalar.eq_of_val_eq (by change _ = 0; omega)
      rcases order.eq_or_lt with same | lt
      · exact live (same.symm ▸ zero)
      · exact last lt (zero.trans pos.symm)
    · rw [neg, show sign core.num.U64.MAX = -1 by decide, neg_one_mul] at top
      have full : xs.val[135]! = core.num.U64.MAX := by
        apply UScalar.eq_of_val_eq
        change _ = 18446744073709551615
        have hb : base = 18446744073709551616 := by decide
        omega
      have same : w.lo.val = 135 := order.eq_or_lt.resolve_right (fun lt => last lt (full.trans neg.symm))
      have zero := (value_eq_zero_iff xs.val 135).mpr (by rw [← same]; exact hw.lowZeros)
      omega

/-- info: 'Navier.ExactSumCapture.guard_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guard_iff

end Navier.ExactSumCapture
