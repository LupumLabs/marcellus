import Navier.ExactRoundCapture.Limbs

/-! Total correctness of the captured little-endian binary64 conversion. -/

namespace Navier.ExactRoundCapture

open Aeneas Aeneas.Std Result WP NavierExactRoundCapture
open Navier.Semantics.BinaryEncoding

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.UnitSignCapture (radix value)

/-- The active slice is small enough for every signed bit position,
including the extended stage exponents and division padding. -/
def Fits (xs : Words) (base : ℤ) : Prop :=
  -(2^31) ≤ base ∧ base + 64 * (xs.val.length : ℤ) ≤ 2^31

private theorem position (base : I64) (i : Usize)
    (lo : -(2^31) ≤ base.val) (hi : base.val + 64 * (i.val : ℤ) ≤ 2^31) :
    ∃ d w : I64, 64#i64 * UScalar.hcast .I64 i = ok d ∧
      base + d = ok w ∧ w.val = base.val + 64 * i.val := by
  have cast : (UScalar.hcast .I64 i).val = i.val := by
    simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 i (by scalar_tac)
  obtain ⟨d, mul, hd⟩ := spec_imp_exists (I64.mul_spec
    (x := 64#i64) (y := UScalar.hcast .I64 i) (by scalar_tac) (by scalar_tac))
  rw [cast] at hd
  change d.val = 64 * (i.val : ℤ) at hd
  obtain ⟨w, add, hw⟩ := spec_imp_exists (I64.add_spec
    (x := base) (y := d) (by scalar_tac) (by scalar_tac))
  exact ⟨d, w, mul, add, by rw [hw, hd]⟩

private theorem next_spec (xs : Words) (i : Usize) (inside : i.val < xs.val.length) :
    (if i = 0#usize then ok 0#u64
     else do let j ← i - 1#usize
             Slice.index_usize xs j) = ok (previous xs i.val) := by
  by_cases empty : i = 0#usize
  · subst i
    rfl
  obtain ⟨j, sub, hj, _⟩ := spec_imp_exists (Usize.sub_spec
    (x := i) (y := 1#usize) (by scalar_tac))
  change j.val = i.val - 1 at hj
  simp only [if_neg empty, sub, bind_tc_ok, read xs j (by omega), previous,
    if_neg (show i.val ≠ 0 by scalar_tac), hj]

private theorem sticky_spec (xs : Words) (i : Usize) (r : ℝ) (extra low : Bool)
    (inside : i.val < xs.val.length) (tail : Tail xs r extra) :
    (if low then ok true else if extra then ok true else
      if i > 1#usize then do let j ← i - 1#usize
                             rounding.any_below xs j
      else ok false) ⦃ sticky => sticky = true ↔ low = true ∨ 0 < below xs i.val r ⦄ := by
  rw [tail.positive]
  by_cases a : low = true
  · simp [a]
  by_cases b : extra = true
  · simp [a, b]
  by_cases long : i > 1#usize
  · obtain ⟨j, sub, hj, _⟩ := spec_imp_exists (Usize.sub_spec
      (x := i) (y := 1#usize) (by scalar_tac))
    change j.val = i.val - 1 at hj
    simp only [if_pos long, sub, bind_tc_ok, a, b, Bool.false_eq_true, ↓reduceIte, false_or, ← hj]
    exact any_spec xs j (by omega)
  have none : i.val - 1 = 0 := by scalar_tac
  simp [a, b, long, none, Navier.UnitSignCapture.value_zero]

/-- The captured converter terminates and rounds once, including when
the exact value has a nonzero remainder below all retained words. -/
theorem binary64_spec (xs : Words) (base : I64) (neg extra : Bool) (r : ℝ)
    (tail : Tail xs r extra) (within : Fits xs base.val) :
    rounding.binary64 xs base neg extra ⦃ word => Rounded (amount xs base.val r) neg word ⦄ := by
  obtain ⟨n, used, h⟩ := spec_imp_exists (used_spec xs)
  simp only [rounding.binary64, used, bind_tc_ok]
  by_cases empty : n = 0#usize
  · have zero : magnitude xs = 0 := by rw [← h.same, empty]; rfl
    have rest := tail.shallow (by rw [zero, radix]; norm_num)
    simp only [if_pos empty, amount, zero, rest, Nat.cast_zero, add_zero, zero_mul]
    exact at_zero 0 neg le_rfl (by rw [mul_zero]; exact spacing_pos 0)
  obtain ⟨i, sub, hi, _⟩ := spec_imp_exists (Usize.sub_spec
    (x := n) (y := 1#usize) (by scalar_tac))
  change i.val = n.val - 1 at hi
  have pos : 0 < n.val := by scalar_tac
  have len := h.bounded
  have inside : i.val < xs.val.length := by omega
  have head := tail.decompose base.val i.val
    (by rw [show i.val + 1 = n.val by omega]; exact h.same) (by rw [hi]; exact h.nonzero pos)
  obtain ⟨lo, high⟩ := within
  have upper : base.val + 64 * (i.val : ℤ) ≤ 2^31 := by omega
  obtain ⟨d, w, mul, add, hw⟩ := position base i lo upper
  obtain ⟨choice, grid, result⟩ := spec_imp_exists
    (grid_spec xs.val[i.val]! w head.live (by omega))
  rw [hw] at result
  simp only [if_neg empty, sub, bind_tc_ok, read xs i inside, lift, mul, add, grid]
  cases choice with
  | Zero => exact head.tiny neg result
  | Overflow => exact head.huge neg result
  | Finite s g =>
    obtain ⟨p, low, pair, pack⟩ := head.convert result neg
    obtain ⟨sticky, scan, mark⟩ := spec_imp_exists (sticky_spec xs i r extra low inside tail)
    simp! only [next_spec xs i inside, pair, scan, bind_tc_ok]
    exact pack sticky mark

/-- info: 'Navier.ExactRoundCapture.binary64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binary64_spec

end
end Navier.ExactRoundCapture
