import Navier.ExactSumCapture.Insert

/-! Negating a canonical worker sum. The first stored word is nonzero,
so only that word receives the carry from the implicit low zeros. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.SourceProofs.Word (exponent magnitude)
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.UnitSignCapture (radix value digit_lt)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

namespace Worker

def debit (x : U64) (neg first : Bool) : ℤ :=
  if neg then if first then x.val - base else x.val + 1 - base else x.val

theorem magnitude_spec (x : U64) (neg first : Bool) (low : first = true → x ≠ 0#u64) :
    kulisch.magnitude_digit x neg first ⦃ m =>
      direction neg * (m.val : ℤ) = debit x neg first ⦄ := by
  have width := digit_lt x
  induction neg with
  | false => simp [kulisch.magnitude_digit, debit, direction]
  | true =>
    induction first with
    | false =>
      have invert : (~~~x).val = radix - 1 - x.val := BitVec.toNat_not
      simp [kulisch.magnitude_digit, debit, direction, invert, base]
      unfold radix at *
      omega
    | true =>
      have nz : x.val ≠ 0 := fun h => low rfl (UScalar.eq_of_val_eq h)
      have flip : (core.num.U64.wrapping_sub 0#u64 x).val = radix - x.val := by
        have size : UScalar.size .U64 = radix := by norm_num [U64.size, U64.numBits, radix]
        rw [core.num.U64.wrapping_sub_val_eq, size, show (0#u64).val = 0 by rfl, zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      simp [kulisch.magnitude_digit, debit, direction, flip, base]
      unfold radix at *
      omega

def neg (w : Window) : Bool := w.sign_ext != 0#u64

def first (w : Window) (i : ℕ) : Bool := decide (w.lo.val = i)

def digit (xs : Storage) (w : Window) (i : ℕ) : ℤ :=
  debit xs.val[i]! (neg w) (first w i)

/-- Integer represented by the consumed prefix. Start sign extension
only after the first active digit has been consumed. -/
def prefixValue (xs : Storage) (w : Window) (n : ℕ) : ℤ :=
  (value xs.val n : ℤ) + if w.lo.val < n then sign w.sign_ext * base^n else 0

theorem start (xs : Storage) (w : Window) (hw : Canonical xs w) :
    prefixValue xs w w.lo.val = 0 := by
  have zero := (Navier.UnitSignCapture.value_eq_zero_iff xs.val w.lo.val).mpr hw.lowZeros
  simp [prefixValue, zero]

theorem finish (xs : Storage) (w : Window) (live : w.lo.val ≤ w.hi.val) :
    prefixValue xs w (w.hi.val+1) = stored xs w := by
  simp [prefixValue, stored, atWidth, live]

theorem advance (xs : Storage) (w : Window) (i : ℕ) (lo : w.lo.val ≤ i) :
    prefixValue xs w (i+1) = prefixValue xs w i + digit xs w i * base^i := by
  have above : w.lo.val < i+1 := by omega
  rcases lo.eq_or_lt with eq | lt
  · simp only [prefixValue, digit, debit, first, neg, sign, eq,
      lt_self_iff_false, if_false, decide_true, Navier.UnitSignCapture.value_succ,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ, base, bne_iff_ne]
    by_cases h : w.sign_ext = 0#u64 <;> simp [h]
    ring
  · simp only [prefixValue, if_pos above, if_pos lt, digit, debit, first, neg, sign, lt.ne,
      decide_false, Navier.UnitSignCapture.value_succ, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, pow_succ, base, bne_iff_ne]
    by_cases h : w.sign_ext = 0#u64 <;> simp [h]
    ring

theorem nonzero_low (xs : Storage) (w : Window) (hw : Canonical xs w)
    (live : w.lo.val ≤ w.hi.val) : xs.val[w.lo.val]! ≠ 0#u64 := by
  rcases hw.active with eq | test
  · rw [eq] at live
    exact False.elim ((by decide : ¬empty.lo.val ≤ empty.hi.val) live)
  · exact test.2.1

theorem digit_spec (xs : Storage) (w : Window) (i : ℕ)
    (hw : Canonical xs w) (live : w.lo.val ≤ w.hi.val) :
    kulisch.magnitude_digit xs.val[i]! (neg w) (first w i) ⦃ m =>
      direction (neg w) * (m.val : ℤ) = digit xs w i ⦄ := by
  apply magnitude_spec
  intro isFirst
  have same : w.lo.val = i := of_decide_eq_true isFirst
  rw [← same]
  exact nonzero_low xs w hw live


private theorem orient (s : Bool) (x : ℤ) :
    direction s * (direction s * x) = x := by
  cases s <;> simp [direction]

/-- Traversal of a canonical magnitude has no internal cancellation. -/
theorem ordered (xs : Storage) (w : Window) (hw : Canonical xs w)
    (live : w.lo.val ≤ w.hi.val) (i j : ℕ) (lo : w.lo.val ≤ i) (le : i ≤ j) :
    direction (neg w) * prefixValue xs w i ≤ direction (neg w) * prefixValue xs w j := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    obtain ⟨m, _, exactDigit⟩ := spec_imp_exists (digit_spec xs w j hw live)
    rw [advance xs w j (lo.trans hj), mul_add, ← mul_assoc, ← exactDigit, orient]
    exact ih.trans (le_add_of_nonneg_right (by unfold base; positivity))

theorem magnitude (xs : Storage) (w : Window) (hw : Canonical xs w)
    (live : w.lo.val ≤ w.hi.val) (i : ℕ) (lo : w.lo.val ≤ i) :
    direction (neg w) * prefixValue xs w i = |prefixValue xs w i| := by
  have pos := ordered xs w hw live _ _ le_rfl lo
  rw [start xs w hw, mul_zero] at pos
  rw [← abs_of_nonneg pos, abs_mul]
  have one : |direction (neg w)| = 1 := by cases neg w <;> decide
  rw [one, one_mul]

theorem prefix_le (xs : Storage) (w : Window) (hw : Canonical xs w)
    (live : w.lo.val ≤ w.hi.val) (i : ℕ) (lo : w.lo.val ≤ i) (hi : i ≤ w.hi.val + 1) :
    |prefixValue xs w i| ≤ |stored xs w| := by
  have le := ordered xs w hw live i _ lo hi
  rw [magnitude xs w hw live i lo, magnitude xs w hw live _ (lo.trans hi),
    finish xs w live] at le
  exact le

end Worker
end
/-- info: 'Navier.ExactSumCapture.Worker.magnitude_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.magnitude_spec

/-- info: 'Navier.ExactSumCapture.Worker.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.advance

/-- info: 'Navier.ExactSumCapture.Worker.digit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.digit_spec

/-- info: 'Navier.ExactSumCapture.Worker.prefix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.prefix_le

end Navier.ExactSumCapture
