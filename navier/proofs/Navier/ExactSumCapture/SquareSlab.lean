import Navier.ExactSumCapture.SquareInsert

/-! Exact finite face squares with a single window scan per slab. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.UnitSignCapture (limbs_repeat value_eq_zero_iff)
open Worker (Acc Good)

namespace Squares

def total (xs : List U64) : ℤ := (xs.map integer).sum

def normSq (xs : List U64) : ℝ := (xs.map fun x => realValue x ^ 2).sum

theorem positive (xs : List U64) : 0 ≤ total xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => exact add_nonneg (nonnegative x) ih

theorem total_value (xs : List U64) (hf : FiniteInputs xs) :
    (total xs : ℝ) / 2^4352 = normSq xs := by
  induction xs with
  | nil => simp [total, normSq]
  | cons x xs ih =>
    change ((↑(integer x + total xs) : ℝ) / _) = realValue x ^ 2 + normSq xs
    rw [Int.cast_add, add_div, square x (hf x (by simp)), ih (fun y h => hf y (by simp [h]))]

private theorem bound (xs : List U64) (hf : FiniteInputs xs) :
    total xs ≤ xs.length * (2:ℤ)^6400 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact add_le_add (size x (hf x (by simp))) (ih (fun y h => hf y (by simp [h])))

theorem room (xs : List U64) (hf : FiniteInputs xs) (count : xs.length < 2^64) :
    total xs < base^135 := by
  apply (bound xs hf).trans_lt
  have h : (xs.length : ℤ) < 2^64 := by exact_mod_cast count
  exact (mul_lt_mul_of_pos_right h (show (0 : ℤ) < 2^6400 by positivity)).trans_le (by decide)

def fill (words : Storage) : List U64 → Result Storage
  | [] => ok words
  | x :: xs => do
    let next ← kulisch.add_square words x
    fill next xs

private theorem fill_spec (words : Storage) (xs : List U64) (hf : FiniteInputs xs)
    (high : above words 135) (fits : mass words + total xs < base^135) :
    fill words xs ⦃ ys => above ys 135 ∧ mass ys = mass words + total xs ⦄ := by
  induction xs generalizing words with
  | nil => simpa [fill, total] using high
  | cons x xs ih =>
    change mass words + (integer x + total xs) < _ at fits
    have nextFits : mass words + integer x < base^135 := (le_add_of_nonneg_right (a := mass words + integer x) (positive xs)).trans_lt
      (by rwa [add_assoc])
    obtain ⟨next, call, valid, value⟩ := spec_imp_exists
      (add_square words x (hf x (by simp)) high nextFits)
    rw [fill, call, bind_tc_ok]
    have eq : mass next + total xs = mass words + total (x :: xs) := by rw [value, add_assoc]; rfl
    rw [← eq]
    exact ih next (fun y h => hf y (by simp [h])) valid (by rw [eq]; exact fits)

/-- A worker starts with zeroed storage and trims the window once,
after the entire slab, including the empty and all-zero cases. -/
def slab (xs : List U64) : Result Acc := do
  let words ← fill zeroWords xs
  kulisch.squares_window words

theorem slab_spec (xs : List U64) (hf : FiniteInputs xs) (count : xs.length < 2^64) :
    ∃ acc, slab xs = ok acc ∧ Good acc ∧ stored acc.2 acc.1 = total xs := by
  have zero : mass zeroWords = 0 := by
    rw [mass, Int.natCast_eq_zero]
    exact (value_eq_zero_iff _ _).mpr fun i _ => limbs_repeat _ i
  have fits := room xs hf count
  obtain ⟨ys, run, high, value⟩ := spec_imp_exists
    (fill_spec zeroWords xs hf (fun i _ _ => limbs_repeat _ i) (by rwa [zero, zero_add]))
  rw [zero, zero_add] at value
  obtain ⟨acc, close, valid, eq⟩ := spec_imp_exists (finish ys high (by rwa [value]))
  exact ⟨acc, by rw [slab, run, bind_tc_ok]; exact close, valid, eq.trans value⟩

end Squares

/-- info: 'Navier.ExactSumCapture.Squares.slab_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Squares.slab_spec

/-- info: 'Navier.ExactSumCapture.Squares.total_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Squares.total_value

end
end Navier.ExactSumCapture
