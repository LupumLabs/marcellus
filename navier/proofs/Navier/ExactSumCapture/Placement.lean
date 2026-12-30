import Navier.ExactSumCapture.Shift
import Navier.Arithmetic.TripleRow
import Mathlib.Data.Real.Basic

/-! Binary64 inputs in units of the least bit of the Kulisch accumulator. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.SourceProofs.Word
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open Navier.UnitSignCapture (value radix)

set_option autoImplicit false
set_option exponentiation.threshold 16384

def negative (bits : U64) : Bool := decide (bits.val / 2 ^ 63 ≠ 0)

def singleton (m : U64) : Words :=
  ⟨[m], (show 1 ≤ 4294967295 by decide).trans Usize.cMax_bound_concrete.1⟩

def position (e : I32) : ℕ := (e.val + 4352).toNat

def offset (e : I32) : U32 :=
  UScalar.ofNatCore (position e % 64)
    ((Nat.mod_lt _ (by decide)).trans (by decide : 64 < 2 ^ UScalarTy.U32.numBits))

def units (bits : U64) : ℤ := signedWord bits * 2 ^ 3278

/-- The guard limb at index 135 is never addressed by an individual input. -/
theorem placement (bits : U64) (finite : exponent bits < 2047) :
    ∃ m e words len,
      kulisch.unpack bits = ok (m, e) ∧
      kulisch.shift (singleton m) (offset e) = ok (words, len) ∧
      position e / 64 + len.val ≤ 135 ∧ len.val ≤ 2 ∧
      direction (negative bits) * value words.val len.val * base ^ (position e / 64) =
        units bits := by
  obtain ⟨m, e, call, _, lo, hi, magnitudeEq⟩ := unpack_fixed bits finite
  have offsetEq : (offset e).val = position e % 64 := UScalar.ofNatCore_val_eq _
  obtain ⟨⟨words, len⟩, shift, length, shifted, _⟩ := spec_imp_exists
    (shift_spec (singleton m) (offset e) (show 1 ≤ 4 by decide) (by rw [offsetEq]; omega))
  have short : len.val ≤ 2 := length
  refine ⟨m, e, words, len, call, shift, ?_, short, ?_⟩
  · unfold position
    omega
  · have first : value (singleton m).val (singleton m).val.length = m.val := by
      change 0 + m.val * radix ^ 0 = m.val
      simp
    change value words.val len.val = _ at shifted
    have placed : value words.val len.val * radix ^ (position e / 64) = magnitude bits * 2 ^ 3278 := by
      rw [shifted, first, offsetEq, mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div]
      exact magnitudeEq
    have signed : direction (negative bits) * (magnitude bits : ℤ) = signedWord bits := by
      simp only [direction, negative, decide_eq_true_eq, signedWord]
      split_ifs <;> simp_all only [one_mul, neg_one_mul]
    rw [mul_assoc, base, ← Nat.cast_pow, ← Nat.cast_mul, placed, Nat.cast_mul, ← mul_assoc,
      signed, units]
    simp

def realValue (bits : U64) : ℝ := (rationalWord bits : ℝ)

theorem units_real (bits : U64) :
    (units bits : ℝ) / 2 ^ 4352 = realValue bits := by
  simp only [units, realValue, rationalWord, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
    Rat.cast_ofNat, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [show (4352 : ℕ) = 1074 + 3278 by decide, pow_add]
  exact mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num))

/-- One to four binary64 factors, as in the velocity and scalar ledgers. -/
def productUnits (xs : List U64) : ℤ :=
  (xs.map signedWord).prod * 2 ^ (4352 - 1074 * xs.length)

theorem product_singleton (bits : U64) : productUnits [bits] = units bits := by
  simp [productUnits, units]

private theorem raw_product (xs : List U64) :
    ((xs.map signedWord).prod : ℤ) / (2 : ℝ) ^ (1074 * xs.length) =
      (xs.map realValue).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, Int.cast_mul, List.length_cons, Nat.mul_succ]
    rw [pow_add, mul_comm _ ((2 : ℝ) ^ 1074), ← div_mul_div_comm, ih]
    simp only [realValue, rationalWord, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]

/-- Four least subnormals still leave 56 low bits of headroom. -/
theorem product_real (xs : List U64) (arity : xs.length ≤ 4) :
    (productUnits xs : ℝ) / 2 ^ 4352 = (xs.map realValue).prod := by
  let n := 1074 * xs.length
  have cover : (2 : ℝ) ^ 4352 = 2 ^ n * 2 ^ (4352 - n) := by
    rw [← pow_add, Nat.add_sub_of_le (show n ≤ 4352 by unfold n; omega)]
  simp only [productUnits, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [cover]
  exact (mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num))).trans (raw_product xs)

private theorem factor_bound (xs : List U64) (finite : ∀ x ∈ xs, exponent x < 2047) :
    (xs.map signedWord).prod.natAbs ≤ 2 ^ (2098 * xs.length) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : (signedWord x).natAbs ≤ 2 ^ 2098 := by
      have h := (magnitude_bound x (finite x (by simp))).le
      unfold signedWord
      split <;> simpa using h
    simp only [List.map_cons, List.prod_cons, Int.natAbs_mul, List.length_cons, Nat.mul_succ]
    rw [pow_add, mul_comm _ ((2 : ℕ) ^ 2098)]
    exact Nat.mul_le_mul hx (ih (fun y hy => finite y (by simp [hy])))

theorem product_bound (xs : List U64) (arity : xs.length ≤ 4)
    (finite : ∀ x ∈ xs, exponent x < 2047) :
    (productUnits xs).natAbs ≤ 2 ^ 8448 := by
  unfold productUnits
  rw [Int.natAbs_mul, Int.natAbs_pow]
  apply (Nat.mul_le_mul_right _ (factor_bound xs finite)).trans
  change (2 : ℕ) ^ (2098 * xs.length) * 2 ^ (4352 - 1074 * xs.length) ≤ 2 ^ 8448
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def WithinCapacity (xs : List ℤ) : Prop := (xs.map Int.natAbs).sum < radix ^ 135

/-- An absolute budget protects every partial sum, even a tree that groups all
terms of the same sign first. The 136th word is reserved for overflow. -/
theorem fits_products (xs : List (List U64)) (count : xs.length < 2 ^ 192)
    (finite : ∀ row ∈ xs, row.length ≤ 4 ∧ ∀ x ∈ row, exponent x < 2047) :
    WithinCapacity (xs.map productUnits) := by
  have estimate : ((xs.map productUnits).map Int.natAbs).sum ≤ xs.length * 2 ^ 8448 := by
    clear count
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have h := finite x (by simp)
      rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, add_comm]
      exact Nat.add_le_add (ih (fun y hy => finite y (by simp [hy]))) (product_bound x h.1 h.2)
  apply lt_of_le_of_lt estimate
  calc
    _ < 2 ^ 192 * 2 ^ 8448 := Nat.mul_lt_mul_of_pos_right count (Nat.two_pow_pos _)
    _ = radix ^ 135 := by rw [← pow_add, ← pow_mul]

/-- info: 'Navier.ExactSumCapture.placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms placement

/-- info: 'Navier.ExactSumCapture.product_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product_real

/-- info: 'Navier.ExactSumCapture.fits_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fits_products

end Navier.ExactSumCapture
