import Navier.StepReciprocalCapture.Quotient
import Mathlib.Tactic.Ring

/-! Compare binary64 words with a quotient on a grid of spacing `2^j`
in least-subnormal units. The hidden bit supplies one exponent unit.
The next word can be a full binade higher, or even infinity. -/

namespace Navier.StepReciprocalCapture

open Aeneas Aeneas.Std Navier.SourceProofs.Word

set_option autoImplicit false
set_option exponentiation.threshold 4096

/-- Shift zero is common to the subnormals and the first normal binade. -/
theorem decompose (w : U64) (finite : w.val < infinity) :
    ∃ i x : ℕ, w.val = i * bit + x ∧ magnitude w = x * 2 ^ i ∧
      x < 2 * bit ∧ (0 < i → bit ≤ x) ∧ i ≤ 2045 := by
  have bound : w.val / bit < 2047 := (Nat.div_lt_iff_lt_mul (by decide : 0 < bit)).mpr finite
  have exp : exponent w = w.val / bit := Nat.mod_eq_of_lt (lt_trans bound (by decide : 2047 < 2 ^ 11))
  have split : bit * (w.val / bit) + fraction w = w.val := Nat.div_add_mod _ _
  have small := fraction_bound w
  cases h : w.val / bit with
  | zero =>
    rw [h, mul_zero, zero_add] at split
    refine ⟨0, fraction w, by rw [zero_mul, zero_add, split], ?_, ?_, by omega, by decide⟩
    · simp [magnitude, exp, h]
    · unfold bit
      omega
  | succ i =>
    rw [h] at split
    refine ⟨i, bit + fraction w, ?_, ?_, ?_, fun _ => Nat.le_add_right _ _, by omega⟩
    · rw [← split, Nat.mul_succ, Nat.mul_comm bit i, Nat.add_assoc]
    · rw [magnitude, exp, h, if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one]
    · unfold bit
      omega

theorem grid_le (w : U64) (finite : w.val < infinity) (j q : ℕ)
    (low : 0 < j → bit ≤ q) (high : q ≤ 2 * bit) (before : w.val ≤ j * bit + q) :
    magnitude w ≤ q * 2 ^ j := by
  obtain ⟨i, x, raw, val, hx, lo, _⟩ := decompose w finite
  rw [val]
  unfold bit at *
  rcases lt_trichotomy i j with smaller | rfl | larger
  · calc
      _ ≤ (2 * q) * 2 ^ i := Nat.mul_le_mul_right _ (by have := low (by omega); omega)
      _ = q * 2 ^ (i+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) smaller)
  · exact Nat.mul_le_mul_right _ (by omega)
  · have lower := lo (by omega)
    have next : i = j + 1 := by omega
    rw [next, pow_succ, Nat.mul_comm _ 2, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

/-- If a larger finite encoding exists, it is at least one grid unit above
the quotient. When the binade changes the gap can be larger. -/
theorem grid_gt (w : U64) (finite : w.val < infinity) (j q : ℕ)
    (low : 0 < j → bit ≤ q) (high : q ≤ 2 * bit) (after : j * bit + q < w.val) :
    (q + 1) * 2 ^ j ≤ magnitude w := by
  obtain ⟨i, x, raw, val, hx, lo, _⟩ := decompose w finite
  rw [val]
  unfold bit at *
  rcases lt_trichotomy i j with smaller | rfl | larger
  · have := low (by omega)
    omega
  · exact Nat.mul_le_mul_right _ (by omega)
  · have lower := lo (by omega)
    by_cases next : i = j + 1
    · rw [next, pow_succ, Nat.mul_comm _ 2, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    calc
      _ ≤ (4 * x) * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
      _ = x * 2 ^ (j + 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem grid_floor (w : U64) (finite : w.val < infinity) (j k m : ℕ)
    (positive : 0 < m) (low : 0 < j → bit ≤ 2 ^ k / m) (high : 2 ^ k / m ≤ 2 * bit) :
    w.val ≤ j * bit + 2 ^ k / m ↔ magnitude w * m ≤ 2 ^ (k + j) := by
  rw [pow_add]
  constructor
  · intro fits
    calc
      _ ≤ (2 ^ k / m * 2 ^ j) * m := Nat.mul_le_mul_right _ (grid_le w finite j _ low high fits)
      _ = m * (2 ^ k / m) * 2 ^ j := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
  · intro allowed
    by_contra! after
    have tooLarge : 2 ^ k * 2 ^ j < magnitude w * m := by
      calc
        _ < m * (2 ^ k / m + 1) * 2 ^ j :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_mul_div_succ _ positive) (Nat.two_pow_pos _)
        _ = ((2 ^ k / m + 1) * 2 ^ j) * m := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (grid_gt w finite j _ low high after)
    exact not_lt.mpr allowed tooLarge

end Navier.StepReciprocalCapture
