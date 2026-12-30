import Navier.RK3Capture.GroupSamples

/-! Recover finiteness from the samples in a measured mass or kinetic energy. -/

namespace Navier.RK3Capture

open Aeneas.Std
open Navier.ExactSumCapture (realValue)
open Navier.SourceProofs.Word (exponent)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

namespace Weighted

open Navier.SourceProofs.Word (magnitude exponent_bound magnitude_bound)
open Navier.ExactRoundCapture (value_eq signedBy spacing spacing_pos)

private theorem abs_word (x : U64) : |realValue x| = magnitude x * spacing 0 := by
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) (magnitude x)) (spacing_pos 0).le
  rw [value_eq, signedBy]
  split <;> simp [abs_of_nonneg h]

/-- The total integer decoding assigns a magnitude of at least
2^2098 units to an all-ones exponent. Such a word can never stand
for the real value of a finite sample. -/
theorem Sample.finite_of_value {x : U64} {s : Sample} (equal : s.value = realValue x) :
    exponent x < 2047 := by
  have same := congrArg abs equal
  rw [Sample.value, abs_word, abs_word] at same
  have mag : magnitude s.bits = magnitude x := by
    exact_mod_cast mul_right_cancel₀ (spacing_pos 0).ne' same
  have lt := magnitude_bound s.bits s.finite
  rw [mag] at lt
  by_contra! over
  have full : exponent x = 2047 := by have := exponent_bound x; omega
  rw [magnitude, full, if_neg (by decide)] at lt
  have big : (2:ℕ)^2098 ≤ (2^52 + Navier.SourceProofs.Word.fraction x) * 2^(2047-1) := by
    rw [show (2098:ℕ) = 52 + (2047-1) by decide, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right (2^52) _)
  exact lt.not_ge big

end Weighted

/-- info: 'Navier.RK3Capture.Weighted.Sample.finite_of_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.Sample.finite_of_value

end
end Navier.RK3Capture
