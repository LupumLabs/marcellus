import Navier.WideCapture.RowError

/-! Finite doubling in the tangential no-slip ghost calculation. -/

namespace Navier.WideCapture

open Aeneas Aeneas.Std Result WP NavierWideCapture
open Navier.ExactSumCapture
open Navier.SourceProofs.Word (exponent fraction magnitude)
open Navier.ExactRoundCapture (signedBy)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (Correct signedBy value_eq spacing overflow_eq)
open Navier.SourceProofs.Word (fraction_bound)

/-- Construct the doubled magnitude in the same sign half of the
binary64 encoding. The subnormal case can enter the first binade. -/
private theorem doubled {w : U64} (range : exponent w < 2046) :
    ∃ y : U64, exponent y < 2047 ∧ realValue y = 2 * realValue w := by
  let bits := if exponent w = 0 then w.val + fraction w else w.val + 2^52
  have limit : w.val < 2^64 := w.hBounds
  have fits : bits < 2^64 := by
    unfold bits exponent fraction at *
    split <;> omega
  let y : U64 := UScalar.ofNatCore bits fits
  have word : y.val = bits := UScalar.ofNatCore_val_eq _
  have sign : negative y = negative w := by
    rw [negative, negative, decide_eq_decide, word]
    unfold bits exponent fraction at *
    split <;> omega
  have size : exponent y < 2047 ∧ magnitude y = 2 * magnitude w := by
    by_cases sub : exponent w = 0
    · have parts : exponent y ≤ 1 ∧ 2^52 * exponent y + fraction y = 2 * fraction w := by
        have val : y.val = w.val + fraction w := word.trans (if_pos sub)
        unfold exponent fraction at *
        exact ⟨by omega, by omega⟩
      rw [magnitude, magnitude, if_pos sub]
      by_cases small : exponent y = 0
      · rw [if_pos small]
        omega
      rw [if_neg small, show exponent y = 1 by omega, Nat.sub_self, pow_zero, Nat.mul_one]
      omega
    · have parts : exponent y = exponent w + 1 ∧ fraction y = fraction w := by
        have val : y.val = w.val + 2^52 := word.trans (if_neg sub)
        unfold exponent fraction at *
        exact ⟨by omega, by omega⟩
      refine ⟨by omega, ?_⟩
      rw [magnitude, magnitude, if_neg sub, if_neg (by omega), parts.1, parts.2,
        Nat.add_sub_cancel, show (2:ℕ)^(exponent w) = 2^(exponent w - 1) * 2 by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      ring
  refine ⟨y, size.1, ?_⟩
  rw [value_eq, value_eq, sign, size.2, Nat.cast_mul, Nat.cast_ofNat]
  cases negative w <;> simp [signedBy, mul_assoc]

private theorem top {w : U64} (large : exponent w = 2046) :
    Navier.ExactRoundCapture.overflow ≤ |2 * realValue w| := by
  have lo : 2^2097 ≤ magnitude w := by
    rw [magnitude, large, if_neg (by decide),
      show (2097 : ℕ) = 52 + (2046 - 1) by decide, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have scale : (2:ℝ)^2097 * spacing 0 = (2:ℝ)^1023 := by
    rw [← zpow_natCast, spacing, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    exact zpow_natCast 2 1023
  have le := mul_le_mul_of_nonneg_right (show (2:ℝ)^2097 ≤ magnitude w by exact_mod_cast lo)
    (Navier.ExactRoundCapture.spacing_pos 0).le
  rw [scale] at le
  rw [overflow_eq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), value_eq]
  have pos := Navier.ExactRoundCapture.spacing_pos 0
  have nn : 0 ≤ (magnitude w : ℝ) * spacing 0 := by positivity
  cases negative w <;> simp only [signedBy, Bool.false_eq_true, ↓reduceIte, abs_neg,
    abs_of_nonneg nn] <;> linarith

/-- In a finite no-slip reflection only the subtraction may round. -/
theorem twice {w : U64} (finite : exponent w < 2047) {y : ℝ}
    (h : Row.Step (2 * realValue w) y) : y = 2 * realValue w := by
  obtain ⟨v, _, fv, correct, rfl⟩ := h
  have range : exponent w < 2046 := by
    by_contra! large
    exact not_le_of_gt (correct.finite.mp fv) (top (w := w) (by omega))
  obtain ⟨exact, ok, eq⟩ := doubled range
  have h := (correct.nearest fv exact ok).minimal
  rw [eq, sub_self, abs_zero] at h
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp h)).symm

/-- info: 'Navier.WideCapture.twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twice

end
end Navier.WideCapture
