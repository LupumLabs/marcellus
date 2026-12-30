import Navier.WideCapture.Jumps

/-! A range check on the computed row controls the underflow allowance. -/

namespace Navier.WideCapture

open Aeneas Aeneas.Std Result WP NavierWideCapture
open Navier.ExactSumCapture
open Navier.SourceProofs.Word (exponent fraction magnitude)
open Navier.ExactRoundCapture (signedBy)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (spacing spacing_pos value_eq)

namespace Row

/-- At least 2^-961 and finite. Keeping the sign bit in the shift
rejects all negative words along with infinities and NaNs. -/
def Ordinary (word : U64) : Prop :=
  61 < word.val / 2^52 ∧ word.val / 2^52 < 2047

theorem ordinary (word : U64) :
    NavierExactRoundCapture.rounding.ordinary_square_row word
      ⦃ yes => (yes = true ↔ Ordinary word) ⦄ := by
  obtain ⟨high, shift, val, _⟩ := spec_imp_exists
    (U64.ShiftRight_IScalar_spec word 52#i32 (by decide) (by decide))
  rw [Nat.shiftRight_eq_div_pow] at val
  change high.val = word.val / 2^52 at val
  simp! only [NavierExactRoundCapture.rounding.ordinary_square_row, shift, bind_tc_ok, Ordinary,
    ← val]
  split <;> simp only [spec_ok, decide_eq_true_eq] <;> scalar_tac

theorem Ordinary.range {word : U64} (h : Ordinary word) :
    exponent word < 2047 ∧ 2^113 * spacing 0 ≤ realValue word := by
  obtain ⟨lo, hi⟩ := h
  have e : exponent word = word.val / 2^52 :=
    Nat.mod_eq_of_lt (lt_trans hi (by decide : 2047 < 2^11))
  have sign : negative word = false := by
    unfold negative
    rw [decide_eq_false_iff_not]
    omega
  have size : 2^113 ≤ magnitude word := by
    rw [magnitude, if_neg (by omega), show (113 : ℕ) = 52 + 61 by decide, pow_add]
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨by omega, ?_⟩
  rw [value_eq, sign, signedBy, if_neg (by decide)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (spacing_pos 0).le

/-- Across one row even two absolute half-spacing allowances per
jump cost at most one unit roundoff relative to the accepted result. -/
theorem Ordinary.allowance {word : U64} (h : Ordinary word)
    (n : ℕ) (count : n ≤ 2^60) :
    n * spacing 0 ≤ realValue word / 2^53 := by
  rw [le_div_iff₀ (by positivity), mul_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (spacing_pos 0).le) h.range.2
  have upper : (n : ℝ) ≤ 2^60 := by exact_mod_cast count
  exact (mul_le_mul_of_nonneg_right upper (by positivity : (0:ℝ) ≤ 2^53)).trans
    (by rw [← pow_add])

end Row

/-- info: 'Navier.WideCapture.Row.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Row.ordinary

/-- info: 'Navier.WideCapture.Row.Ordinary.allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Row.Ordinary.allowance

end
end Navier.WideCapture
