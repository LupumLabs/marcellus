import Navier.WideCapture.Rescale

/-! The normalization contract for all input words and shifts. -/

namespace Navier.WideCapture

open Aeneas Aeneas.Std Result WP NavierWideCapture
open Navier.ExactSumCapture
open Navier.SourceProofs.Word (exponent fraction magnitude)
open Navier.ExactRoundCapture (signedBy)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.SourceProofs.Word (exponent_value exponent_bound fraction_value)
open Navier.ExactSumCapture.Stage (NormalDigits)

def Split (x : U64) (power : I64) (p : U64 × I32) : Prop :=
  if exponent x = 2047 then p = (x, 0#i32)
  else if magnitude x = 0 then p = (x, (-536870912)#i32)
  else Rescaled x power p

/-- Includes zeros of either sign and transparent nonfinite payloads. -/
theorem split_spec (x : U64) (power : I64) :
    normalize.split x power ⦃ p => Split x power p ⦄ := by
  obtain ⟨high, shift, val, _⟩ := spec_imp_exists
    (U64.ShiftRight_IScalar_spec x 52#i32 (by decide) (by decide))
  have field := exponent_value x high (by simpa using val)
  have frac := fraction_value x
  simp! only [normalize.split, shift, lift, fraction_mask, sign_mask, bind_tc_ok]
  by_cases nf : exponent x = 2047
  · have eq : high &&& 2047#u64 = 2047#u64 := by scalar_tac
    simp only [if_pos eq, spec_ok, Split, if_pos nf]
  have finite : exponent x < 2047 := by have := exponent_bound x; omega
  rw [if_neg (show high &&& 2047#u64 ≠ 2047#u64 by scalar_tac)]
  by_cases hz : exponent x = 0
  · rw [if_pos (show high &&& 2047#u64 = 0#u64 by scalar_tac)]
    have mag : magnitude x = fraction x := by rw [magnitude, if_pos hz]
    by_cases zero : fraction x = 0
    · simp! only [if_pos (show x &&& 4503599627370495#u64 = 0#u64 by scalar_tac),
        zero_power, bind_tc_ok, spec_ok, Split, if_neg nf, mag, zero, if_true]
    obtain ⟨⟨tail, own⟩, call, digits⟩ := spec_imp_exists
      (subnormal_spec x _ hz frac (by omega))
    simp! only [if_neg (show x &&& 4503599627370495#u64 ≠ 0#u64 by scalar_tac), call,
      bind_tc_ok, Split, if_neg nf, mag, if_neg zero]
    exact rescale digits power
  obtain ⟨own, call, digits⟩ := normal_spec x _ _ field frac hz finite
  have nz : magnitude x ≠ 0 := by rw [magnitude, if_neg hz]; positivity
  simp! only [if_neg (show high &&& 2047#u64 ≠ 0#u64 by scalar_tac), call,
    bind_tc_ok, Split, if_neg nf, if_neg nz]
  exact rescale digits power

/-- A nonzero significand may use the two endpoint exponents. -/
def InRange (x : U64) (power : I64) : Prop :=
  magnitude x = 0 ∨ -(2^20) ≤ total x power ∧ total x power ≤ 2^20

theorem zero_parts {x : U64} (zero : magnitude x = 0) :
    exponent x = 0 ∧ fraction x = 0 := by
  by_cases hz : exponent x = 0
  · exact ⟨hz, by rwa [magnitude, if_pos hz] at zero⟩
  rw [magnitude, if_neg hz] at zero
  exact absurd zero (by positivity)

theorem exact_in_range (x : U64) (power : I64) (finite : exponent x < 2047)
    (inside : InRange x power) :
    normalize.split x power ⦃ p =>
      NormalDigits p.1 p.2 ∧ negative p.1 = negative x ∧
      realValue p.1 * 2^p.2.val = realValue x * 2^power.val ⦄ := by
  obtain ⟨⟨y, n⟩, call, h⟩ := spec_imp_exists (split_spec x power)
  rw [call, spec_ok]
  rw [Split, if_neg finite.ne] at h
  by_cases zero : magnitude x = 0
  · rw [if_pos zero] at h
    obtain ⟨hx, hn⟩ := Prod.mk.inj h
    subst y n
    have eq : realValue x = 0 := by
      rw [Navier.ExactRoundCapture.value_eq, zero]
      simp [signedBy]
    exact ⟨Or.inl (zero_parts zero), rfl, by simp only [eq, zero_mul]⟩
  obtain ⟨lo, hi⟩ := inside.resolve_left zero
  rw [if_neg zero, Rescaled, if_neg (not_lt.mpr hi), if_neg (not_lt.mpr lo)] at h
  obtain ⟨sign, digits, eq, value⟩ := h
  exact ⟨Or.inr ⟨digits, eq.symm ▸ lo, eq.symm ▸ hi⟩, sign, value⟩

theorem from_word (x : U64) (hf : exponent x < 2047) :
    normalize.split x 0#i64 ⦃ p =>
      NormalDigits p.1 p.2 ∧ negative p.1 = negative x ∧
      realValue p.1 * 2^p.2.val = realValue x ⦄ := by
  have room : InRange x 0#i64 := by
    by_cases zero : magnitude x = 0
    · exact Or.inl zero
    right
    rw [total, show (0#i64).val = 0 by rfl, zero_add, binade]
    split
    next hz =>
      rw [magnitude, if_pos hz] at zero
      have bound := Nat.log_lt_of_lt_pow zero (Navier.SourceProofs.Word.fraction_bound x)
      omega
    next => omega
  simpa only [show (0#i64).val = 0 by rfl, zpow_zero, mul_one] using exact_in_range x _ hf room

/-- info: 'Navier.WideCapture.split_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_spec

/-- info: 'Navier.WideCapture.exact_in_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_in_range

/-- info: 'Navier.WideCapture.from_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms from_word

end
end Navier.WideCapture
