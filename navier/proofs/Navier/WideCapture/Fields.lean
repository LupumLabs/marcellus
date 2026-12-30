import Navier.WideCapture.Funs
import Navier.ExactSumCapture.RateTerms

/-! Signed zero, infinity and unit-binade words in Wide::new. -/

namespace Navier.WideCapture

open Aeneas Aeneas.Std Result WP NavierWideCapture
open Navier.ExactSumCapture
open Navier.SourceProofs.Word (exponent fraction magnitude)
open Navier.ExactRoundCapture (signedBy)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

theorem zero_power : normalize.POWER_OF_ZERO = ok (-536870912)#i32 := by
  unfold normalize.POWER_OF_ZERO
  obtain ⟨z, run, eq⟩ := spec_imp_exists (I32.div_spec
    (x := core.num.I32.MIN) (y := 4#i32) (by decide) (by scalar_tac))
  rw [run]
  congr 1
  apply IScalar.eq_of_val_eq
  rw [eq]
  scalar_tac_preprocess
  rfl

theorem fraction_mask : normalize.FRACTION = ok 4503599627370495#u64 := by
  unfold normalize.FRACTION
  rfl

theorem sign_mask : normalize.SIGN = ok 9223372036854775808#u64 := by
  unfold normalize.SIGN
  rfl

def sign (x : U64) := x &&& 9223372036854775808#u64

private theorem sign_value (x : U64) : (sign x).val = 2^63 * (x.val / 2^63) := by
  rw [sign, UScalar.val_and, Nat.and_comm]
  change 2^63 &&& x.val = _
  rw [Nat.two_pow_and, Nat.testBit_eq_decide_div_mod_eq]
  have hi : x.val < 2^64 := x.hBounds
  by_cases h : x.val / 2^63 = 1
  · rw [h]; rfl
  · rw [show x.val / 2^63 = 0 by omega]; rfl

def Fields (x y : U64) (e f : ℕ) : Prop :=
  negative y = negative x ∧ exponent y = e ∧ fraction y = f

private theorem parts (x y : U64) (e f : ℕ) (he : e < 2048) (hf : f < 2^52)
    (eq : y.val = 2^63 * (x.val / 2^63) + 2^52 * e + f) : Fields x y e f := by
  unfold Fields negative exponent fraction
  have top : x.val < 2^64 := x.hBounds
  have within : 2^52 * e + f < 2^63 := by omega
  have mag : y.val / 2^63 = x.val / 2^63 := by omega
  have field : y.val / 2^52 = 2048 * (x.val / 2^63) + e := by omega
  rw [mag, field]
  exact ⟨rfl, by omega, by omega⟩

theorem zero_fields (x : U64) : Fields x (sign x) 0 0 :=
  parts x _ _ _ (by decide) (by decide) (by simp only [sign_value, Nat.mul_zero, Nat.add_zero])

theorem infinity_fields (x : U64) :
    Fields x (sign x ||| 9218868437227405312#u64) 2047 0 := by
  apply parts _ _ _ _ (by decide) (by decide)
  rw [UScalar.val_or, sign_value, Nat.add_zero,
    Nat.two_pow_add_eq_or_of_lt (by decide : 2^52 * 2047 < 2^63)]
  rfl

theorem normal_fields (x tail : U64) (small : tail.val < 2^52) :
    Fields x (sign x ||| 4607182418800017408#u64 ||| tail) 1023 tail.val := by
  apply parts _ _ _ _ (by decide) small
  rw [UScalar.val_or, UScalar.val_or, sign_value]
  change (2^63 * (x.val / 2^63) ||| 2^52 * 1023) ||| tail.val = _
  rw [← Nat.two_pow_add_eq_or_of_lt (by decide : 2^52 * 1023 < 2^63),
    show (2 : ℕ)^63 = 2^52 * 2^11 by decide, mul_assoc, ← Nat.mul_add,
    Nat.two_pow_add_eq_or_of_lt small]

/-- info: 'Navier.WideCapture.normal_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_fields

end
end Navier.WideCapture
