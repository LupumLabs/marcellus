import Navier.WideCapture.Mantissa

/-! The extended exponent saturates at either end without overflowing i64. -/

namespace Navier.WideCapture

open Aeneas Aeneas.Std Result WP NavierWideCapture
open Navier.ExactSumCapture
open Navier.SourceProofs.Word (exponent fraction magnitude)
open Navier.ExactRoundCapture (signedBy)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (value_eq spacing)

def total (x : U64) (power : I64) : ℤ := power.val + binade x

def Rescaled (x : U64) (power : I64) (p : U64 × I32) : Prop :=
  if 2^20 < total x power then Fields x p.1 2047 0 ∧ p.2 = 0#i32
  else if total x power < -(2^20) then Fields x p.1 0 0 ∧ p.2 = (-536870912)#i32
  else negative p.1 = negative x ∧ exponent p.1 = 1023 ∧ p.2.val = total x power ∧
    realValue p.1 * 2^p.2.val = realValue x * 2^power.val

private theorem restored {x tail : U64} {own : I64} (digits : Digits x tail own)
    {y : U64} (fields : Fields x y 1023 tail.val) (power : I64) (p : I32)
    (eq : p.val = total x power) :
    realValue y * 2^p.val = realValue x * 2^power.val := by
  obtain ⟨sgn, exp, frac⟩ := fields
  rw [digits.exact, value_eq, sgn, magnitude, exp, if_neg (by decide), frac,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, spacing, mul_assoc,
    ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  have same : (((1023 - 1 : ℕ) : ℤ) + ((0 : ℕ) - 1074 : ℤ)) + p.val =
      own.val - 52 + power.val := by rw [eq, total, ← digits.power]; omega
  unfold signedBy
  split <;> simp only [neg_mul, mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), same]

private theorem limit : normalize.MAX_POWER = ok 1048576#i32 := by
  unfold normalize.MAX_POWER
  rfl

private theorem one : normalize.ONE = ok 4607182418800017408#u64 := by
  unfold normalize.ONE
  rfl

private theorem infinity : normalize.EXPONENT = ok 9218868437227405312#u64 := by
  unfold normalize.EXPONENT
  rfl

/-- The comparison thresholds fit even for the most negative binade.
The sum is only formed in the unsaturated branch. -/
theorem rescale {x tail : U64} {own : I64} (digits : Digits x tail own) (power : I64) :
    normalize.rescale (sign x) tail own power ⦃ p => Rescaled x power p ⦄ := by
  have range := digits.range
  have exponent_eq : total x power = power.val + own.val := by rw [total, digits.power]
  obtain ⟨hi, upper, hu⟩ := spec_imp_exists (I64.sub_spec
    (x := 1048576#i64) (y := own) (by scalar_tac) (by scalar_tac))
  have cast : core.convert.num.FromI64I32.from 1048576#i32 = 1048576#i64 := rfl
  simp! only [normalize.rescale, limit, lift, cast, upper, bind_tc_ok]
  by_cases large : power > hi
  · rw [if_pos large, infinity]
    simp! only [bind_tc_ok, lift, spec_ok, Rescaled,
      if_pos (show 2^20 < total x power by scalar_tac)]
    exact ⟨infinity_fields x, trivial⟩
  obtain ⟨lo, lower, hl⟩ := spec_imp_exists (I64.sub_spec
    (x := (-1048576)#i64) (y := own) (by scalar_tac) (by scalar_tac))
  have neg : (-. 1048576#i64 : Result I64) = ok (-1048576)#i64 := rfl
  simp! only [if_neg large, neg, lower, bind_tc_ok]
  have below : ¬ 2^20 < total x power := by scalar_tac
  by_cases small : power < lo
  · simp! only [if_pos small, zero_power, bind_tc_ok, spec_ok, Rescaled, if_neg below,
      if_pos (show total x power < -(2^20) by scalar_tac)]
    exact ⟨zero_fields x, trivial⟩
  have above : ¬ total x power < -(2^20) := by scalar_tac
  obtain ⟨sum, add, hs⟩ := spec_imp_exists
    (I64.add_spec (x := power) (y := own) (by scalar_tac) (by scalar_tac))
  have exactCast : (IScalar.cast .I32 sum).val = total x power := by
    have h := IScalar.cast_inBounds_spec .I32 sum (by scalar_tac)
    simp only [lift, spec_ok] at h
    rw [h, exponent_eq]
    exact hs
  simp! only [if_neg small, one, lift, add, bind_tc_ok, spec_ok, Rescaled,
    if_neg below, if_neg above]
  have fields := normal_fields x tail digits.small
  exact ⟨fields.1, fields.2.1, exactCast, restored digits fields power _ exactCast⟩

/-- info: 'Navier.WideCapture.rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rescale

end
end Navier.WideCapture
