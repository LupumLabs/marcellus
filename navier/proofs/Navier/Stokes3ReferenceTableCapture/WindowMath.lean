import Navier.Stokes3ReferenceTableCapture.Math

/-! Exact rescaling for either branch of the source binary window. -/

namespace Navier.Stokes3ReferenceTableCapture.WindowMath

set_option autoImplicit false

theorem numerator_scaled (n d k : Nat) (x : ℚ) (same : x=((n*2^k:Nat):ℚ)/(d:ℚ)) :
    x*(2:ℚ)^(-(k:Int))=(n:ℚ)/d := by
  rw [same,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,zpow_neg,zpow_natCast]
  have power : (2:ℚ)^k≠0 := by positivity
  field_simp

theorem denominator_scaled (n d k : Nat) (x : ℚ) (same : x=(n:ℚ)/((d*2^k:Nat):ℚ)) :
    x*(2:ℚ)^(k:Int)=(n:ℚ)/d := by
  rw [same,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,zpow_natCast]
  have power : (2:ℚ)^k≠0 := by positivity
  field_simp

theorem signed_scale (negative : Bool) (x y p q : ℚ) (same : x*p=y*q) :
    Math.signed negative x*p=Math.signed negative y*q := by
  cases negative with
  | false => simpa only [Math.signed,Bool.false_eq_true,reduceIte] using same
  | true => simpa only [Math.signed,reduceIte,neg_mul] using congrArg Neg.neg same

end Navier.Stokes3ReferenceTableCapture.WindowMath
