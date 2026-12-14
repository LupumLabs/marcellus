import Navier.Stokes3ViscosityProducerCapture.RationalCeiling
import Navier.Stokes3ViscosityProducerCapture.NarrowParts

/-! Exact dyadic scaling used by the source conversion. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic

namespace Navier.Stokes3ViscosityProducerCapture.FixedMath

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

theorem nonnegative (r : Rational) (clear : r.negative = false) : 0 ≤ rationalValue r := by
  simp only [rationalValue, clear, Bool.false_eq_true, reduceIte, one_mul]
  positivity

theorem signed_absolute (r : Rational) :
    rationalValue r = if r.negative then -|rationalValue r| else |rationalValue r| := by
  have positive : (0 : ℚ) ≤ (numerator r : ℚ) / denominator r := by positivity
  cases sign : r.negative with
  | false => simp only [rationalValue, sign, Bool.false_eq_true, reduceIte, one_mul, abs_of_nonneg positive]
  | true => simp only [rationalValue, sign, reduceIte, neg_one_mul, neg_div, abs_neg, abs_of_nonneg positive]

theorem scaled_numerator (r : Rational) (n d : U128) (negative : Bool) (shift : Nat)
    (clear : r.negative = false) (positive : Valid r) (grid : denominator r ∣ 2 ^ shift)
    (called : CertificateRational.narrow_parts r = ok (some (negative, n, d))) :
    ((n.val * ((2 ^ shift) / d.val) : Nat) : ℚ) = ((2 ^ shift : Nat) : ℚ) * rationalValue r := by
  have parts := NarrowParts.narrow_parts_spec r
  rw [called, spec_ok] at parts
  have numeratorValue : n.val = numerator r := parts.2.2.1
  have denominatorValue : d.val = denominator r := parts.2.2.2
  have divides : d.val ∣ 2 ^ shift := denominatorValue.symm ▸ grid
  have multiply : ((2 ^ shift) / d.val) * d.val = 2 ^ shift := Nat.div_mul_cancel divides
  have denominatorPositive : (0 : ℚ) < d.val := by
    have positive' : 0 < denominator r := positive
    rw [← denominatorValue] at positive'
    exact_mod_cast positive'
  have multiplyRat : (((2 ^ shift) / d.val : Nat) : ℚ) * (d.val : ℚ) = ((2 ^ shift : Nat) : ℚ) := by
    exact_mod_cast multiply
  simp only [rationalValue, clear, Bool.false_eq_true, reduceIte, one_mul, Nat.cast_mul,
    ← numeratorValue, ← denominatorValue]
  field_simp
  nlinarith

private theorem signed_option_value (ty : IScalarTy) (number : Int) (out : IScalar ty)
    (called : IScalar.tryMkOpt ty number = some out) : out.val = number := by
  have meaning := IScalar.tryMkOpt_eq ty number
  rw [called] at meaning
  exact meaning.1

theorem cast_units (packed : U128) (units : I128)
    (called : cartesian.stokes3.certificate.observation.row.fixed.closure.Insts.CoreOpsFunctionFnOnceTupleU128OptionI128.call_once
      () packed = ok (some units)) : units.val = packed.val := by
  unfold cartesian.stokes3.certificate.observation.row.fixed.closure.Insts.CoreOpsFunctionFnOnceTupleU128OptionI128.call_once
    I128.Insts.CoreConvertTryFromU128TryFromIntError.try_from at called
  cases result : IScalar.tryMkOpt IScalarTy.I128 (Int.ofNat packed.val) with
  | none => simp only [result, bind_tc_ok, core.result.Result.ok] at called; cases called
  | some actual =>
      simp only [result, bind_tc_ok, core.result.Result.ok, Result.ok.injEq, Option.some.injEq] at called
      subst actual
      exact signed_option_value _ _ _ result

theorem negate_successful (input out : I128) (called : -. input = ok out) : out.val = -input.val := by
  have meaning := IScalar.tryMk_eq .I128 (-input.val)
  change IScalar.tryMk .I128 (-input.val) = ok out at called
  rw [called] at meaning
  exact meaning.1

end Navier.Stokes3ViscosityProducerCapture.FixedMath
