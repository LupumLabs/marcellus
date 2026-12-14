import Navier.Stokes3ViscosityProducerCapture.Representation

/-! Reduction only needs common-factor preservation, not canonical representations. -/

namespace Navier.Stokes3ViscosityProducerCapture.RationalMath

set_option autoImplicit false

def signedFraction (negative : Bool) (n d : Nat) : ℚ :=
  (if negative then -1 else 1) * (n : ℚ) / (d : ℚ)

theorem common_factor (negative : Bool) (a d : Words) (r : Rational) (factor : Nat)
    (factorPositive : 0 < factor) (denominatorPositive : 0 < wordsValue d)
    (numeratorFactor : numerator r * factor = wordsValue a)
    (denominatorFactor : denominator r * factor = wordsValue d)
    (sign : r.negative = negative ∨ numerator r = 0) :
    Valid r ∧ denominator r ∣ wordsValue d ∧
      rationalValue r = signedFraction negative (wordsValue a) (wordsValue d) := by
  have positive : 0 < denominator r := by
    by_contra! zero
    have equal : denominator r = 0 := by omega
    rw [equal, zero_mul] at denominatorFactor
    omega
  refine ⟨positive, ⟨factor, denominatorFactor.symm⟩, ?_⟩
  rcases sign with sign | zero
  · unfold rationalValue signedFraction
    rw [sign, ← numeratorFactor, ← denominatorFactor, Nat.cast_mul, Nat.cast_mul]
    have factorNonzero : (factor : ℚ) ≠ 0 := by exact_mod_cast factorPositive.ne'
    have denominatorNonzero : (denominator r : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
    field_simp
  · have inputZero : wordsValue a = 0 := by rw [zero, zero_mul] at numeratorFactor; exact numeratorFactor.symm
    simp only [rationalValue, zero, Nat.cast_zero, mul_zero, zero_div,
      signedFraction, inputZero]

end Navier.Stokes3ViscosityProducerCapture.RationalMath
