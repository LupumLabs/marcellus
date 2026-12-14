import Navier.Stokes3ViscosityProducerCapture.LimbTrailing
import Mathlib.Data.Nat.Prime.Basic

/-! The integer invariants used by the emitted binary gcd. -/

namespace Navier.Stokes3ViscosityProducerCapture.LimbGcdMath

set_option autoImplicit false

theorem strip_odd (number other count : Nat) (divides : 2 ^ count ∣ number) (odd : Odd other) :
    Nat.gcd (number / 2 ^ count) other = Nat.gcd number other := by
  have coprime : Nat.Coprime (2 ^ count) other := odd.coprime_two_left.pow_left count
  have cancel := coprime.gcd_mul_left_cancel (number / 2 ^ count)
  rw [Nat.mul_div_cancel' divides] at cancel
  exact cancel.symm

theorem restore (a b za zb : Nat) (aDivides : 2 ^ za ∣ a) (bDivides : 2 ^ zb ∣ b)
    (aOdd : Odd (a / 2 ^ za)) (bOdd : Odd (b / 2 ^ zb)) :
    Nat.gcd a b = 2 ^ min za zb * Nat.gcd (a / 2 ^ za) (b / 2 ^ zb) := by
  let aa := a / 2 ^ za
  let bb := b / 2 ^ zb
  have aDecomposition : a = 2 ^ za * aa := (Nat.mul_div_cancel' aDivides).symm
  have bDecomposition : b = 2 ^ zb * bb := (Nat.mul_div_cancel' bDivides).symm
  change Nat.gcd a b = 2 ^ min za zb * Nat.gcd aa bb
  by_cases order : za ≤ zb
  · have power : 2 ^ zb = 2 ^ za * 2 ^ (zb - za) := by
      rw [← pow_add, Nat.add_sub_of_le order]
    have coprime : Nat.Coprime (2 ^ (zb - za)) aa := aOdd.coprime_two_left.pow_left _
    rw [aDecomposition, bDecomposition, power, Nat.mul_assoc, Nat.gcd_mul_left,
      coprime.gcd_mul_left_cancel_right bb, Nat.min_eq_left order]
  · have order' : zb ≤ za := by omega
    have power : 2 ^ za = 2 ^ zb * 2 ^ (za - zb) := by
      rw [← pow_add, Nat.add_sub_of_le order']
    have coprime : Nat.Coprime (2 ^ (za - zb)) bb := bOdd.coprime_two_left.pow_left _
    rw [aDecomposition, bDecomposition, power, Nat.mul_assoc, Nat.gcd_mul_left,
      coprime.gcd_mul_left_cancel aa, Nat.min_eq_right order']

end Navier.Stokes3ViscosityProducerCapture.LimbGcdMath
