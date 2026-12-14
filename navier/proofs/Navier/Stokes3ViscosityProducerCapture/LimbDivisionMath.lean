import Navier.Stokes3ViscosityProducerCapture.LimbShift

/-! The exact high-to-low recurrence used by the emitted quotient loop. -/

namespace Navier.Stokes3ViscosityProducerCapture.LimbDivisionMath

set_option autoImplicit false

theorem remainder_split (number bit : Nat) :
    number % 2 ^ (bit + 1) = (number / 2 ^ bit % 2) * 2 ^ bit + number % 2 ^ bit := by
  rw [pow_succ, Nat.mod_mul]
  ring

theorem keep (number divisor quotient remainder bit incoming nextRemainder : Nat)
    (old : number = divisor * quotient + remainder * 2 ^ (bit + 1) + number % 2 ^ (bit + 1))
    (input : incoming = number / 2 ^ bit % 2)
    (step : nextRemainder = 2 * remainder + incoming) :
    number = divisor * quotient + nextRemainder * 2 ^ bit + number % 2 ^ bit := by
  rw [remainder_split, ← input, pow_succ] at old
  rw [step]
  nlinarith

theorem subtract (number divisor quotient remainder bit incoming nextRemainder nextQuotient : Nat)
    (old : number = divisor * quotient + remainder * 2 ^ (bit + 1) + number % 2 ^ (bit + 1))
    (input : incoming = number / 2 ^ bit % 2)
    (step : nextRemainder + divisor = 2 * remainder + incoming)
    (quotientStep : nextQuotient = quotient + 2 ^ bit) :
    number = divisor * nextQuotient + nextRemainder * 2 ^ bit + number % 2 ^ bit := by
  rw [remainder_split, ← input, pow_succ] at old
  rw [quotientStep]
  have weighted := congrArg (fun n : Nat => n * 2 ^ bit) step
  nlinarith

end Navier.Stokes3ViscosityProducerCapture.LimbDivisionMath
