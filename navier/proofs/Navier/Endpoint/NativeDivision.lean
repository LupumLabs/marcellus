import Navier.Arithmetic.Division
import Navier.Endpoint.Division

/-! Actual generated returns inhabit the existing directed-rounding contract. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Arithmetic

namespace Navier.Endpoint.Uniformization

theorem native_division_correct {N : Std.Usize} (numerator : reference.Register N)
    (divisor : reference.NonZeroRegister N) (positive : 0 < denote divisor)
    (returned : reference.Division N)
    (actual : reference.Register.div_rem numerator divisor = ok returned) :
    denote numerator = denote returned.quotient * denote divisor + denote returned.remainder ∧
      denote returned.remainder < denote divisor := by
  obtain ⟨result, called, equation, reduced⟩ := div_rem_ordinary numerator divisor positive
  rw [actual] at called
  cases called
  exact ⟨equation, reduced⟩

def Division.ofNative {N : Std.Usize} (numerator : reference.Register N)
    (divisor : reference.NonZeroRegister N) (positive : 0 < denote divisor)
    (returned : reference.Division N)
    (actual : reference.Register.div_rem numerator divisor = ok returned) :
    Division (denote numerator) ⟨denote divisor, positive⟩ where
  quotient := denote returned.quotient
  remainder := denote returned.remainder
  reconstruct := (native_division_correct numerator divisor positive returned actual).1
  reduced := (native_division_correct numerator divisor positive returned actual).2

theorem native_floor {N : Std.Usize} (numerator : reference.Register N)
    (divisor : reference.NonZeroRegister N) (positive : 0 < denote divisor)
    (returned : reference.Division N)
    (actual : reference.Register.div_rem numerator divisor = ok returned) :
    ⌊(denote numerator : ℚ) / denote divisor⌋₊ = denote returned.quotient :=
  (Division.ofNative numerator divisor positive returned actual).floor_eq

theorem native_ceiling {N : Std.Usize} (numerator : reference.Register N)
    (divisor : reference.NonZeroRegister N) (positive : 0 < denote divisor)
    (returned : reference.Division N)
    (actual : reference.Register.div_rem numerator divisor = ok returned) :
    ⌈(denote numerator : ℚ) / denote divisor⌉₊ =
      denote returned.quotient + if denote returned.remainder = 0 then 0 else 1 :=
  (Division.ofNative numerator divisor positive returned actual).ceiling_eq

theorem admitted_division {N : Std.Usize} (numerator denominator : reference.Register N)
    (divisor : reference.NonZeroRegister N)
    (admitted : reference.NonZeroRegister.new denominator = ok (some divisor)) :
    ∃ returned, reference.Register.div_rem numerator divisor = ok returned ∧
      denote numerator = denote returned.quotient * denote denominator + denote returned.remainder ∧
      denote returned.remainder < denote denominator := by
  obtain ⟨same, positive⟩ := nonzero_new_positive denominator divisor admitted
  obtain ⟨returned, actual, equation, reduced⟩ := div_rem_ordinary numerator divisor positive
  exact ⟨returned, actual, same ▸ equation, same ▸ reduced⟩

end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.native_division_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.native_division_correct

/-- info: 'Navier.Endpoint.Uniformization.Division.ofNative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Division.ofNative

/-- info: 'Navier.Endpoint.Uniformization.native_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.native_floor

/-- info: 'Navier.Endpoint.Uniformization.native_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.native_ceiling

/-- info: 'Navier.Endpoint.Uniformization.admitted_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.admitted_division
