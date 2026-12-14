import Navier.Arithmetic.TentCoefficientValue

/-! Actual refusal replies and a non-dyadic wrong-coefficient control. -/

open Aeneas Aeneas.Std Result NavierArithmeticSource
open Navier.SourceProofs.Arithmetic.TentCoefficient
open Navier.SourceProofs.Arithmetic.TentCoefficientValue

namespace Navier.SourceProofs.Arithmetic.TentCoefficientValue.Regressions

set_option exponentiation.threshold 8192

theorem too_small : reference.observation.probe.coefficient 2#usize 0#usize = ok (.Err .InvalidWord) :=
  coefficient_refused _ _ (by norm_num [Admitted])

theorem too_large : reference.observation.probe.coefficient 65#usize 0#usize = ok (.Err .InvalidWord) :=
  coefficient_refused _ _ (by norm_num [Admitted])

theorem outside : reference.observation.probe.coefficient 3#usize 3#usize = ok (.Err .InvalidWord) :=
  coefficient_refused _ _ (by norm_num [Admitted])

theorem non_dyadic_positive (weight radius : reference.observation.upper.UpperBound)
    (actual : reference.observation.probe.coefficient 3#usize 1#usize = ok (.Ok (weight, radius))) :
    weight.bits ≠ 0#u64 := by
  obtain ⟨checked_weight, checked_radius, called, _, _, _, encloses, _⟩ :=
    coefficient_admitted 3#usize 1#usize (by norm_num [Admitted])
  have same := Result.ok.inj (called.symm.trans actual)
  have pair := core.result.Result.Ok.inj same
  have matched := Prod.mk.inj pair
  rw [matched.1] at encloses
  intro zero
  rw [zero] at encloses
  norm_num [numerator, Navier.SourceProofs.Word.magnitude,
    Navier.SourceProofs.Word.exponent, Navier.SourceProofs.Word.fraction] at encloses

end Navier.SourceProofs.Arithmetic.TentCoefficientValue.Regressions

/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficientValue.Regressions.too_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficientValue.Regressions.too_small
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficientValue.Regressions.too_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficientValue.Regressions.too_large
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficientValue.Regressions.outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficientValue.Regressions.outside
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficientValue.Regressions.non_dyadic_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficientValue.Regressions.non_dyadic_positive
