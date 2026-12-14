import Aeneas

open Aeneas.Std Result
set_option autoImplicit false
set_option Aeneas.customDoElab false

namespace Navier.GuardedRunCallerSource.ElaborationRegression

inductive Six where
  | mk : Nat → Nat → Nat → Nat → Nat → Nat → Six

def project (input : Six) : Result (Nat × Nat × Nat × Nat × Nat × Nat) := do
  let (a, b, c, d, e, f) :=
    match input with
    | .mk a b c d e f => (a, b, c, d, e, f)
  ok (a, b, c, d, e, f)

theorem tuple_match (a b c d e f : Nat) :
    project (.mk a b c d e f) = ok (a, b, c, d, e, f) := rfl

end Navier.GuardedRunCallerSource.ElaborationRegression
