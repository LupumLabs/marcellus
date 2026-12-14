import Navier.Source.Funs

/-! The public label preserves payloads but forgets the refusal stage. -/

namespace Navier.SourceProofs.PublicError

open Aeneas Aeneas.Std Result
open NavierSource.hybrid NavierSource.inventory

def label : delay.CheckedPreparationError HybridError → HybridError
  | .Preflight error | .Preparation (.Build error) => error
  | .Preparation (.Budget .Attempts) => .Attempts
  | .Preparation (.Budget .Delays) => .Delays
  | .Inventory error => .InventoryCheck error

theorem from_checked_spec (error : delay.CheckedPreparationError HybridError) :
    HybridError.from_checked error = ok (label error) := by
  cases error with
  | Preflight _ => rfl
  | Inventory _ => rfl
  | Preparation error =>
    cases error with
    | Build _ => rfl
    | Budget refusal => cases refusal <;> rfl

end Navier.SourceProofs.PublicError

/-- info: 'Navier.SourceProofs.PublicError.from_checked_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicError.from_checked_spec
