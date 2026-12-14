import Navier.XPatchReductionSource.Types
import Navier.PeriodicPatchTractionSource.FunsExternal
import Navier.MomentumStepSource.Funs

namespace NavierXPatchReductionSource

open Aeneas Aeneas.Std Result Error
open cartesian.stokes3 (Stokes3Budget Stokes3Error)

abbrev core.option.Option.ok_or {T E : Type} :=
  @NavierPeriodicPatchTractionSource.core.option.Option.ok_or T E

private def debitObserved (budget : Stokes3Budget) (count : Usize) (observed : Bool)
    (rest : Option (List Bool)) : Result (core.result.Result Unit Stokes3Error × Stokes3Budget) := do
  let (debited, remaining) ← NavierMomentumStepSource.cartesian.stokes3.work.debit
    budget.remaining count observed
  let status : core.result.Result Unit Stokes3Error := match debited with
    | .Ok () => .Ok ()
    | .Err .Work => .Err .Work
    | .Err .Cancelled => .Err .Cancelled
  ok (status, { remaining := remaining, observations := rest })

/-- Replay one cancellation observation and the actual separately emitted
`work::debit`. Exhaustion of a present trace is a replay failure. -/
def cartesian.stokes3.Stokes3Budget.charge (budget : Stokes3Budget) (count : Usize) :
    Result (core.result.Result Unit Stokes3Error × Stokes3Budget) :=
  match budget.observations with
  | none => debitObserved budget count false none
  | some (observed :: rest) => debitObserved budget count observed (some rest)
  | some [] => fail panic

end NavierXPatchReductionSource
