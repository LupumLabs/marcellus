import Navier.XPatchWeightPointCapture.PointMode
import Navier.Grid3.MomentumStep

/-! One exact point-table charge and its consumption of the cancellation trace. -/

open Aeneas Aeneas.Std Result NavierXPatchWeightPointCapture

namespace Navier.XPatchWeightPointCapture.PointCharge

open cartesian.stokes3 (Stokes3Budget Stokes3Error)
open Navier.Grid3.MomentumStep (DebitOutcome debit_actual)

set_option autoImplicit false

/-- Absent cancellation has no trace. A recorded trace must cover the
observations that this replay will make. -/
def Covers (budget : Stokes3Budget) (needed : ℕ) : Prop :=
  ∀ observations, budget.observations = some observations → needed ≤ observations.length

def Credit (before : Stokes3Budget) (result : core.result.Result Unit Stokes3Error)
    (after : Stokes3Budget) : Prop :=
  match result with
  | .Ok _ => after.remaining.val + 1 = before.remaining.val
  | .Err _ => after.remaining = before.remaining

structure Debit (before : Stokes3Budget) (result : core.result.Result Unit Stokes3Error)
    (after : Stokes3Budget) : Prop where
  actual : cartesian.stokes3.Stokes3Budget.charge before 1#usize = ok (result,after)
  observation : after.observations = before.observations.map (List.drop 1)
  remaining : Credit before result after

private def status : core.result.Result Unit NavierMomentumStepSource.cartesian.stokes3.work.DebitError →
    core.result.Result Unit Stokes3Error
  | .Ok () => .Ok ()
  | .Err .Work => .Err .Work
  | .Err .Cancelled => .Err .Cancelled

private theorem remaining_of_debit (budget : Stokes3Budget) (observed : Bool)
    (result : core.result.Result Unit NavierMomentumStepSource.cartesian.stokes3.work.DebitError)
    (remaining : U64) (outcome : DebitOutcome budget.remaining 1#usize observed (result,remaining)) :
    match status result with
    | .Ok _ => remaining.val + 1 = budget.remaining.val
    | .Err _ => remaining = budget.remaining := by
  cases result with
  | Ok value => exact outcome.2.2
  | Err reason =>
    cases reason with
    | Work => exact outcome.2.2
    | Cancelled => exact outcome.2

theorem returns (budget : Stokes3Budget) (covered : Covers budget 1) :
    ∃ result after, Debit budget result after := by
  cases trace : budget.observations with
  | none =>
    obtain ⟨⟨result,remaining⟩, called, outcome⟩ := debit_actual budget.remaining 1#usize false
    refine ⟨status result, ⟨remaining,none⟩, ?_, by simp [trace], remaining_of_debit _ _ _ _ outcome⟩
    unfold cartesian.stokes3.Stokes3Budget.charge NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.charge
    rw [trace]
    change (do
      let (r,new) ← NavierMomentumStepSource.cartesian.stokes3.work.debit budget.remaining 1#usize false
      ok (status r, (⟨new,none⟩ : Stokes3Budget))) = _
    rw [called, bind_tc_ok]
  | some observations =>
    cases observations with
    | nil => have := covered [] trace; simp at this
    | cons observed rest =>
      obtain ⟨⟨result,remaining⟩, called, outcome⟩ := debit_actual budget.remaining 1#usize observed
      refine ⟨status result, ⟨remaining,some rest⟩, ?_, by simp [trace],
        remaining_of_debit _ _ _ _ outcome⟩
      unfold cartesian.stokes3.Stokes3Budget.charge NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.charge
      rw [trace]
      change (do
        let (r,new) ← NavierMomentumStepSource.cartesian.stokes3.work.debit budget.remaining 1#usize observed
        ok (status r, (⟨new,some rest⟩ : Stokes3Budget))) = _
      rw [called, bind_tc_ok]

theorem covers_after {initial current : Stokes3Budget} {used need : ℕ}
    (covered : Covers initial (used + need))
    (trace : current.observations = initial.observations.map (List.drop used)) :
    Covers current need := by
  intro remaining equals
  cases observationsEq : initial.observations with
  | none => simp [trace, observationsEq] at equals
  | some observations =>
    have length := covered observations observationsEq
    have rest : observations.drop used = remaining := by simpa [trace, observationsEq] using equals
    rw [← rest, List.length_drop]
    omega

end Navier.XPatchWeightPointCapture.PointCharge

/-- info: 'Navier.XPatchWeightPointCapture.PointCharge.returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchWeightPointCapture.PointCharge.returns
