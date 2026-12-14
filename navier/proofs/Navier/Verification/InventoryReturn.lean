import Navier.Promotion
import Navier.Verification.PreparedReturn

/-!
Compose the actual measured and checked backward functions. The checker budget
is the returned snapshot; the prepared borrow does not prevent later checks.
-/

namespace Navier.Verification.InventoryReturn

open Aeneas Aeneas.Std Result
open NavierSource.hybrid NavierSource.inventory
open Navier.SourceProofs
open Navier.Verification.PreparedReturn

variable {E : Type}

def promote (prepared : Prepared State Acceptance E) (checked : PreparedDelay State InventoryAcceptance)
    (back : Promotion.CheckedResult → PreparedDelay State Acceptance) : Prepared State InventoryAcceptance E :=
  ⟨checked, fun result => prepared.back (.Ok (match result with
    | .Ok returned => back (.Ok returned)
    | .Err _ => prepared.delay))⟩

variable (policy : Policy.AdmittedPolicy) (source : State) (budget : DelayBudget)
  (prepared : {prepared : Prepared State Acceptance E // Admitted source budget prepared})
  (check_budget : InventoryBudget)

theorem promoted_admitted (checked : PreparedDelay State InventoryAcceptance)
    (back : Promotion.CheckedResult → PreparedDelay State Acceptance) (returned : InventoryBudget)
    (actual : delay.check_prepared prepared.val.delay policy.val check_budget = ok (.Ok checked, back, returned)) :
    Admitted source budget (promote prepared.val checked back) := by
  obtain ⟨same, remaining, restored, _⟩ :=
    Promotion.check_returns_checked policy prepared.val.delay check_budget _ actual
  dsimp only at restored
  subst back
  have cancel_eq : (promote prepared.val checked (Promotion.restore prepared.val.delay)).cancel =
      prepared.val.cancel := by
    simp only [promote, Prepared.cancel, Promotion.restore, same, remaining]
  refine ⟨same.trans prepared.property.source, remaining.trans prepared.property.allowance,
    by simpa [promote, remaining] using prepared.property.available,
    by simpa [cancel_eq] using prepared.property.attempts,
    by simpa [cancel_eq] using prepared.property.accepted, ?_⟩
  rw [cancel_eq]
  funext result
  cases result with
  | Ok returned =>
    simp only [promote, prepared.property.backward, Promotion.restore, Preparation.restore]
  | Err error =>
    simp only [promote, prepared.property.backward, Preparation.restore,
      prepared.property.source, prepared.property.allowance]
    rw [← prepared.property.accepted]

abbrev CheckedPreparation :=
  { returned : Prepared State InventoryAcceptance E × InventoryBudget //
    Admitted source budget returned.1 ∧
    Construction.Checked policy.val prepared.val.delay.state prepared.val.delay.candidate
      prepared.val.delay.acceptance check_budget
      (.Ok (returned.1.delay.candidate, returned.1.delay.acceptance), returned.2) }

def certifyPromotion (checked : PreparedDelay State InventoryAcceptance)
    (back : Promotion.CheckedResult → PreparedDelay State Acceptance) (returned : InventoryBudget)
    (actual : delay.check_prepared prepared.val.delay policy.val check_budget = ok (.Ok checked, back, returned)) :
    CheckedPreparation policy source budget prepared check_budget :=
  ⟨(promote prepared.val checked back, returned),
    promoted_admitted policy source budget prepared check_budget checked back returned actual,
    (Promotion.check_returns_checked policy prepared.val.delay check_budget _ actual).2.2.2⟩

def CheckedPreparation.cancel (checked : CheckedPreparation policy source budget prepared check_budget) :
    (State × DelayBudget) × InventoryBudget := (checked.val.1.cancel, checked.val.2)

theorem CheckedPreparation.cancel_spec (checked : CheckedPreparation policy source budget prepared check_budget) :
    checked.cancel.1.1 = source ∧
      checked.cancel.1.2.attempts.val + 1 = budget.attempts.val ∧
      checked.cancel.1.2.accepted = budget.accepted ∧
      checked.cancel.2.remaining.val + 1 = check_budget.remaining.val := by
  have owner := checked.property.1.cancel_spec
  have inventory := Construction.Checked.success policy prepared.val.delay.state prepared.val.delay.candidate
    checked.val.1.delay.candidate prepared.val.delay.acceptance check_budget checked.val.2
    checked.val.1.delay.acceptance checked.property.2
  exact ⟨owner.1, owner.2.1, owner.2.2, inventory.2.2.1⟩

def finish (checked : CheckedPreparation policy source budget prepared check_budget) :
    Result (core.result.Result (Committed source budget InventoryAcceptance E)
      (Refused State InventoryAcceptance E) × InventoryBudget) := do
  let result ← PreparedReturn.finish source budget ⟨checked.val.1, checked.property.1⟩
  ok (result, checked.val.2)

theorem finish_returns (checked : CheckedPreparation policy source budget prepared check_budget) :
    ∃ committed, finish policy source budget prepared check_budget checked = ok (.Ok committed, checked.val.2) ∧
      (committed.owner source budget).1 = prepared.val.delay.candidate ∧
      committed.installation.1.value.1 = source ∧
      committed.installation.1.value.2.measured = prepared.val.delay.acceptance ∧
      (committed.owner source budget).2.attempts.val + 1 = budget.attempts.val ∧
      (committed.owner source budget).2.accepted.val + 1 = budget.accepted.val ∧
      checked.val.2.remaining.val + 1 = check_budget.remaining.val ∧
      Policy.Accepted policy.val (Adapter.words (Construction.buffer source))
        (Adapter.words (Construction.buffer (committed.owner source budget).1)) committed.installation.1.value.2.inventory := by
  obtain ⟨installation, actual⟩ :=
    PreparedReturn.finish_returns source budget ⟨checked.val.1, checked.property.1⟩
  let committed : Committed source budget InventoryAcceptance E :=
    ⟨⟨checked.val.1, checked.property.1⟩, installation⟩
  obtain ⟨same, receipt, debit, accepted⟩ := Construction.Checked.success policy prepared.val.delay.state
    prepared.val.delay.candidate checked.val.1.delay.candidate prepared.val.delay.acceptance
    check_budget checked.val.2 checked.val.1.delay.acceptance checked.property.2
  have transferred := committed.transfers source budget
    (fun initial installed report => installed = prepared.val.delay.candidate ∧
      report.measured = prepared.val.delay.acceptance ∧
      Policy.Accepted policy.val (Adapter.words (Construction.buffer initial))
        (Adapter.words (Construction.buffer installed)) report.inventory)
    ⟨same, receipt, by simpa only [prepared.property.source] using accepted⟩
  have retired := congrArg (fun output => output.1.1) committed.installation.2.output
  have owner := committed.owner_spec source budget
  exact ⟨committed, by simp only [finish, actual, bind_tc_ok, committed],
    transferred.1, retired.trans committed.preparation.property.source, transferred.2.1,
    owner.2.1, owner.2.2, debit, transferred.2.2⟩

theorem finish_erases (checked : CheckedPreparation policy source budget prepared check_budget) :
    (do
      let (result, returned) ← finish policy source budget prepared check_budget checked
      match result with
      | .Ok committed => ok (core.result.Result.Ok (committed.erase source budget), returned)
      | .Err refusal => ok (core.result.Result.Err refusal, returned)) = (do
        let result ← sourceFinish checked.val.1
        ok (result, checked.val.2)) := by
  rw [← PreparedReturn.finish_erases source budget ⟨checked.val.1, checked.property.1⟩]
  unfold finish
  cases actual : PreparedReturn.finish source budget ⟨checked.val.1, checked.property.1⟩ with
  | ok result => cases result <;> rfl
  | fail _ => rfl
  | div => rfl

theorem refusal_restores_owner (error : InventoryError)
    (back : Promotion.CheckedResult → PreparedDelay State Acceptance) (returned : InventoryBudget)
    (actual : delay.check_prepared prepared.val.delay policy.val check_budget = ok (.Err error, back, returned)) :
    prepared.val.back (.Ok (back (.Err error))) = prepared.val.cancel ∧
      prepared.val.cancel.1 = source ∧
      prepared.val.cancel.2.attempts.val + 1 = budget.attempts.val ∧
      prepared.val.cancel.2.accepted = budget.accepted ∧
      ((check_budget.remaining = 0#u64 ∧ error = .Work ∧ returned = check_budget) ∨
       (returned.remaining.val + 1 = check_budget.remaining.val ∧
        Policy.Refused policy.val (Adapter.words (Construction.buffer source))
          (Adapter.words (Construction.buffer prepared.val.delay.candidate)) error)) := by
  obtain ⟨restored, checked⟩ := Promotion.check_returns_checked policy prepared.val.delay check_budget _ actual
  dsimp only at restored
  have owner := prepared.property.cancel_spec
  have refused := Construction.Checked.refusal policy prepared.val.delay.state prepared.val.delay.candidate
    prepared.val.delay.acceptance check_budget returned error checked
  exact ⟨by rw [restored]; rfl, owner.1, owner.2.1, owner.2.2,
    by simpa only [prepared.property.source] using refused⟩

end Navier.Verification.InventoryReturn

/-- info: 'Navier.Verification.InventoryReturn.promoted_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.InventoryReturn.promoted_admitted

/-- info: 'Navier.Verification.InventoryReturn.CheckedPreparation.cancel_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.InventoryReturn.CheckedPreparation.cancel_spec

/-- info: 'Navier.Verification.InventoryReturn.finish_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.InventoryReturn.finish_returns

/-- info: 'Navier.Verification.InventoryReturn.finish_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.InventoryReturn.finish_erases

/-- info: 'Navier.Verification.InventoryReturn.refusal_restores_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.InventoryReturn.refusal_restores_owner
