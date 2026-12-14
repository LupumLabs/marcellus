import Navier.Verification.RestoredSequence
import Navier.Execution

/-!
The generic production prepare-and-commit caller realizes the certified state-result boundary.
Erasure keeps both returned values and the actual owner on ordinary refusal.
-/

namespace Navier.Verification.ExecutedReturn

open Aeneas Aeneas.Std
open NavierSource.hybrid
open MinervaExtract
open Navier.Verification.PreparedReturn
open Navier.Verification.RestoredSequence

variable {X Report E Builder : Type} {state : X} {budget : DelayBudget}

def erase :
    ResultModel.State.Computation (Committed state budget Report E) (Refused X Report E) (Owner X) →
      ResultModel.State.Computation (X × Report) (preparation.PreparationError E) (Owner X)
  | .ok (.Ok committed, owner) => .ok (.Ok committed.installation.1.value, owner)
  | .ok (.Err refused, owner) => .ok (.Err refused.error, owner)
  | .fail error => .fail error
  | .div => .div

def eraseRaw :
    ResultModel.State.Computation (Execution X Report E) (Refused X Report E) (Owner X) →
      ResultModel.State.Computation (X × Report) (preparation.PreparationError E) (Owner X)
  | .ok (.Ok returned, owner) => .ok (.Ok returned.2.1, owner)
  | .ok (.Err refused, owner) => .ok (.Err refused.error, owner)
  | .fail error => .fail error
  | .div => .div

theorem erase_factors
    (result : ResultModel.State.Computation (Committed state budget Report E) (Refused X Report E) (Owner X)) :
    erase result = eraseRaw (ResultModel.State.mapValue (Committed.erase state budget) result) := by
  cases result with
  | ok pair =>
    rcases pair with ⟨returned, owner⟩
    cases returned <;> rfl
  | fail _ => rfl
  | div => rfl

variable (call : core.ops.function.FnOnce Builder X (core.result.Result (X × Report) E))
  (state : X) (budget : DelayBudget) (build : Builder)

theorem source_erases :
    eraseRaw (sourceRun call state budget build) =
      preparation.execute_delay call state budget build := by
  unfold sourceRun sourceRestore sourceExecute sourceFinish
    prepare split preparation.execute_delay
  cases actual : preparation.prepare_delay call state budget build with
  | fail error => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨returned, back⟩
    cases returned with
    | Err error => rfl
    | Ok prepared =>
      simp only [ResultModel.Dependent.chain, bind_tc_ok]
      unfold commit_delay_extraction_root PreparedDelay.commit
      cases debit : prepared.remaining - 1#u64 <;>
        simp [core.mem.replace, debit, eraseRaw]
      rename_i remaining
      cases back (.Ok {prepared with state := prepared.candidate, remaining := remaining})
      rfl

theorem erases_source :
    erase (run call state budget build) = preparation.execute_delay call state budget build := by
  rw [erase_factors, run_erases, source_erases]

theorem return_iff (returned : X × Report) (owner : Owner X) :
    preparation.execute_delay call state budget build = .ok (.Ok returned, owner) ↔
      ∃ committed, run call state budget build = .ok (.Ok committed, owner) ∧
        committed.installation.1.value = returned := by
  rw [← erases_source]
  cases actual : run call state budget build with
  | ok pair =>
    rcases pair with ⟨result, restored⟩
    cases result <;> simp [erase, and_comm, eq_comm]
  | fail _ => simp [erase]
  | div => simp [erase]

theorem refusal_iff (error : preparation.PreparationError E) (owner : Owner X) :
    preparation.execute_delay call state budget build = .ok (.Err error, owner) ↔
      ∃ refused, run call state budget build = .ok (.Err refused, owner) ∧
        refused.error = error := by
  rw [← erases_source]
  cases actual : run call state budget build with
  | ok pair =>
    rcases pair with ⟨result, restored⟩
    cases result <;> simp [erase, and_comm, eq_comm]
  | fail _ => simp [erase]
  | div => simp [erase]

theorem return_spec (returned : X × Report) (owner : Owner X)
    (actual : preparation.execute_delay call state budget build = .ok (.Ok returned, owner)) :
    returned.1 = state ∧ owner.2.attempts.val + 1 = budget.attempts.val ∧
      owner.2.accepted.val + 1 = budget.accepted.val := by
  obtain ⟨committed, certified, payload⟩ := (return_iff call state budget build returned owner).mp actual
  have installed := run_installs call state budget build committed owner certified
  refine ⟨?_, installed.2⟩
  rw [← payload]
  have retired := congrArg (fun output => output.1.1) committed.installation.2.output
  exact retired.trans committed.preparation.property.source

theorem return_transfers (returned : X × Report) (owner : Owner X)
    (predicate : X → X → Report → Prop)
    (actual : preparation.execute_delay call state budget build = .ok (.Ok returned, owner))
    (accepted : ∀ committed, run call state budget build = .ok (.Ok committed, owner) →
      predicate state committed.preparation.val.delay.candidate
        committed.preparation.val.delay.acceptance) :
    predicate state owner.1 returned.2 := by
  obtain ⟨committed, certified, payload⟩ := (return_iff call state budget build returned owner).mp actual
  rw [← payload, (run_return call state budget build committed owner).mp certified |>.2]
  exact Committed.transfers state budget committed predicate (accepted committed certified)

end Navier.Verification.ExecutedReturn

/-- info: 'Navier.Verification.ExecutedReturn.erase_factors' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.ExecutedReturn.erase_factors
/-- info: 'Navier.Verification.ExecutedReturn.source_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ExecutedReturn.source_erases
/-- info: 'Navier.Verification.ExecutedReturn.erases_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ExecutedReturn.erases_source
/-- info: 'Navier.Verification.ExecutedReturn.return_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ExecutedReturn.return_iff
/-- info: 'Navier.Verification.ExecutedReturn.refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ExecutedReturn.refusal_iff
/-- info: 'Navier.Verification.ExecutedReturn.return_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ExecutedReturn.return_spec
/-- info: 'Navier.Verification.ExecutedReturn.return_transfers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ExecutedReturn.return_transfers
