import Navier.Preparation

/-!
The production caller returns the retired value with the restored owner.
Builder effects remain explicit; an outer stop has no ordinary owner return.
-/

namespace Navier.SourceProofs.Execution

open Aeneas Aeneas.Std Result
open NavierSource.hybrid

variable {X Report E Builder : Type}
variable (call : core.ops.function.FnOnce Builder X (core.result.Result (X × Report) E))
  (state : X) (budget : DelayBudget) (build : Builder)

theorem no_delays (empty : budget.accepted = 0#u64) :
    preparation.execute_delay call state budget build =
      ok (.Err (.Budget .Delays), state, budget) := by
  simp [preparation.execute_delay, Preparation.no_delays call state budget build empty]

theorem no_attempts (available : budget.accepted ≠ 0#u64) (empty : budget.attempts = 0#u64) :
    preparation.execute_delay call state budget build =
      ok (.Err (.Budget .Attempts), state, budget) := by
  simp [preparation.execute_delay,
    Preparation.no_attempts call state budget build available empty]

variable (accepted : 0 < budget.accepted.val) (attempts : 0 < budget.attempts.val)

include accepted attempts

theorem build_refusal (error : E) (refused : call.call_once build state = ok (.Err error)) :
    ∃ work : U64, work.val + 1 = budget.attempts.val ∧
      preparation.execute_delay call state budget build =
        ok (.Err (.Build error), state, {budget with attempts := work}) := by
  obtain ⟨work, count, source⟩ :=
    Preparation.build_refusal call state budget build accepted attempts error refused
  exact ⟨work, count, by simp [preparation.execute_delay, source]⟩

theorem build_success (candidate : X) (receipt : Report)
    (built : call.call_once build state = ok (.Ok (candidate, receipt))) :
    ∃ work remaining : U64, work.val + 1 = budget.attempts.val ∧
      remaining.val + 1 = budget.accepted.val ∧
      preparation.execute_delay call state budget build =
        ok (.Ok (state, receipt), candidate, ⟨work, remaining⟩) := by
  obtain ⟨work, workCount, source⟩ :=
    Preparation.build_success call state budget build accepted attempts candidate receipt built
  obtain ⟨remaining, count, committed⟩ :=
    commit_installs_prepared_candidate (PreparedDelay.mk state budget.accepted candidate receipt) accepted
  exact ⟨work, remaining, workCount, count,
    by simp [preparation.execute_delay, source, committed, Preparation.restore]⟩

theorem build_failure (error : Aeneas.Std.Error)
    (failed : call.call_once build state = .fail error) :
    preparation.execute_delay call state budget build = .fail error := by
  rw [preparation.execute_delay,
    Preparation.build_failure call state budget build accepted attempts error failed]
  rfl

theorem build_divergence (diverged : call.call_once build state = .div) :
    preparation.execute_delay call state budget build = .div := by
  rw [preparation.execute_delay,
    Preparation.build_divergence call state budget build accepted attempts diverged]
  rfl

omit accepted attempts in
theorem ordinary_outcome_iff :
    (∃ returned, preparation.execute_delay call state budget build = ok returned) ↔
      budget.accepted = 0#u64 ∨ budget.attempts = 0#u64 ∨
        ∃ returned, call.call_once build state = ok returned := by
  by_cases emptyAccepted : budget.accepted = 0#u64
  · simp [no_delays call state budget build emptyAccepted, emptyAccepted]
  by_cases emptyAttempts : budget.attempts = 0#u64
  · simp [no_attempts call state budget build emptyAccepted emptyAttempts, emptyAttempts]
  have accepted : 0 < budget.accepted.val := by scalar_tac
  have attempts : 0 < budget.attempts.val := by scalar_tac
  cases built : call.call_once build state with
  | ok result =>
    cases result with
    | Ok pair =>
      rcases pair with ⟨candidate, receipt⟩
      obtain ⟨_, _, _, _, actual⟩ :=
        build_success call state budget build accepted attempts candidate receipt built
      simp [actual]
    | Err error =>
      obtain ⟨_, _, actual⟩ :=
        build_refusal call state budget build accepted attempts error built
      simp [actual]
  | fail error =>
    simp [build_failure call state budget build accepted attempts error built,
      emptyAccepted, emptyAttempts]
  | div =>
    simp [build_divergence call state budget build accepted attempts built,
      emptyAccepted, emptyAttempts]

end Navier.SourceProofs.Execution

/-- info: 'Navier.SourceProofs.Execution.no_delays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Execution.no_delays
/-- info: 'Navier.SourceProofs.Execution.no_attempts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Execution.no_attempts
/-- info: 'Navier.SourceProofs.Execution.build_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Execution.build_refusal
/-- info: 'Navier.SourceProofs.Execution.build_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Execution.build_success
/-- info: 'Navier.SourceProofs.Execution.build_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Execution.build_failure
/-- info: 'Navier.SourceProofs.Execution.build_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Execution.build_divergence
/-- info: 'Navier.SourceProofs.Execution.ordinary_outcome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Execution.ordinary_outcome_iff
