import Navier.Commit

/-!
The production preparation boundary retains its generated backward function.
Builder results remain explicit premises; no FFT or checker model is assumed.
-/

namespace Navier.SourceProofs.Preparation

open Aeneas Aeneas.Std Result
open NavierSource.hybrid

variable {X Report E Builder : Type}

abbrev PreparedResult (X Report E : Type) :=
  core.result.Result (PreparedDelay X Report) (preparation.PreparationError E)

/-- Decode the generated backward function without erasing the charged attempt budget. -/
def restore (state : X) (budget : DelayBudget) (returned : PreparedResult X Report E) :
    X × DelayBudget :=
  match returned with
  | .Ok prepared => (prepared.state, {budget with accepted := prepared.remaining})
  | .Err _ => (state, budget)

variable (call : core.ops.function.FnOnce Builder X (core.result.Result (X × Report) E))
  (state : X) (budget : DelayBudget) (build : Builder)

theorem no_delays (empty : budget.accepted = 0#u64) :
    preparation.prepare_delay call state budget build =
      ok (.Err (.Budget .Delays), fun _ => (state, budget)) := by
  simp [preparation.prepare_delay, no_delays_preserves_budget budget empty]

theorem no_attempts (available : budget.accepted ≠ 0#u64) (empty : budget.attempts = 0#u64) :
    preparation.prepare_delay call state budget build =
      ok (.Err (.Budget .Attempts), fun _ => (state, budget)) := by
  simp [preparation.prepare_delay, no_attempts_preserves_budget budget available empty]

theorem ordinary_outcome_iff :
    (∃ returned, preparation.prepare_delay call state budget build = ok returned) ↔
      budget.accepted = 0#u64 ∨ budget.attempts = 0#u64 ∨
        ∃ returned, call.call_once build state = ok returned := by
  by_cases emptyAccepted : budget.accepted = 0#u64
  · simp [no_delays call state budget build emptyAccepted, emptyAccepted]
  by_cases emptyAttempts : budget.attempts = 0#u64
  · simp [no_attempts call state budget build emptyAccepted emptyAttempts, emptyAttempts]
  obtain ⟨_, _, charged⟩ := attempt_charges_only_work budget (by scalar_tac) (by scalar_tac)
  cases built : call.call_once build state with
  | ok returned =>
    cases returned with
    | Ok pair =>
      rcases pair with ⟨candidate, receipt⟩
      simp [preparation.prepare_delay, charged, built]
    | Err error => simp [preparation.prepare_delay, charged, built]
  | fail error => simp [preparation.prepare_delay, charged, built, emptyAccepted, emptyAttempts]
  | div => simp [preparation.prepare_delay, charged, built, emptyAccepted, emptyAttempts]

variable (accepted : 0 < budget.accepted.val) (attempts : 0 < budget.attempts.val)

include accepted attempts

theorem build_refusal (error : E) (refused : call.call_once build state = ok (.Err error)) :
    ∃ work : U64, work.val + 1 = budget.attempts.val ∧
      preparation.prepare_delay call state budget build =
        ok (.Err (.Build error), fun _ => (state, {budget with attempts := work})) := by
  obtain ⟨work, count, charged⟩ := attempt_charges_only_work budget accepted attempts
  exact ⟨work, count, by simp [preparation.prepare_delay, charged, refused]⟩

theorem build_success (candidate : X) (receipt : Report)
    (built : call.call_once build state = ok (.Ok (candidate, receipt))) :
    ∃ work : U64, work.val + 1 = budget.attempts.val ∧
      preparation.prepare_delay call state budget build =
        ok (.Ok ⟨state, budget.accepted, candidate, receipt⟩,
          restore state {budget with attempts := work}) := by
  obtain ⟨work, count, charged⟩ := attempt_charges_only_work budget accepted attempts
  refine ⟨work, count, ?_⟩
  simp [preparation.prepare_delay, charged, built]
  funext returned
  cases returned <;> rfl

theorem build_failure (error : Aeneas.Std.Error)
    (failed : call.call_once build state = .fail error) :
    preparation.prepare_delay call state budget build = .fail error := by
  obtain ⟨_, _, charged⟩ := attempt_charges_only_work budget accepted attempts
  simp [preparation.prepare_delay, charged, failed]

theorem build_divergence (diverged : call.call_once build state = .div) :
    preparation.prepare_delay call state budget build = .div := by
  obtain ⟨_, _, charged⟩ := attempt_charges_only_work budget accepted attempts
  simp [preparation.prepare_delay, charged, diverged]

/-- The actual backward function restores cancellation or the committed owner state. -/
theorem prepare_commit (candidate : X) (receipt : Report)
    (built : call.call_once build state = ok (.Ok (candidate, receipt))) :
    let prepared : PreparedDelay X Report := ⟨state, budget.accepted, candidate, receipt⟩
    ∃ work : U64, work.val + 1 = budget.attempts.val ∧
    ∃ remaining : U64, remaining.val + 1 = budget.accepted.val ∧
    ∃ back : PreparedResult X Report E → X × DelayBudget,
      preparation.prepare_delay call state budget build = ok (.Ok prepared, back) ∧
      0 < prepared.remaining.val ∧
      back (.Ok prepared) = (state, {budget with attempts := work}) ∧
      commit_delay_extraction_root prepared =
        ok ((state, receipt), {prepared with state := candidate, remaining := remaining}) ∧
      back (.Ok {prepared with state := candidate, remaining := remaining}) =
        (candidate, ⟨work, remaining⟩) := by
  obtain ⟨work, workCount, source⟩ :=
    build_success call state budget build accepted attempts candidate receipt built
  obtain ⟨remaining, count, committed⟩ :=
    caller_installs_same_candidate
      (PreparedDelay.mk state budget.accepted candidate receipt) accepted
  exact ⟨work, workCount, remaining, count, restore state {budget with attempts := work},
    source, accepted, rfl, committed, rfl⟩

end Navier.SourceProofs.Preparation

/-- info: 'Navier.SourceProofs.Preparation.no_delays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Preparation.no_delays
/-- info: 'Navier.SourceProofs.Preparation.no_attempts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Preparation.no_attempts
/-- info: 'Navier.SourceProofs.Preparation.ordinary_outcome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Preparation.ordinary_outcome_iff
/-- info: 'Navier.SourceProofs.Preparation.build_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Preparation.build_refusal
/-- info: 'Navier.SourceProofs.Preparation.build_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Preparation.build_success
/-- info: 'Navier.SourceProofs.Preparation.build_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Preparation.build_failure
/-- info: 'Navier.SourceProofs.Preparation.build_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Preparation.build_divergence
/-- info: 'Navier.SourceProofs.Preparation.prepare_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Preparation.prepare_commit
