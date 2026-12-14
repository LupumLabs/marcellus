import Navier.Commit
import Navier.Semantics.OperationalOutcome

/-!
Represent the complete mutable returns of the selected production lowerings.
Outer Aeneas failure and divergence remain outside ordinary outcomes. Commit
requires the existing positive-allowance premise; preparation and numerical
acceptance are not established here.
-/

namespace Navier.Verification.OperationalReturn

open Aeneas Aeneas.Std
open NavierSource.hybrid
open Navier.Semantics.OperationalOutcome

structure BudgetIndex where
  attempts : Nat
  accepted : Nat

def budgetIndex (budget : DelayBudget) : BudgetIndex :=
  ⟨budget.attempts.val, budget.accepted.val⟩

abbrev BudgetState (index : BudgetIndex) :=
  {budget : DelayBudget // budgetIndex budget = index}

abbrev BudgetOutcome := Outcome BudgetState (fun _ => Unit) (fun _ => DelayRefusal)

def budgetOutcome (returned : core.result.Result Unit DelayRefusal × DelayBudget) : BudgetOutcome :=
  let state : BudgetState (budgetIndex returned.2) := ⟨returned.2, rfl⟩
  match returned.1 with
  | .Ok value => .returned ⟨budgetIndex returned.2, value, state⟩
  | .Err error => .refused ⟨budgetIndex returned.2, error, state⟩

def loweredBudget (outcome : BudgetOutcome) : core.result.Result Unit DelayRefusal × DelayBudget :=
  match outcome with
  | .returned returned => (.Ok returned.value, returned.state.val)
  | .refused refusal => (.Err refusal.value, refusal.state.val)

theorem budget_return_round_trip (returned : core.result.Result Unit DelayRefusal × DelayBudget) :
    loweredBudget (budgetOutcome returned) = returned := by
  rcases returned with ⟨result, budget⟩
  cases result <;> rfl

def charge (budget : DelayBudget) : Aeneas.Std.Result BudgetOutcome := do
  let returned ← DelayBudget.charge_attempt budget
  .ok (budgetOutcome returned)

def attemptStep : Transition (fun _ : BudgetIndex => Unit) BudgetState
    (fun _ => Unit) (fun _ => DelayRefusal) :=
  fun _ _ state outcome => charge state.val = .ok outcome

theorem no_delays_returns_same_budget (budget : DelayBudget)
    (empty : budget.accepted = 0#u64) :
    charge budget = .ok (.refused ⟨budgetIndex budget, .Delays, ⟨budget, rfl⟩⟩) := by
  simp [charge, Navier.SourceProofs.no_delays_preserves_budget budget empty, budgetOutcome]

theorem no_attempts_returns_same_budget (budget : DelayBudget)
    (available : budget.accepted ≠ 0#u64) (empty : budget.attempts = 0#u64) :
    charge budget = .ok (.refused ⟨budgetIndex budget, .Attempts, ⟨budget, rfl⟩⟩) := by
  simp [charge, Navier.SourceProofs.no_attempts_preserves_budget budget available empty, budgetOutcome]

theorem charge_returns_debited_budget (budget : DelayBudget)
    (accepted : 0 < budget.accepted.val) (attempts : 0 < budget.attempts.val) :
    ∃ remaining : U64, remaining.val + 1 = budget.attempts.val ∧
      charge budget = .ok (.returned
        ⟨⟨remaining.val, budget.accepted.val⟩, (), ⟨{budget with attempts := remaining}, rfl⟩⟩) := by
  obtain ⟨remaining, count, source⟩ :=
    Navier.SourceProofs.attempt_charges_only_work budget accepted attempts
  exact ⟨remaining, count, by simp [charge, source, budgetOutcome, budgetIndex]⟩

/-- Every guarded budget call returns ordinarily, including both refusal branches. -/
theorem charge_has_ordinary_outcome (budget : DelayBudget) :
    ∃ outcome, charge budget = .ok outcome := by
  by_cases accepted : budget.accepted = 0#u64
  · exact ⟨_, no_delays_returns_same_budget budget accepted⟩
  by_cases attempts : budget.attempts = 0#u64
  · exact ⟨_, no_attempts_returns_same_budget budget accepted attempts⟩
  obtain ⟨remaining, _, result⟩ :=
    charge_returns_debited_budget budget (by scalar_tac) (by scalar_tac)
  exact ⟨_, result⟩

theorem attemptStep_has_outcome (index : BudgetIndex) (state : BudgetState index) :
    (attemptStep index () state).Nonempty :=
  charge_has_ordinary_outcome state.val

def nextAttempt (returned : Return BudgetState (fun _ => Unit)) : Set BudgetOutcome :=
  attemptStep returned.index () returned.state

theorem refusal_skips_continuation (budget : DelayBudget)
    (empty : budget.accepted = 0#u64)
    (next : Return BudgetState (fun _ => Unit) → Set BudgetOutcome) :
    andThen (attemptStep (budgetIndex budget) () ⟨budget, rfl⟩) next =
      {Sequence.refused ⟨budgetIndex budget, .Delays, ⟨budget, rfl⟩⟩} := by
  have step : attemptStep (budgetIndex budget) () ⟨budget, rfl⟩ =
      {Outcome.refused ⟨budgetIndex budget, .Delays, ⟨budget, rfl⟩⟩} := by
    ext outcome
    change charge budget = .ok outcome ↔ _
    rw [no_delays_returns_same_budget budget empty]
    simp [eq_comm]
  rw [step, andThen_refusal]

theorem one_attempt_retains_its_debit (budget : DelayBudget)
    (accepted : 0 < budget.accepted.val) (attempts : budget.attempts = 1#u64) :
    let spent := {budget with attempts := 0#u64}
    let returned : Return BudgetState (fun _ => Unit) :=
      ⟨budgetIndex spent, (), ⟨spent, rfl⟩⟩
    andThen (attemptStep (budgetIndex budget) () ⟨budget, rfl⟩) nextAttempt =
      {Sequence.continued returned (.refused ⟨budgetIndex spent, .Attempts, returned.state⟩)} := by
  let spent := {budget with attempts := 0#u64}
  let returned : Return BudgetState (fun _ => Unit) :=
    ⟨budgetIndex spent, (), ⟨spent, rfl⟩⟩
  change andThen _ nextAttempt =
    {Sequence.continued returned (.refused ⟨budgetIndex spent, .Attempts, returned.state⟩)}
  obtain ⟨remaining, count, result⟩ :=
    charge_returns_debited_budget budget accepted (by scalar_tac)
  have zero : remaining = 0#u64 := by scalar_tac
  subst remaining
  have firstCall : charge budget = .ok (.returned returned) := by
    simpa only [returned, spent, budgetIndex] using result
  have first : attemptStep (budgetIndex budget) () ⟨budget, rfl⟩ =
      {Outcome.returned returned} := by
    ext outcome
    change charge budget = .ok outcome ↔ _
    rw [firstCall]
    simp [eq_comm]
  have second : nextAttempt returned =
      {Outcome.refused ⟨budgetIndex spent, .Attempts, returned.state⟩} := by
    ext outcome
    change charge spent = .ok outcome ↔ _
    rw [no_attempts_returns_same_budget spent (by change budget.accepted ≠ 0#u64; scalar_tac) rfl]
    simp [eq_comm, returned]
  rw [first, andThen_return, second, Set.image_singleton]

section Commit

variable {X Report : Type}

abbrev CommitState (X Report : Type) (remaining : Nat) :=
  {prepared : PreparedDelay X Report // prepared.remaining.val = remaining}

abbrev CommitOutcome (X Report : Type) :=
  Outcome (CommitState X Report) (fun _ => X × Report) (fun _ => Empty)

def commitOutcome (returned : (X × Report) × PreparedDelay X Report) : CommitOutcome X Report :=
  .returned ⟨returned.2.remaining.val, returned.1, ⟨returned.2, rfl⟩⟩

def loweredCommit (outcome : CommitOutcome X Report) : (X × Report) × PreparedDelay X Report :=
  match outcome with
  | .returned returned => (returned.value, returned.state.val)
  | .refused refusal => nomatch refusal.value

theorem commit_return_round_trip (returned : (X × Report) × PreparedDelay X Report) :
    loweredCommit (commitOutcome returned) = returned := by
  rfl

def commit (prepared : PreparedDelay X Report) : Aeneas.Std.Result (CommitOutcome X Report) := do
  let returned ← commit_delay_extraction_root prepared
  .ok (commitOutcome returned)

theorem commit_returns_installed_candidate (prepared : PreparedDelay X Report)
    (available : 0 < prepared.remaining.val) :
    ∃ remaining : U64, remaining.val + 1 = prepared.remaining.val ∧
      commit prepared = .ok (.returned
        ⟨remaining.val, (prepared.state, prepared.acceptance),
          ⟨{prepared with state := prepared.candidate, remaining := remaining}, rfl⟩⟩) := by
  obtain ⟨remaining, count, source⟩ :=
    Navier.SourceProofs.caller_installs_same_candidate prepared available
  exact ⟨remaining, count, by simp [commit, source, commitOutcome]⟩

/-- The ordinary commit protocol admits only the existing positive-credit premise. -/
abbrev CommitRequest (remaining : Nat) := {_request : Unit // 0 < remaining}

def commitStep : Transition CommitRequest (CommitState X Report)
    (fun _ => X × Report) (fun _ => Empty) :=
  fun _ _ state outcome => commit state.val = .ok outcome

theorem commitStep_has_outcome (index : Nat) (request : CommitRequest index)
    (state : CommitState X Report index) :
    (commitStep index request state).Nonempty := by
  obtain ⟨remaining, _, result⟩ := commit_returns_installed_candidate state.val
    (by rw [state.property]; exact request.property)
  exact ⟨_, result⟩

end Commit
end Navier.Verification.OperationalReturn

/-- info: 'Navier.Verification.OperationalReturn.budget_return_round_trip' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.OperationalReturn.budget_return_round_trip
/-- info: 'Navier.Verification.OperationalReturn.no_delays_returns_same_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OperationalReturn.no_delays_returns_same_budget
/-- info: 'Navier.Verification.OperationalReturn.no_attempts_returns_same_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OperationalReturn.no_attempts_returns_same_budget
/-- info: 'Navier.Verification.OperationalReturn.charge_returns_debited_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OperationalReturn.charge_returns_debited_budget
/-- info: 'Navier.Verification.OperationalReturn.charge_has_ordinary_outcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OperationalReturn.charge_has_ordinary_outcome
/-- info: 'Navier.Verification.OperationalReturn.attemptStep_has_outcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OperationalReturn.attemptStep_has_outcome
/-- info: 'Navier.Verification.OperationalReturn.refusal_skips_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OperationalReturn.refusal_skips_continuation
/-- info: 'Navier.Verification.OperationalReturn.one_attempt_retains_its_debit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OperationalReturn.one_attempt_retains_its_debit
/-- info: 'Navier.Verification.OperationalReturn.commit_return_round_trip' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.OperationalReturn.commit_return_round_trip
/-- info: 'Navier.Verification.OperationalReturn.commit_returns_installed_candidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OperationalReturn.commit_returns_installed_candidate
/-- info: 'Navier.Verification.OperationalReturn.commitStep_has_outcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OperationalReturn.commitStep_has_outcome
