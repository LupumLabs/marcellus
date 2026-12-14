import Navier.Verification.PreparedReturn
import ResultModel.StateDependent

/-!
Compose from the restored Navier owner. Ordinary continuation results retain
the successful prefix; outer failure has no invented owner or ordinary return.
-/

namespace Navier.Verification.RestoredSequence

open Aeneas Aeneas.Std
open NavierSource.hybrid
open Navier.Verification.PreparedReturn

open MinervaExtract

abbrev Owner (X : Type) := X × DelayBudget

variable {X Report E Builder : Type} {state : X} {budget : DelayBudget}

def restore :
    ResultModel.Dependent.Computation (Committed state budget Report E) (Refused X Report E) →
      ResultModel.State.Computation (Committed state budget Report E) (Refused X Report E) (Owner X)
  | .ok (.Ok committed) => .ok (.Ok committed, committed.owner)
  | .ok (.Err refused) => .ok (.Err refused, refused.owner)
  | .fail error => .fail error
  | .div => .div

def sourceRestore : ResultModel.Dependent.Computation (Execution X Report E) (Refused X Report E) →
    ResultModel.State.Computation (Execution X Report E) (Refused X Report E) (Owner X)
  | .ok (.Ok returned) => .ok (.Ok returned, returned.1.back (.Ok returned.2.2))
  | .ok (.Err refused) => .ok (.Err refused, refused.owner)
  | .fail error => .fail error
  | .div => .div

theorem restore_erases
    (result : ResultModel.Dependent.Computation (Committed state budget Report E) (Refused X Report E)) :
    ResultModel.State.mapValue (Committed.erase state budget) (restore result) =
      sourceRestore (ResultModel.Dependent.chain result (fun committed => .ok (.Ok committed.erase))) := by
  cases result with
  | ok inner => cases inner <;> rfl
  | fail _ => rfl
  | div => rfl

variable (call : core.ops.function.FnOnce Builder X (core.result.Result (X × Report) E))
  (state : X) (budget : DelayBudget) (build : Builder)

def run := restore (execute call state budget build)

def sourceRun := sourceRestore (sourceExecute call state budget build)

theorem run_erases :
    ResultModel.State.mapValue (Committed.erase state budget) (run call state budget build) =
      sourceRun call state budget build := by
  rw [run, restore_erases, execute_erases]
  rfl

theorem run_return (committed : Committed state budget Report E) (owner : Owner X) :
    run call state budget build = .ok (.Ok committed, owner) ↔
      execute call state budget build = .ok (.Ok committed) ∧ owner = committed.owner := by
  unfold run
  cases actual : execute call state budget build with
  | ok inner =>
    cases inner <;> simp [restore, eq_comm]
    rintro rfl
    rfl
  | fail _ => simp [restore]
  | div => simp [restore]

theorem run_refusal (refused : Refused X Report E) (owner : Owner X) :
    run call state budget build = .ok (.Err refused, owner) ↔
      execute call state budget build = .ok (.Err refused) ∧ owner = refused.owner := by
  unfold run
  cases actual : execute call state budget build with
  | ok inner =>
    cases inner <;> simp [restore, eq_comm]
    rintro rfl
    rfl
  | fail _ => simp [restore]
  | div => simp [restore]

theorem run_installs (committed : Committed state budget Report E) (owner : Owner X)
    (actual : run call state budget build = .ok (.Ok committed, owner)) :
    owner.1 = committed.preparation.val.delay.candidate ∧
    owner.2.attempts.val + 1 = budget.attempts.val ∧
    owner.2.accepted.val + 1 = budget.accepted.val := by
  rw [(run_return call state budget build committed owner).mp actual |>.2]
  exact committed.owner_spec

section Continuation

variable {state budget}
variable (Value Failure : Committed state budget Report E → Type)

inductive Stop where
  | preparation (refused : Refused X Report E)
  | continuation (first : Committed state budget Report E) (reason : Failure first)

def retain (first : Committed state budget Report E) :
    ResultModel.State.Computation (Value first) (Failure first) (Owner X) →
      ResultModel.State.Computation (Sigma Value) (Stop Failure) (Owner X)
  | .ok (.Ok value, owner) => .ok (.Ok ⟨first, value⟩, owner)
  | .ok (.Err reason, owner) => .ok (.Err (.continuation first reason), owner)
  | .fail error => .fail error
  | .div => .div

/-- The next call receives the actual restored owner, including both spent allowances. -/
def follow
    (first : ResultModel.State.Computation (Committed state budget Report E) (Refused X Report E) (Owner X))
    (next : ∀ committed, Owner X → ResultModel.State.Computation (Value committed) (Failure committed) (Owner X)) :
    ResultModel.State.Computation (Sigma Value) (Stop Failure) (Owner X) :=
  match first with
  | .ok (.Ok committed, owner) => retain Value Failure committed (next committed owner)
  | .ok (.Err refused, owner) => .ok (.Err (.preparation refused), owner)
  | .fail error => .fail error
  | .div => .div

theorem follow_return (first : Committed state budget Report E) (owner : Owner X)
    (next : ∀ committed, Owner X → ResultModel.State.Computation (Value committed) (Failure committed) (Owner X)) :
    follow Value Failure (.ok (.Ok first, owner)) next = retain Value Failure first (next first owner) := rfl

theorem follow_refusal (refused : Refused X Report E) (owner : Owner X)
    (next : ∀ committed, Owner X → ResultModel.State.Computation (Value committed) (Failure committed) (Owner X)) :
    follow Value Failure (.ok (.Err refused, owner)) next = .ok (.Err (.preparation refused), owner) := rfl

variable {RawValue RawError : Type}

def eraseStop
    (eraseFailure : ∀ first, Failure first → RawError) : Stop Failure → Sum (Refused X Report E) RawError
  | .preparation refused => .inl refused
  | .continuation first reason => .inr (eraseFailure first reason)

def erase
    (eraseValue : ∀ first, Value first → RawValue)
    (eraseFailure : ∀ first, Failure first → RawError) :
    ResultModel.State.Computation (Sigma Value) (Stop Failure) (Owner X) →
      ResultModel.State.Computation RawValue (Sum (Refused X Report E) RawError) (Owner X)
  | .ok (.Ok value, owner) => .ok (.Ok (eraseValue value.1 value.2), owner)
  | .ok (.Err reason, owner) => .ok (.Err (eraseStop Failure eraseFailure reason), owner)
  | .fail error => .fail error
  | .div => .div

def sourceFollow
    (first : ResultModel.State.Computation (Execution X Report E) (Refused X Report E) (Owner X))
    (next : Execution X Report E → Owner X →
      ResultModel.State.Computation RawValue (Sum (Refused X Report E) RawError) (Owner X)) :
    ResultModel.State.Computation RawValue (Sum (Refused X Report E) RawError) (Owner X) :=
  ResultModel.State.chain
    (ResultModel.State.restore (ResultModel.Dependent.mapError (fun refused => (Sum.inl refused.1, refused.2))
      (ResultModel.State.normalize first))) next

theorem follow_erases
    (first : ResultModel.State.Computation (Committed state budget Report E) (Refused X Report E) (Owner X))
    (next : ∀ committed, Owner X → ResultModel.State.Computation (Value committed) (Failure committed) (Owner X))
    (eraseValue : ∀ first, Value first → RawValue)
    (eraseFailure : ∀ first, Failure first → RawError)
    (sourceNext : Execution X Report E → Owner X →
      ResultModel.State.Computation RawValue (Sum (Refused X Report E) RawError) (Owner X))
    (agrees : ∀ committed owner,
      erase Value Failure eraseValue eraseFailure
        (retain Value Failure committed (next committed owner)) = sourceNext committed.erase owner) :
    erase Value Failure eraseValue eraseFailure (follow Value Failure first next) =
      sourceFollow (ResultModel.State.mapValue (Committed.erase state budget) first) sourceNext := by
  cases first with
  | ok pair =>
    rcases pair with ⟨inner, owner⟩
    cases inner with
    | Ok committed =>
      simpa only [follow, sourceFollow, ResultModel.State.mapValue, ResultModel.State.chain_return,
        ResultModel.State.restore, ResultModel.State.normalize, ResultModel.Dependent.mapError]
        using agrees committed owner
    | Err _ => rfl
  | fail _ => rfl
  | div => rfl

end Continuation

section TwoCalls

variable {NextBuilder : Type}
variable (nextCall : core.ops.function.FnOnce NextBuilder X (core.result.Result (X × Report) E))
  (select : (X × Report) → Owner X → NextBuilder)

def second (first : Committed state budget Report E) (owner : Owner X) :=
  ResultModel.State.mapValue (Committed.erase owner.1 owner.2)
    (run nextCall owner.1 owner.2 (select first.installation.1.value owner))

def two :=
  follow (fun _ => Execution X Report E) (fun _ => Refused X Report E)
    (run call state budget build) (second state budget nextCall select)

def sourceSecond (first : Execution X Report E) (owner : Owner X) :
    ResultModel.State.Computation (Execution X Report E)
      (Sum (Refused X Report E) (Refused X Report E)) (Owner X) :=
  ResultModel.State.restore
    (ResultModel.Dependent.mapError (fun refused => (Sum.inr refused.1, refused.2))
      (ResultModel.State.normalize (sourceRun nextCall owner.1 owner.2 (select first.2.1 owner))))

def sourceTwo :=
  sourceFollow (sourceRun call state budget build) (sourceSecond nextCall select)

theorem two_erases :
    erase (fun _ => Execution X Report E) (fun _ => Refused X Report E)
      (fun _ returned => returned) (fun _ refused => refused)
      (two call state budget build nextCall select) =
      sourceTwo call state budget build nextCall select := by
  unfold two sourceTwo
  rw [follow_erases, run_erases]
  intro first owner
  unfold second sourceSecond
  rw [run_erases]
  simp only [Committed.erase]
  cases actual : sourceRun nextCall owner.1 owner.2 (select first.installation.1.value owner) with
  | ok pair => rcases pair with ⟨inner, owner⟩; cases inner <;> rfl
  | fail _ => rfl
  | div => rfl

theorem two_after_first (first : Committed state budget Report E)
    (actual : execute call state budget build = .ok (.Ok first)) :
    two call state budget build nextCall select =
      retain (fun _ => Execution X Report E) (fun _ => Refused X Report E) first
        (sourceRun nextCall first.owner.1 first.owner.2 (select first.installation.1.value first.owner)) := by
  unfold two run
  rw [actual, restore, follow_return]
  exact congrArg _ (run_erases nextCall _ _ _)

theorem two_success (first : Committed state budget Report E)
    (actual : execute call state budget build = .ok (.Ok first))
    (later : Committed first.owner.1 first.owner.2 Report E)
    (returned : execute nextCall first.owner.1 first.owner.2 (select first.installation.1.value first.owner) =
      .ok (.Ok later)) :
    two call state budget build nextCall select =
      .ok (.Ok ⟨first, later.erase⟩, later.owner) := by
  rw [two_after_first call state budget build nextCall select first actual, ← run_erases]
  simp only [run, returned, restore, ResultModel.State.mapValue, ResultModel.State.chain_return,
    retain]

theorem two_debits (first : Committed state budget Report E)
    (later : Committed first.owner.1 first.owner.2 Report E) :
    later.owner.2.attempts.val + 2 = budget.attempts.val ∧
    later.owner.2.accepted.val + 2 = budget.accepted.val := by
  have firstSpec := first.owner_spec
  have laterSpec := later.owner_spec
  omega

theorem two_later_refusal (first : Committed state budget Report E)
    (actual : execute call state budget build = .ok (.Ok first))
    (refused : Refused X Report E)
    (later : execute nextCall first.owner.1 first.owner.2 (select first.installation.1.value first.owner) =
      .ok (.Err refused)) :
    two call state budget build nextCall select =
      .ok (.Err (.continuation first refused), refused.owner) := by
  rw [two_after_first call state budget build nextCall select first actual, ← run_erases]
  simp only [run, later, restore, ResultModel.State.mapValue, ResultModel.State.chain_refusal,
    retain]

theorem one_delay_retains_prefix (first : Committed state budget Report E)
    (actual : execute call state budget build = .ok (.Ok first))
    (one : budget.accepted = 1#u64) :
    two call state budget build nextCall select =
      .ok (.Err (.continuation first ⟨.Budget .Delays, fun _ => first.owner⟩), first.owner) := by
  apply two_later_refusal call state budget build nextCall select first actual
  apply execute_budget_refusal
  have count := first.owner_spec.2.2
  rw [one] at count
  scalar_tac

theorem one_attempt_retains_prefix (first : Committed state budget Report E)
    (actual : execute call state budget build = .ok (.Ok first))
    (delays : 1 < budget.accepted.val) (one : budget.attempts = 1#u64) :
    two call state budget build nextCall select =
      .ok (.Err (.continuation first ⟨.Budget .Attempts, fun _ => first.owner⟩), first.owner) := by
  apply two_later_refusal call state budget build nextCall select first actual
  apply execute_attempts_refusal
  · have count := first.owner_spec.2.2
    scalar_tac
  · have count := first.owner_spec.2.1
    rw [one] at count
    scalar_tac

theorem one_delay_builds_prefix (one : budget.accepted = 1#u64)
    (attempts : 0 < budget.attempts.val) (candidate : X) (receipt : Report)
    (built : call.call_once build state = .ok (.Ok (candidate, receipt))) :
    ∃ first : Committed state budget Report E,
      two call state budget build nextCall select =
        .ok (.Err (.continuation first ⟨.Budget .Delays, fun _ => first.owner⟩), first.owner) ∧
      first.owner.1 = candidate ∧ first.installation.1.value.2 = receipt := by
  have accepted : 0 < budget.accepted.val := by rw [one]; decide
  obtain ⟨first, actual, candidateEq, receiptEq⟩ :=
    execute_success call state budget build accepted attempts candidate receipt built
  refine ⟨first, one_delay_retains_prefix call state budget build nextCall select first actual one,
    first.owner_spec.1.trans candidateEq, ?_⟩
  have same := congrArg (fun returned => returned.1.2) first.installation.2.output
  exact same.trans receiptEq

theorem later_build_refusal_retains_debits (first : Committed state budget Report E)
    (actual : execute call state budget build = .ok (.Ok first))
    (delays : 1 < budget.accepted.val) (attempts : 1 < budget.attempts.val) (error : E)
    (refused : nextCall.call_once (select first.installation.1.value first.owner) first.owner.1 =
      .ok (.Err error)) :
    ∃ final : Owner X,
      two call state budget build nextCall select =
        .ok (.Err (.continuation first ⟨.Build error, fun _ => final⟩), final) ∧
      final.1 = first.preparation.val.delay.candidate ∧
      final.2.attempts.val + 2 = budget.attempts.val ∧
      final.2.accepted.val + 1 = budget.accepted.val := by
  have firstSpec := first.owner_spec
  have accepted : 0 < first.owner.2.accepted.val := by omega
  have work : 0 < first.owner.2.attempts.val := by omega
  obtain ⟨remaining, count, later⟩ := execute_build_refusal nextCall first.owner.1 first.owner.2
    (select first.installation.1.value first.owner) accepted work error refused
  refine ⟨(first.owner.1, {first.owner.2 with attempts := remaining}), ?_, firstSpec.1, ?_, firstSpec.2.2⟩
  · exact two_later_refusal call state budget build nextCall select first actual _ later
  · dsimp
    omega

theorem two_first_refusal (refused : Refused X Report E)
    (actual : execute call state budget build = .ok (.Err refused)) :
    two call state budget build nextCall select =
      .ok (.Err (.preparation refused), refused.owner) := by
  simp only [two, run, actual, restore, follow_refusal]

theorem two_first_failure (error : Aeneas.Std.Error)
    (actual : execute call state budget build = .fail error) :
    two call state budget build nextCall select = .fail error := by
  simp only [two, run, actual, restore, follow]

theorem two_first_divergence (actual : execute call state budget build = .div) :
    two call state budget build nextCall select = .div := by
  simp only [two, run, actual, restore, follow]

theorem two_later_failure (first : Committed state budget Report E)
    (actual : execute call state budget build = .ok (.Ok first)) (error : Aeneas.Std.Error)
    (later : execute nextCall first.owner.1 first.owner.2 (select first.installation.1.value first.owner) =
      .fail error) :
    two call state budget build nextCall select = .fail error := by
  rw [two_after_first call state budget build nextCall select first actual, ← run_erases]
  simp only [run, later, restore, ResultModel.State.mapValue, ResultModel.State.chain_fail,
    retain]

theorem two_later_divergence (first : Committed state budget Report E)
    (actual : execute call state budget build = .ok (.Ok first))
    (later : execute nextCall first.owner.1 first.owner.2 (select first.installation.1.value first.owner) = .div) :
    two call state budget build nextCall select = .div := by
  rw [two_after_first call state budget build nextCall select first actual, ← run_erases]
  simp only [run, later, restore, ResultModel.State.mapValue, ResultModel.State.chain_div, retain]

theorem later_builder_failure (first : Committed state budget Report E)
    (actual : execute call state budget build = .ok (.Ok first))
    (delays : 1 < budget.accepted.val) (attempts : 1 < budget.attempts.val) (error : Aeneas.Std.Error)
    (failed : nextCall.call_once (select first.installation.1.value first.owner) first.owner.1 =
      .fail error) :
    two call state budget build nextCall select = .fail error := by
  apply two_later_failure call state budget build nextCall select first actual error
  have firstSpec := first.owner_spec
  exact execute_build_failure nextCall first.owner.1 first.owner.2
    (select first.installation.1.value first.owner) (by omega) (by omega) error failed

theorem later_builder_divergence (first : Committed state budget Report E)
    (actual : execute call state budget build = .ok (.Ok first))
    (delays : 1 < budget.accepted.val) (attempts : 1 < budget.attempts.val)
    (diverged : nextCall.call_once (select first.installation.1.value first.owner) first.owner.1 = .div) :
    two call state budget build nextCall select = .div := by
  apply two_later_divergence call state budget build nextCall select first actual
  have firstSpec := first.owner_spec
  exact execute_build_divergence nextCall first.owner.1 first.owner.2
    (select first.installation.1.value first.owner) (by omega) (by omega) diverged

end TwoCalls

end Navier.Verification.RestoredSequence

/-- info: 'Navier.Verification.RestoredSequence.restore_erases' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.restore_erases
/-- info: 'Navier.Verification.RestoredSequence.run_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.run_erases
/-- info: 'Navier.Verification.RestoredSequence.run_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.run_return
/-- info: 'Navier.Verification.RestoredSequence.run_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.run_refusal
/-- info: 'Navier.Verification.RestoredSequence.run_installs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.run_installs
/-- info: 'Navier.Verification.RestoredSequence.follow_return' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.follow_return
/-- info: 'Navier.Verification.RestoredSequence.follow_refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.follow_refusal
/-- info: 'Navier.Verification.RestoredSequence.follow_erases' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.follow_erases
/-- info: 'Navier.Verification.RestoredSequence.two_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.two_erases
/-- info: 'Navier.Verification.RestoredSequence.two_after_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.two_after_first
/-- info: 'Navier.Verification.RestoredSequence.two_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.two_success
/-- info: 'Navier.Verification.RestoredSequence.two_debits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.two_debits
/-- info: 'Navier.Verification.RestoredSequence.two_later_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.two_later_refusal
/-- info: 'Navier.Verification.RestoredSequence.one_delay_retains_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.one_delay_retains_prefix
/-- info: 'Navier.Verification.RestoredSequence.one_attempt_retains_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.one_attempt_retains_prefix
/-- info: 'Navier.Verification.RestoredSequence.one_delay_builds_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.one_delay_builds_prefix
/-- info: 'Navier.Verification.RestoredSequence.later_build_refusal_retains_debits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.later_build_refusal_retains_debits
/-- info: 'Navier.Verification.RestoredSequence.two_first_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.two_first_refusal
/-- info: 'Navier.Verification.RestoredSequence.two_first_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.two_first_failure
/-- info: 'Navier.Verification.RestoredSequence.two_first_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.two_first_divergence
/-- info: 'Navier.Verification.RestoredSequence.two_later_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.two_later_failure
/-- info: 'Navier.Verification.RestoredSequence.two_later_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.two_later_divergence

/-- info: 'Navier.Verification.RestoredSequence.later_builder_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.later_builder_failure

/-- info: 'Navier.Verification.RestoredSequence.later_builder_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.RestoredSequence.later_builder_divergence
