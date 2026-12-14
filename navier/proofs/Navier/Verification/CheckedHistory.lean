import Navier.Verification.CheckedSequence

/-! Finite checked histories retain actual returns at matching owner endpoints. -/

namespace Navier.Verification.CheckedHistory

open Aeneas Aeneas.Std Result
open NavierSource.hybrid NavierSource.inventory
open MinervaExtract Navier.SourceProofs CheckedReturn

variable {Builder E Preflight Build : Type}
variable (pre : core.ops.function.FnOnce Preflight State (core.result.Result Builder E))
  (num : core.ops.function.FnOnce Build (Builder × State) (core.result.Result (State × Acceptance) E))
  (cells : Usize) (policy : Policy.AdmittedPolicy)

/-- A source equation binds the callback values, receipt and complete owner. -/
structure Step (source target : Owner) where
  preflight : Preflight
  build : Build
  value : Value
  returned : run pre num source cells policy preflight build = ok (.Ok value, target)

def Step.installed {source target : Owner} (step : Step pre num cells policy source target) :
    Installed source policy (step.value, target) :=
  CheckedReturn.installed pre num source cells policy step.preflight step.build (step.value, target)
    ((ResultModel.State.normalize_success _ step.value target).mpr step.returned)

inductive History : Owner → Owner → Type where
  | nil (source : Owner) : History source source
  | cons {source middle target : Owner} (first : Step pre num cells policy source middle)
      (rest : History middle target) : History source target

variable {pre num cells policy}

def History.length {source target : Owner} : History pre num cells policy source target → Nat
  | .nil _ => 0
  | .cons _ rest => rest.length + 1

def History.values {source target : Owner} : History pre num cells policy source target → List Value
  | .nil _ => []
  | .cons first rest => first.value :: rest.values

theorem History.values_length {source target : Owner} (history : History pre num cells policy source target) :
    history.values.length = history.length := by
  induction history with
  | nil => rfl
  | cons _ _ ih => simp only [values, length, List.length_cons, ih]

def History.append {source middle target : Owner}
    (first : History pre num cells policy source middle) (second : History pre num cells policy middle target) :
    History pre num cells policy source target :=
  match first with
  | .nil _ => second
  | .cons step rest => .cons step (rest.append second)

theorem History.append_nil {source target : Owner} (history : History pre num cells policy source target) :
    history.append (.nil target) = history := by
  induction history with
  | nil => rfl
  | cons first rest ih => simp only [append, ih]

theorem History.append_assoc {source first second target : Owner}
    (left : History pre num cells policy source first) (middle : History pre num cells policy first second)
    (right : History pre num cells policy second target) :
    (left.append middle).append right = left.append (middle.append right) := by
  induction left with
  | nil => rfl
  | cons step rest ih => simp only [append, ih]

theorem History.append_values {source middle target : Owner}
    (first : History pre num cells policy source middle) (second : History pre num cells policy middle target) :
    (first.append second).values = first.values ++ second.values := by
  induction first with
  | nil => rfl
  | cons step rest ih => simp only [append, values, ih, List.cons_append]

/-- Every committed link consumes one credit from each of the three controllers. -/
theorem History.debits {source target : Owner} (history : History pre num cells policy source target) :
    target.2.1.attempts.val + history.length = source.2.1.attempts.val ∧
    target.2.1.accepted.val + history.length = source.2.1.accepted.val ∧
    target.2.2.remaining.val + history.length = source.2.2.remaining.val := by
  induction history with
  | nil => simp only [length, Nat.add_zero, and_self]
  | cons first rest ih =>
    have evidence := first.installed
    have attempts := evidence.attempts
    have accepted := evidence.accepted
    have checks := evidence.checks
    dsimp only at attempts accepted checks
    simp only [length]
    omega

theorem History.bounded {source target : Owner} (history : History pre num cells policy source target) :
    history.length ≤ source.2.1.attempts.val ∧ history.length ≤ source.2.1.accepted.val ∧
    history.length ≤ source.2.2.remaining.val := by
  have := history.debits
  omega

/-- The intermediate index includes physical state and both budget records. -/
def History.split {source target : Owner} (history : History pre num cells policy source target) (count : Nat) :
    Σ middle : Owner, History pre num cells policy source middle × History pre num cells policy middle target :=
  match count, history with
  | 0, history => ⟨source, .nil source, history⟩
  | _ + 1, .nil source => ⟨source, .nil source, .nil source⟩
  | count + 1, .cons first rest =>
    let cut := rest.split count
    ⟨cut.1, .cons first cut.2.1, cut.2.2⟩

theorem History.split_join {source target : Owner} (history : History pre num cells policy source target)
    (count : Nat) : (history.split count).2.1.append (history.split count).2.2 = history := by
  induction history generalizing count with
  | nil => cases count <;> rfl
  | cons first rest ih =>
    cases count with
    | zero => rfl
    | succ count => simp only [split, append, ih]

theorem History.split_append {source middle target : Owner}
    (first : History pre num cells policy source middle) (second : History pre num cells policy middle target) :
    (first.append second).split first.length = ⟨middle, first, second⟩ := by
  induction first with
  | nil => simp only [append, length, split]
  | cons step rest ih =>
    simp only [append, length, split]
    rw [ih second]

variable (pre num cells policy)

/-- Ordinary refusal retains its actual error and owner, including spent work. -/
structure Interrupted (source target : Owner) where
  preflight : Preflight
  build : Build
  error : CheckedReturn.Error E
  returned : run pre num source cells policy preflight build = ok (.Err error, target)

def Interrupted.refused {source target : Owner} (last : Interrupted pre num cells policy source target) :
    Refused source cells policy (last.error, target) :=
  CheckedReturn.refused pre num source cells policy last.preflight last.build (last.error, target)
    ((ResultModel.State.normalize_refusal _ last.error target).mpr last.returned)

inductive Execution : Owner → Owner → Type where
  | returned {source target : Owner} (history : History pre num cells policy source target) :
      Execution source target
  | stopped {source middle target : Owner} (prior : History pre num cells policy source middle)
      (last : Interrupted pre num cells policy middle target) : Execution source target

variable {pre num cells policy}

/-- The successful prefix and final refusal account for distinct, nonrefundable work. -/
theorem Execution.stopped_frame {source middle target : Owner}
    (prior : History pre num cells policy source middle) (last : Interrupted pre num cells policy middle target) :
    target.1 = middle.1 ∧
    target.2.1.accepted.val + prior.length = source.2.1.accepted.val ∧
    target.2.1.attempts.val + prior.length + (CheckedRefusal.charge cells policy.val middle.2.2 last.error).attempts =
      source.2.1.attempts.val ∧
    target.2.2.remaining.val + prior.length + (CheckedRefusal.charge cells policy.val middle.2.2 last.error).checks =
      source.2.2.remaining.val := by
  have history := prior.debits
  have frame := last.refused.frame
  have attemptDebit := frame.attempts
  have checkDebit := frame.checks
  have allowance := congrArg (fun value : U64 => value.val) frame.accepted
  dsimp only at attemptDebit checkDebit allowance
  refine ⟨frame.state, ?_, ?_, ?_⟩ <;> omega

def Execution.values {source target : Owner} : Execution pre num cells policy source target → List Value
  | .returned history => history.values
  | .stopped prior _ => prior.values

def Execution.prepend {source middle target : Owner}
    (prior : History pre num cells policy source middle) (execution : Execution pre num cells policy middle target) :
    Execution pre num cells policy source target :=
  match execution with
  | .returned history => .returned (prior.append history)
  | .stopped history last => .stopped (prior.append history) last

theorem Execution.prepend_values {source middle target : Owner}
    (prior : History pre num cells policy source middle) (execution : Execution pre num cells policy middle target) :
    (execution.prepend prior).values = prior.values ++ execution.values := by
  cases execution <;> exact History.append_values _ _

theorem Execution.prepend_assoc {source first second target : Owner}
    (left : History pre num cells policy source first) (right : History pre num cells policy first second)
    (execution : Execution pre num cells policy second target) :
    execution.prepend (left.append right) = (execution.prepend right).prepend left := by
  cases execution <;> simp only [prepend, History.append_assoc]

def Execution.split {source target : Owner} (execution : Execution pre num cells policy source target)
    (count : Nat) :
    Σ middle : Owner, History pre num cells policy source middle × Execution pre num cells policy middle target :=
  match execution with
  | .returned history =>
    let cut := history.split count
    ⟨cut.1, cut.2.1, .returned cut.2.2⟩
  | .stopped history last =>
    let cut := history.split count
    ⟨cut.1, cut.2.1, .stopped cut.2.2 last⟩

theorem Execution.split_join {source target : Owner} (execution : Execution pre num cells policy source target)
    (count : Nat) : (execution.split count).2.2.prepend (execution.split count).2.1 = execution := by
  cases execution <;> simp only [split, prepend, History.split_join]

theorem Execution.split_prepend {source middle target : Owner}
    (prior : History pre num cells policy source middle) (execution : Execution pre num cells policy middle target) :
    (execution.prepend prior).split prior.length = ⟨middle, prior, execution⟩ := by
  cases execution <;> simp only [prepend, split] <;> rw [History.split_append]

variable (pre num cells policy)

/-- Certification adds provenance only to ordinary results; outer stops stay outer. -/
def observe (source : Owner) (preflight : Preflight) (build : Build) :
    ResultModel.Dependent.Computation
      (Σ target, Step pre num cells policy source target)
      (Σ target, Interrupted pre num cells policy source target) :=
  match actual : run pre num source cells policy preflight build with
  | .ok (.Ok value, target) => .ok (.Ok ⟨target, preflight, build, value, actual⟩)
  | .ok (.Err error, target) => .ok (.Err ⟨target, preflight, build, error, actual⟩)
  | .fail error => .fail error
  | .div => .div

def erase (source : Owner) :
    ResultModel.Dependent.Computation
      (Σ target, Step pre num cells policy source target)
      (Σ target, Interrupted pre num cells policy source target) → Computation E
  | .ok (.Ok step) => .ok (.Ok step.2.value, step.1)
  | .ok (.Err stopped) => .ok (.Err stopped.2.error, stopped.1)
  | .fail error => .fail error
  | .div => .div

theorem observe_erases (source : Owner) (preflight : Preflight) (build : Build) :
    erase pre num cells policy source (observe pre num cells policy source preflight build) =
      run pre num source cells policy preflight build := by
  unfold observe
  split <;> rename_i actual <;> exact actual.symm

/-- The stopped history keeps the first receipt when the next checker is exhausted. -/
theorem last_check_refusal {source middle : Owner} (first : Step pre num cells policy source middle)
    (preflightNext : Value → Owner → Preflight) (buildNext : Value → Owner → Build)
    (last : source.2.2.remaining = 1#u64) (shape : policy.val.cells = cells)
    (builder : Builder) (ready : pre.call_once (preflightNext first.value middle) middle.1 = ok (.Ok builder))
    (accepted : 0 < middle.2.1.accepted.val) (attempts : 0 < middle.2.1.attempts.val)
    (candidate : State) (measured : Acceptance)
    (built : num.call_once (buildNext first.value middle) (builder, middle.1) = ok (.Ok (candidate, measured))) :
    ∃ work : U64, work.val + 2 = source.2.1.attempts.val ∧
      ∃ stopped : Interrupted pre num cells policy middle
          (middle.1, {middle.2.1 with attempts := work}, middle.2.2),
        stopped.error = .Inventory .Work ∧
        (Execution.stopped (.cons first (.nil middle)) stopped).values = [first.value] := by
  obtain ⟨work, debit, _, _, actual⟩ := CheckedSequence.last_check_refusal pre num source cells policy
    first.preflight first.build preflightNext buildNext first.value middle first.returned last shape
    builder ready accepted attempts candidate measured built
  unfold CheckedSequence.runTwice at actual
  rw [first.returned, ResultModel.State.chain_return] at actual
  exact ⟨work, debit, ⟨preflightNext first.value middle, buildNext first.value middle, .Inventory .Work, actual⟩,
    rfl, rfl⟩

end Navier.Verification.CheckedHistory

/-- info: 'Navier.Verification.CheckedHistory.Step.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedHistory.Step.installed

/-- info: 'Navier.Verification.CheckedHistory.History.append_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedHistory.History.append_nil

/-- info: 'Navier.Verification.CheckedHistory.History.append_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedHistory.History.append_assoc

/-- info: 'Navier.Verification.CheckedHistory.History.append_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedHistory.History.append_values

/-- info: 'Navier.Verification.CheckedHistory.History.debits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedHistory.History.debits

/-- info: 'Navier.Verification.CheckedHistory.History.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedHistory.History.bounded

/-- info: 'Navier.Verification.CheckedHistory.History.split_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedHistory.History.split_join

/-- info: 'Navier.Verification.CheckedHistory.History.split_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedHistory.History.split_append

/-- info: 'Navier.Verification.CheckedHistory.Execution.prepend_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedHistory.Execution.prepend_values

/-- info: 'Navier.Verification.CheckedHistory.Execution.prepend_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedHistory.Execution.prepend_assoc

/-- info: 'Navier.Verification.CheckedHistory.Execution.split_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedHistory.Execution.split_join

/-- info: 'Navier.Verification.CheckedHistory.Execution.split_prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedHistory.Execution.split_prepend

/-- info: 'Navier.Verification.CheckedHistory.observe_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedHistory.observe_erases

/-- info: 'Navier.Verification.CheckedHistory.last_check_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedHistory.last_check_refusal

/-- info: 'Navier.Verification.CheckedHistory.Interrupted.refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedHistory.Interrupted.refused

/-- info: 'Navier.Verification.CheckedHistory.Execution.stopped_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedHistory.Execution.stopped_frame

/-- info: 'Navier.Verification.CheckedHistory.History.values_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedHistory.History.values_length
