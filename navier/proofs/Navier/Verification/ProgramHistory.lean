import Navier.Program.Execution
import Navier.Program.Stop
import Navier.Verification.ObservedCaller

/-! Every published program occurrence projects to the same-call checked history. -/

namespace Navier.Verification.ProgramHistory

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open Navier.SourceProofs Program
open hybrid.program

variable [PublicTypes] [PublicOperations]
variable {cancel : core.ops.function.FnMut C Unit Bool} {source : alloc.vec.Vec program.Instruction}
  {policy : Policy.AdmittedPolicy}

def project (current : Cursor C) : CheckedReturn.Owner :=
  PublicReturn.project (owner current, checks current)

theorem path_history {word : List program.Step} {before after : Cursor C}
    (path : (system cancel source policy.val).Path word before after) (cells : Usize)
    (observed : (owner before).model.cells = cells) :
    ∃ history : CheckedHistory.History PublicExecution.Preflight PublicExecution.Build cells policy
        (project before) (project after),
      history.values.map Prod.snd = word.map program.Step.receipt := by
  induction path with
  | nil current => exact ⟨.nil _, rfl⟩
  | @cons label before middle after word transition rest ih =>
    obtain ⟨committed⟩ := body_commit cancel source policy.val before middle transition.1
    have frame := PublicExecution.returned_frame _ _ _ _ _ committed.called
    have observedMiddle : (owner middle).model.cells = cells := by rw [frame.2.1, observed]
    obtain ⟨history, receipts⟩ := ih observedMiddle
    let first := ObservedCaller.step (owner before, checks before) (owner middle, checks middle)
      committed.instruction.horizon cells policy observed (committed.retired, committed.receipt) committed.called
    have same : label = ⟨committed.index, committed.receipt,
        (select committed.instruction.next committed.receipt (owner middle) (checks middle)).2⟩ := by
      have words := List.append_cancel_left (transition.2.symm.trans committed.published)
      simpa only [List.cons.injEq, and_true] using words
    refine ⟨.cons first history, ?_⟩
    simp only [CheckedHistory.History.values, List.map_cons, same]
    change committed.receipt :: history.values.map Prod.snd = committed.receipt :: word.map program.Step.receipt
    rw [receipts]

theorem retained_prefix {before : Cursor C} {returned : Returned}
    (history : Run cancel source policy.val before returned) :
    ∃ last word,
      body cancel source policy.val last = ok (.done returned) ∧
      returned.2.2.2.1.val = (receipts before).val ++ word ∧
      ∃ checked : CheckedHistory.History PublicExecution.Preflight PublicExecution.Build
          (owner before).model.cells policy (project before) (project last),
        checked.values.map Prod.snd = word.map program.Step.receipt := by
  obtain ⟨word, last, path, stopped, _⟩ := history.path
  obtain ⟨checked, values⟩ := path_history path (owner before).model.cells rfl
  have appended := path_receipts path
  have kept := (body_stopped cancel source policy.val last returned stopped).2.1
  exact ⟨last, word, stopped, by rw [kept, appended], checked, values⟩

abbrev destination (returned : Returned) : CheckedReturn.Owner :=
  PublicReturn.project (returned.1, returned.2.1)

def refusal : Termination Unit → Option HybridError
  | .Refused _ error => some error
  | _ => none

def stoppedError {cells : Usize} {policy : Policy.AdmittedPolicy} {initial target : CheckedReturn.Owner} :
    CheckedHistory.Execution PublicExecution.Preflight PublicExecution.Build cells policy initial target → Option HybridError
  | .returned _ => none
  | .stopped _ last => some (PublicError.label last.error)

/-- Each checked node retains its source instruction and the exact public-call inputs. -/
inductive Aligned (source : alloc.vec.Vec Instruction) (cells : Usize) (policy : Policy.AdmittedPolicy) :
    (before : Cursor C) → (returned : Returned) →
    CheckedHistory.Execution PublicExecution.Preflight PublicExecution.Build cells policy
      (project before) (destination returned) → Type where
  | completed {before : Cursor C} (selected : before.1 = .Stop) :
      Aligned source cells policy before (owner before, checks before, fuel before, receipts before, .Completed ())
        (.returned (.nil _))
  | cancelled {before : Cursor C} (index : Usize) (selected : before.1 = .Instruction index) :
      Aligned source cells policy before (owner before, checks before, fuel before, receipts before, .Cancelled index)
        (.returned (.nil _))
  | exhausted {before : Cursor C} (index : Usize) (selected : before.1 = .Instruction index)
      (empty : fuel before = 0#usize) :
      Aligned source cells policy before (owner before, checks before, fuel before, receipts before, .FuelExhausted index)
        (.returned (.nil _))
  | refused {before : Cursor C} (index : Usize) (instruction : Instruction) (remaining : Usize)
      (simulation : Simulation) (work : InventoryBudget) (error : HybridError)
      (selected : before.1 = .Instruction index)
      (indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Instruction) source index = ok instruction)
      (called : Simulation.advance_until_checked (owner before) instruction.horizon policy.val (checks before) =
        ok (.Err error, simulation, work))
      (charged : remaining.val + 1 = (fuel before).val)
      (last : CheckedHistory.Interrupted PublicExecution.Preflight PublicExecution.Build cells policy
        (project before) (PublicReturn.project (simulation, work)))
      (horizon : last.preflight = instruction.horizon)
      (build : last.build = ((owner before).model, (owner before).initial_inventory, (owner before).tolerance))
      (cause : PublicError.label last.error = error) :
      Aligned source cells policy before (simulation, work, remaining, receipts before, .Refused index error)
        (.stopped (.nil _) last)
  | continued {before middle : Cursor C} {returned : Returned}
      (committed : Committed source policy.val before middle)
      (first : CheckedHistory.Step PublicExecution.Preflight PublicExecution.Build cells policy
        (project before) (project middle))
      (horizon : first.preflight = committed.instruction.horizon)
      (build : first.build = ((owner before).model, (owner before).initial_inventory, (owner before).tolerance))
      (value : first.value = (committed.retired, committed.receipt))
      {tail : CheckedHistory.Execution PublicExecution.Preflight PublicExecution.Build cells policy
        (project middle) (destination returned)}
      (rest : Aligned source cells policy middle returned tail) :
      Aligned source cells policy before returned (tail.prepend (.cons first (.nil _)))

/-- Projects committed occurrences; callback execution and native custody remain separate. -/
def Aligned.word {cells : Usize} {before : Cursor C} {returned : Returned}
    {checked : CheckedHistory.Execution PublicExecution.Preflight PublicExecution.Build cells policy
      (project before) (destination returned)}
    (aligned : Aligned source cells policy before returned checked) : List program.Step :=
  let occurrence {before middle : Cursor C} (committed : Committed source policy.val before middle) : program.Step :=
    ⟨committed.index, committed.receipt,
      (select committed.instruction.next committed.receipt (owner middle) (checks middle)).2⟩
  match aligned with
  | .continued committed _ _ _ _ rest => occurrence committed :: rest.word
  | _ => []

theorem Aligned.word_exact {cells : Usize} {before : Cursor C} {returned : Returned}
    {checked : CheckedHistory.Execution PublicExecution.Preflight PublicExecution.Build cells policy
      (project before) (destination returned)}
    (aligned : Aligned source cells policy before returned checked) :
    returned.2.2.2.1.val = (receipts before).val ++ aligned.word := by
  induction aligned with
  | completed => simp only [word, List.append_nil]
  | cancelled => simp only [word, List.append_nil]
  | exhausted => simp only [word, List.append_nil]
  | refused => simp only [word, List.append_nil]
  | @continued before middle returned committed first horizon build value tail rest ih =>
    rw [ih, committed.published]
    simp only [word, List.append_assoc, List.singleton_append]

theorem Aligned.word_receipts {cells : Usize} {before : Cursor C} {returned : Returned}
    {checked : CheckedHistory.Execution PublicExecution.Preflight PublicExecution.Build cells policy
      (project before) (destination returned)}
    (aligned : Aligned source cells policy before returned checked) :
    aligned.word.map program.Step.receipt = checked.values.map Prod.snd := by
  induction aligned with
  | completed => rfl
  | cancelled => rfl
  | exhausted => rfl
  | refused => rfl
  | @continued before middle returned committed first horizon build value tail rest ih =>
    simp only [word, List.map_cons, CheckedHistory.Execution.prepend_values,
      CheckedHistory.History.values, List.singleton_append, value]
    exact congrArg (List.cons committed.receipt) ih

structure Linked (source : alloc.vec.Vec Instruction) (cells : Usize) (policy : Policy.AdmittedPolicy) (initial : Cursor C) (returned : Returned) where
  execution : CheckedHistory.Execution PublicExecution.Preflight PublicExecution.Build cells policy
    (project initial) (destination returned)
  published : returned.2.2.2.1.val.map Step.receipt =
    (receipts initial).val.map Step.receipt ++ execution.values.map Prod.snd
  refusal : stoppedError execution = refusal returned.2.2.2.2
  aligned : Aligned source cells policy initial returned execution

theorem prepend_error {cells : Usize} {policy : Policy.AdmittedPolicy} {initial middle target : CheckedReturn.Owner}
    (prior : CheckedHistory.History PublicExecution.Preflight PublicExecution.Build cells policy initial middle)
    (rest : CheckedHistory.Execution PublicExecution.Preflight PublicExecution.Build cells policy middle target) :
    stoppedError (rest.prepend prior) = stoppedError rest := by
  cases rest <;> rfl

noncomputable def link {cancel : core.ops.function.FnMut C Unit Bool}
    {source : alloc.vec.Vec Instruction} {policy : Policy.AdmittedPolicy}
    {initial : Cursor C} {returned : Returned}
    (trace : Run cancel source policy.val initial returned) (cells : Usize)
    (shape : (owner initial).model.cells = cells) : Linked source cells policy initial returned := by
  induction trace with
  | @stopped before result actual =>
    let halt := Classical.choice (body_halt cancel source policy.val before result actual)
    cases halt with
    | completed selected =>
      exact ⟨.returned (.nil _), by simp [CheckedHistory.Execution.values, CheckedHistory.History.values], rfl, .completed selected⟩
    | cancelled index selected =>
      exact ⟨.returned (.nil _), by simp [CheckedHistory.Execution.values, CheckedHistory.History.values], rfl, .cancelled index selected⟩
    | exhausted index selected empty =>
      exact ⟨.returned (.nil _), by simp [CheckedHistory.Execution.values, CheckedHistory.History.values], rfl, .exhausted index selected empty⟩
    | refused index instruction remaining simulation work error selected indexed called charged =>
      let last := ObservedCaller.interrupted (owner before, checks before) (simulation, work)
        instruction.horizon cells policy shape error called
      exact ⟨.stopped (.nil _) last.1,
        by simp [CheckedHistory.Execution.values, CheckedHistory.History.values], congrArg some last.2,
        .refused index instruction remaining simulation work error selected indexed called charged last.1 rfl rfl last.2⟩
  | @continued before middle result actual rest induction =>
    let committed := Classical.choice (body_commit cancel source policy.val before middle actual)
    let first := ObservedCaller.step (owner before, checks before) (owner middle, checks middle)
      committed.instruction.horizon cells policy shape (committed.retired, committed.receipt) committed.called
    have frame := PublicExecution.returned_frame _ _ _ _ _ committed.called
    have nextShape : (owner middle).model.cells = cells := by rw [frame.2.1, shape]
    let tail := induction nextShape
    refine ⟨tail.execution.prepend (.cons first (.nil _)), ?_, ?_,
      .continued committed first rfl rfl rfl tail.aligned⟩
    · rw [CheckedHistory.Execution.prepend_values]
      simp only [CheckedHistory.History.values, List.map_append, List.map_cons, List.map_nil]
      rw [tail.published, committed.published, List.map_append]
      simp only [List.map_cons, List.map_nil, List.append_assoc]
      rfl
    · exact (prepend_error _ _).trans tail.refusal


theorem execute_history [ProgramOperations] (program : hybrid.program.Program)
    (simulation : Simulation) (work : InventoryBudget) (credit : Fuel) (cancelled : C)
    (execution : Execution Unit) (returned : Simulation) (checks : InventoryBudget) (remaining : Fuel)
    (actual : hybrid.program.Program.execute cancel program simulation policy.val work credit cancelled =
      ok (.Ok execution, returned, checks, remaining)) :
    ∃ checked : CheckedHistory.Execution PublicExecution.Preflight PublicExecution.Build
        simulation.model.cells policy (PublicReturn.project (simulation, work))
          (PublicReturn.project (returned, checks)),
      execution.steps.val.map Step.receipt = checked.values.map Prod.snd ∧
      stoppedError checked = refusal execution.termination ∧
      Nonempty (Aligned program.instructions simulation.model.cells policy
        (initial program simulation work credit cancelled)
        (returned, checks, remaining.remaining, execution.steps, execution.termination) checked) := by
  rcases execute_returned _ actual with ⟨error, _, impossible⟩ | ⟨_, value, ⟨history⟩, same⟩
  · cases impossible
  · rcases value with ⟨owner, work, remainingFuel, steps, termination⟩
    simp only [finish, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
    rcases same with ⟨rfl, rfl, rfl, rfl⟩
    let linked := link history simulation.model.cells rfl
    refine ⟨linked.execution, ?_, linked.refusal, ⟨linked.aligned⟩⟩
    exact linked.published

/-- The actual ordinary return retains the full word and the same checked alignment. -/
theorem execute_occurrence_word [ProgramOperations] (program : hybrid.program.Program)
    (simulation : Simulation) (work : InventoryBudget) (credit : Fuel) (cancelled : C)
    (execution : Execution Unit) (returned : Simulation) (checks : InventoryBudget) (remaining : Fuel)
    (actual : hybrid.program.Program.execute cancel program simulation policy.val work credit cancelled =
      ok (.Ok execution, returned, checks, remaining)) :
    ∃ checked : CheckedHistory.Execution PublicExecution.Preflight PublicExecution.Build
        simulation.model.cells policy (PublicReturn.project (simulation, work))
          (PublicReturn.project (returned, checks)),
      ∃ aligned : Aligned program.instructions simulation.model.cells policy
          (initial program simulation work credit cancelled)
          (returned, checks, remaining.remaining, execution.steps, execution.termination) checked,
        execution.steps.val = aligned.word ∧
        aligned.word.map Step.receipt = checked.values.map Prod.snd ∧
        stoppedError checked = refusal execution.termination := by
  obtain ⟨checked, _, stopped, ⟨aligned⟩⟩ :=
    execute_history program simulation work credit cancelled execution returned checks remaining actual
  refine ⟨checked, aligned, ?_, aligned.word_receipts, stopped⟩
  simpa only [initial, cursor, receipts, alloc.vec.Vec.new, List.nil_append] using aligned.word_exact

end Navier.Verification.ProgramHistory

/-- info: 'Navier.Verification.ProgramHistory.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramHistory.project
/-- info: 'Navier.Verification.ProgramHistory.path_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramHistory.path_history
/-- info: 'Navier.Verification.ProgramHistory.retained_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramHistory.retained_prefix

/-- info: 'Navier.Verification.ProgramHistory.destination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramHistory.destination
/-- info: 'Navier.Verification.ProgramHistory.refusal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramHistory.refusal
/-- info: 'Navier.Verification.ProgramHistory.stoppedError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramHistory.stoppedError
/-- info: 'Navier.Verification.ProgramHistory.Linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramHistory.Linked
/-- info: 'Navier.Verification.ProgramHistory.prepend_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramHistory.prepend_error
/-- info: 'Navier.Verification.ProgramHistory.link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramHistory.link
/-- info: 'Navier.Verification.ProgramHistory.execute_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramHistory.execute_history

/-- info: 'Navier.Verification.ProgramHistory.Aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramHistory.Aligned

/-- info: 'Navier.Verification.ProgramHistory.Aligned.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramHistory.Aligned.word
/-- info: 'Navier.Verification.ProgramHistory.Aligned.word_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramHistory.Aligned.word_exact
/-- info: 'Navier.Verification.ProgramHistory.Aligned.word_receipts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramHistory.Aligned.word_receipts
/-- info: 'Navier.Verification.ProgramHistory.execute_occurrence_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramHistory.execute_occurrence_word
