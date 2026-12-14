import Navier.Program.Step
import MinervaOrder.Spine

/-! Finite paths consist of the actual generated loop transitions. -/

namespace Navier.SourceProofs.Program

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open hybrid.program

variable [PublicTypes] [PublicOperations]
variable (cancel : core.ops.function.FnMut C Unit Bool)
  (source : alloc.vec.Vec Instruction) (policy : InventoryPolicy)

def run (before : Cursor C) : Result Returned := loop (body cancel source policy) before

theorem run_source (target : Target) (simulation : Simulation) (checks : InventoryBudget)
    (remaining : Usize) (cancelled : C) (steps : alloc.vec.Vec Step) :
    run cancel source policy (cursor target simulation checks remaining cancelled steps) =
      hybrid.program.Program.execute_loop cancel target source simulation.gate simulation.model
        simulation.state simulation.initial_inventory simulation.tolerance simulation.budget policy
        checks remaining cancelled steps := rfl

inductive Run : Cursor C → Returned → Type where
  | stopped {before returned} (actual : body cancel source policy before = ok (.done returned)) :
      Run before returned
  | continued {before middle returned} (actual : body cancel source policy before = ok (.cont middle))
      (rest : Run middle returned) : Run before returned

variable {cancel source policy}

def Run.length {before : Cursor C} {returned : Returned} : Run cancel source policy before returned → Nat
  | .stopped _ => 0
  | .continued _ rest => rest.length + 1

theorem Run.erases {before : Cursor C} {returned : Returned}
    (history : Run cancel source policy before returned) : run cancel source policy before = ok returned := by
  induction history with
  | stopped actual => rw [run, loop, actual]
  | @continued before middle returned actual rest ih => rw [run, loop, actual]; exact ih

theorem of_return (before : Cursor C) (returned : Returned)
    (actual : run cancel source policy before = ok returned) :
    Nonempty (Run cancel source policy before returned) := by
  generalize amount : (fuel before).val = n
  induction n using Nat.strong_induction_on generalizing before with
  | h n ih =>
    rw [run, loop] at actual
    cases observed : body cancel source policy before with
    | fail error => simp only [observed] at actual; contradiction
    | div => simp only [observed] at actual; contradiction
    | ok transition =>
      cases transition with
      | done value =>
        simp only [observed] at actual
        cases actual
        exact ⟨.stopped observed⟩
      | cont middle =>
        have debit := (body_continued cancel source policy before middle observed).1
        have descended : (fuel middle).val < n := by omega
        have next : run cancel source policy middle = ok returned := by simpa only [observed, run] using actual
        obtain ⟨rest⟩ := ih (fuel middle).val descended middle next rfl
        exact ⟨.continued observed rest⟩

theorem Run.accounting {before : Cursor C} {returned : Returned}
    (history : Run cancel source policy before returned) :
    returned.2.2.1.val + history.length + refusalCost returned.2.2.2.2 = (fuel before).val ∧
    ∃ suffix : List Step, returned.2.2.2.1.val = (receipts before).val ++ suffix ∧
      suffix.length = history.length := by
  induction history with
  | stopped actual =>
    have facts := body_stopped cancel source policy _ _ actual
    refine ⟨?_, [], ?_, rfl⟩
    · simpa only [Run.length, Nat.add_zero] using facts.1
    · simp [facts.2.1]
  | @continued before middle returned actual rest ih =>
    have facts := body_continued cancel source policy _ _ actual
    obtain ⟨committed⟩ := body_commit cancel source policy _ _ actual
    have words := committed.published
    obtain ⟨suffix, final, count⟩ := ih.2
    refine ⟨?_, ⟨committed.index, committed.receipt,
      (select committed.instruction.next committed.receipt (owner middle) (checks middle)).2⟩ :: suffix, ?_, ?_⟩
    · simp only [Run.length]; omega
    · rw [final, words]; simp only [List.append_assoc, List.singleton_append]
    · simp [count, Run.length]

theorem Run.frame {before : Cursor C} {returned : Returned}
    (history : Run cancel source policy before returned) :
    returned.1.gate = (owner before).gate ∧ returned.1.model = (owner before).model ∧
    returned.1.initial_inventory = (owner before).initial_inventory ∧
    returned.1.tolerance = (owner before).tolerance := by
  induction history with
  | stopped actual => exact (body_stopped cancel source policy _ _ actual).2.2
  | @continued before middle returned actual rest ih =>
    have facts := (body_continued cancel source policy _ _ actual).2
    exact ⟨ih.1.trans facts.1, ih.2.1.trans facts.2.1,
      ih.2.2.1.trans facts.2.2.1, ih.2.2.2.trans facts.2.2.2⟩

variable (cancel source policy)

/-- The same transition foundation used by Minerva's scoped communication calculus. -/
def system : MinervaOrder.Spine.LTS (Cursor C) Step where
  step before receipt after := body cancel source policy before = ok (.cont after) ∧
    (receipts after).val = (receipts before).val ++ [receipt]

variable {cancel source policy}

theorem path_receipts {word : List Step} {before after : Cursor C}
    (path : (system cancel source policy).Path word before after) :
    (receipts after).val = (receipts before).val ++ word := by
  induction path with
  | nil _ => simp
  | cons transition rest ih => rw [ih, transition.2]; simp

theorem Run.path {before : Cursor C} {returned : Returned}
    (history : Run cancel source policy before returned) :
    ∃ word last, (system cancel source policy).Path word before last ∧
      body cancel source policy last = ok (.done returned) ∧ word.length = history.length := by
  induction history with
  | stopped actual => exact ⟨[], _, .nil _, actual, rfl⟩
  | @continued before middle returned actual rest ih =>
    obtain ⟨committed⟩ := body_commit cancel source policy _ _ actual
    have appended := committed.published
    obtain ⟨word, last, path, stop, count⟩ := ih
    exact ⟨_ :: word, last, .cons ⟨actual, appended⟩ path, stop, by simp [count, Run.length]⟩

end Navier.SourceProofs.Program

/-- info: 'Navier.SourceProofs.Program.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.run
/-- info: 'Navier.SourceProofs.Program.run_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.run_source
/-- info: 'Navier.SourceProofs.Program.Run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Run
/-- info: 'Navier.SourceProofs.Program.Run.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Run.length
/-- info: 'Navier.SourceProofs.Program.Run.erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Run.erases
/-- info: 'Navier.SourceProofs.Program.of_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.of_return
/-- info: 'Navier.SourceProofs.Program.Run.accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Run.accounting
/-- info: 'Navier.SourceProofs.Program.Run.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Run.frame
/-- info: 'Navier.SourceProofs.Program.system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.system
/-- info: 'Navier.SourceProofs.Program.path_receipts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.path_receipts
/-- info: 'Navier.SourceProofs.Program.Run.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Run.path
