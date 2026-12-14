import Navier.Evolution.Step
import MinervaOrder.Spine

/-! Finite executions are paths through the actual generated loop. -/

namespace Navier.SourceProofs.Evolution

open Aeneas Aeneas.Std Result
open NavierSource
open NavierEvolutionSource.hybrid.evolution

variable [PublicTypes] [PublicOperations] [NavierReleaseCallerSource.Operations]
variable (cancel : core.ops.function.FnMut C Unit Bool) (source : alloc.vec.Vec Request)

def run (before : Cursor C) : Result Returned := loop (body cancel source) before

theorem run_source (before : Cursor C) : run cancel source before =
    Sequence.execute_loop cancel source before.1 before.2.1 before.2.2 := by
  cases before; rfl

inductive Run : Cursor C → Returned → Type where
  | stopped {before returned} (actual : body cancel source before = ok (.done returned)) : Run before returned
  | continued {before middle returned} (actual : body cancel source before = ok (.cont middle))
      (rest : Run middle returned) : Run before returned

variable {cancel source}

def Run.length {before : Cursor C} {returned : Returned} : Run cancel source before returned → Nat
  | .stopped _ => 0
  | .continued _ rest => rest.length + 1

theorem Run.erases {before : Cursor C} {returned : Returned}
    (history : Run cancel source before returned) : run cancel source before = ok returned := by
  induction history with
  | stopped actual => rw [run, loop, actual]
  | continued actual rest ih => rw [run, loop, actual]; exact ih

theorem of_return (before : Cursor C) (returned : Returned)
    (actual : run cancel source before = ok returned) : Nonempty (Run cancel source before returned) := by
  generalize amount : before.1.fuel.remaining.val = n
  induction n using Nat.strong_induction_on generalizing before with
  | h n ih =>
    rw [run, loop] at actual
    cases observed : body cancel source before with
    | fail error => simp only [observed] at actual; contradiction
    | div => simp only [observed] at actual; contradiction
    | ok transition =>
      cases transition with
      | done value =>
        simp only [observed] at actual
        cases actual
        exact ⟨.stopped observed⟩
      | cont middle =>
        obtain ⟨step⟩ := body_returned cancel source before _ observed
        have debit := step.fuel
        have descended : middle.1.fuel.remaining.val < n := by omega
        have next : run cancel source middle = ok returned := by simpa only [observed, run] using actual
        obtain ⟨rest⟩ := ih middle.1.fuel.remaining.val descended middle next rfl
        exact ⟨.continued observed rest⟩

theorem Run.accounting {before : Cursor C} {returned : Returned}
    (history : Run cancel source before returned) :
    returned.1.fuel.remaining.val + history.length + refusalCost returned.2.2 = before.1.fuel.remaining.val ∧
      ∃ suffix : List Receipt, returned.2.1.val = before.2.2.val ++ suffix ∧ suffix.length = history.length := by
  induction history with
  | stopped actual =>
    obtain ⟨stop⟩ := body_returned cancel source _ _ actual
    have facts := stop.accounting
    exact ⟨by simpa only [Run.length, Nat.add_zero] using facts.1, [], by simp [facts.2], rfl⟩
  | continued actual rest ih =>
    obtain ⟨step⟩ := body_returned cancel source _ _ actual
    have debit := step.fuel
    obtain ⟨suffix, final, count⟩ := ih.2
    refine ⟨?_, step.receipt :: suffix, ?_, ?_⟩
    · simp only [Run.length]; omega
    · rw [final, step.published]; simp only [List.append_assoc, List.singleton_append]
    · simp [count, Run.length]

/-- Receipt-labelled transitions use the same path foundation as Minerva. -/
def system (cancel : core.ops.function.FnMut C Unit Bool) (source : alloc.vec.Vec Request) :
    MinervaOrder.Spine.LTS (Cursor C) Receipt where
  step before receipt after := body cancel source before = ok (.cont after) ∧
    after.2.2.val = before.2.2.val ++ [receipt]

theorem Run.path {before : Cursor C} {returned : Returned} (history : Run cancel source before returned) :
    ∃ word last, (system cancel source).Path word before last ∧
      body cancel source last = ok (.done returned) ∧ word.length = history.length := by
  induction history with
  | stopped actual => exact ⟨[], _, .nil _, actual, rfl⟩
  | continued actual rest ih =>
    obtain ⟨step⟩ := body_returned cancel source _ _ actual
    obtain ⟨word, last, path, stop, count⟩ := ih
    exact ⟨step.receipt :: word, last, .cons ⟨actual, step.published⟩ path, stop,
      by simp [count, Run.length]⟩

end Navier.SourceProofs.Evolution

/-- info: 'Navier.SourceProofs.Evolution.run_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.run_source

/-- info: 'Navier.SourceProofs.Evolution.Run.erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.Run.erases

/-- info: 'Navier.SourceProofs.Evolution.of_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.of_return

/-- info: 'Navier.SourceProofs.Evolution.Run.accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.Run.accounting

/-- info: 'Navier.SourceProofs.Evolution.Run.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.Run.path
