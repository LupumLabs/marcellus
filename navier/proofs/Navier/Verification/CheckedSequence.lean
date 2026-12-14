import Navier.Verification.CheckedReturn

/-! Compose checked calls using the first call's actual receipt, state and budgets. -/

namespace Navier.Verification.CheckedSequence

open Aeneas Aeneas.Std Result
open NavierSource.hybrid NavierSource.inventory
open MinervaExtract Navier.SourceProofs
open CheckedReturn

variable {Builder E Preflight Build : Type}
variable (pre : core.ops.function.FnOnce Preflight State (core.result.Result Builder E))
  (num : core.ops.function.FnOnce Build (Builder × State) (core.result.Result (State × Acceptance) E))
  (initial : Owner) (cells : Usize) (policy : Policy.AdmittedPolicy)
  (preflight : Preflight) (build : Build)
  (preflightNext : Value → Owner → Preflight) (buildNext : Value → Owner → Build)

def runTwice : Computation E :=
  ResultModel.State.chain (run pre num initial cells policy preflight build)
    (fun value owner => run pre num owner cells policy (preflightNext value owner) (buildNext value owner))

theorem success_spec (value : Value) (owner : Owner)
    (actual : runTwice pre num initial cells policy preflight build preflightNext buildNext = ok (.Ok value, owner)) :
    ∃ first middle,
      run pre num initial cells policy preflight build = ok (.Ok first, middle) ∧
      run pre num middle cells policy (preflightNext first middle) (buildNext first middle) = ok (.Ok value, owner) ∧
      first.1 = initial.1 ∧ value.1 = middle.1 ∧
      owner.2.1.attempts.val + 2 = initial.2.1.attempts.val ∧
      owner.2.1.accepted.val + 2 = initial.2.1.accepted.val ∧
      owner.2.2.remaining.val + 2 = initial.2.2.remaining.val ∧
      Policy.Accepted policy.val (Adapter.words (Construction.buffer initial.1))
        (Adapter.words (Construction.buffer middle.1)) first.2.inventory ∧
      Policy.Accepted policy.val (Adapter.words (Construction.buffer middle.1))
        (Adapter.words (Construction.buffer owner.1)) value.2.inventory := by
  obtain ⟨first, middle, returned, continued⟩ := (ResultModel.State.chain_success _ _ _ _).mp actual
  have before := installed pre num initial cells policy preflight build (first, middle)
    ((ResultModel.State.normalize_success _ first middle).mpr returned)
  have after := installed pre num middle cells policy (preflightNext first middle) (buildNext first middle) (value, owner)
    ((ResultModel.State.normalize_success _ value owner).mpr continued)
  refine ⟨first, middle, returned, continued, before.retired, after.retired, ?_, ?_, ?_, before.inventory, after.inventory⟩
  · have firstDebit := before.attempts
    have secondDebit := after.attempts
    dsimp only at firstDebit secondDebit
    omega
  · have firstDebit := before.accepted
    have secondDebit := after.accepted
    dsimp only at firstDebit secondDebit
    omega
  · have firstDebit := before.checks
    have secondDebit := after.checks
    dsimp only at firstDebit secondDebit
    omega

/-- The exhausted checker rejects the second candidate after its numerical attempt. -/
theorem last_check_refusal (first : Value) (middle : Owner)
    (returned : run pre num initial cells policy preflight build = ok (.Ok first, middle))
    (last : initial.2.2.remaining = 1#u64) (shape : policy.val.cells = cells)
    (builder : Builder) (ready : pre.call_once (preflightNext first middle) middle.1 = ok (.Ok builder))
    (accepted : 0 < middle.2.1.accepted.val) (attempts : 0 < middle.2.1.attempts.val)
    (candidate : State) (measured : Acceptance)
    (built : num.call_once (buildNext first middle) (builder, middle.1) = ok (.Ok (candidate, measured))) :
    ∃ work : U64, work.val + 2 = initial.2.1.attempts.val ∧
      middle.2.1.accepted.val + 1 = initial.2.1.accepted.val ∧ middle.2.2.remaining = 0#u64 ∧
      runTwice pre num initial cells policy preflight build preflightNext buildNext =
        ok (.Err (.Inventory .Work), middle.1, {middle.2.1 with attempts := work}, middle.2.2) := by
  have before := installed pre num initial cells policy preflight build (first, middle)
    ((ResultModel.State.normalize_success _ first middle).mpr returned)
  have empty : middle.2.2.remaining = 0#u64 := by
    have charged := before.checks
    dsimp only at charged
    scalar_tac
  obtain ⟨work, debit, prepared⟩ := Orchestration.inventory_refusal pre num middle.1 middle.2.1 cells policy.val
    middle.2.2 (preflightNext first middle) (buildNext first middle) shape builder ready accepted attempts
    candidate measured built .Work middle.2.2
    (Construction.check_exhausted middle.1 candidate measured policy.val middle.2.2 empty)
  have refused := CheckedExecution.refusal pre num middle.1 middle.2.1 cells policy.val middle.2.2
    (preflightNext first middle) (buildNext first middle) (.Inventory .Work) _ middle.2.2 prepared
  refine ⟨work, ?_, before.accepted, empty, ?_⟩
  · have firstDebit := before.attempts
    dsimp only at firstDebit
    omega
  · unfold runTwice
    rw [returned, ResultModel.State.chain_return]
    exact refused

end Navier.Verification.CheckedSequence

/-- info: 'Navier.Verification.CheckedSequence.success_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedSequence.success_spec

/-- info: 'Navier.Verification.CheckedSequence.last_check_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedSequence.last_check_refusal
