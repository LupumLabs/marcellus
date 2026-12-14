import Navier.Selection.Routing
import Vav.RecordContinuation

/-! Formation and whole execution follow the checked source and immutable captures. -/

namespace Navier.SourceProofs.Selection

open Aeneas Aeneas.Std Result
open Vav vav_core
open Navier.SourceProofs
open NavierSource.hybrid NavierSource.inventory
open NavierSource.hybrid.selection

structure Checked where
  program : record.Program
  declaration : assignment.Declaration
  view : declaration_quoted_assignment program.assignment = ok declaration
  expression : core.Expression
  scope : Fin 9
  assignment : AssignmentRealization.Realizes expression scope declaration
  entry : Observation.Entry (declaration.«parameters».val + 1)
  body : RecordSource.Checked program.body entry
  consumer : record.continuation.Continuation
  cases : RecordContinuation.Cases
  consumerSource : RecordContinuation.Realizes consumer cases
  values : Indexed.Env declaration.«parameters».val
  captures : Slice Bool
  captureSource : Evaluation.Captures values captures

def Checked.native (source : Checked) : Selector :=
  ⟨source.program, source.consumer, source.captures⟩

def Checked.output (source : Checked) (readout : Bool) : Bool :=
  source.cases.eval ((source.assignment.checked.code.recordCode source.entry).eval source.values readout)

def BindingSemantics (program : record.Program) (consumer : record.continuation.Continuation)
    (captures : Slice Bool) (choose : Bool → Bool) : Prop :=
  ∀ (W : Type) (witness : W) (readout : Bool), ∃ result,
    bind_record program witness readout captures = ok (.Ok result) ∧
    apply_record_continuation consumer result = ok (choose readout)

theorem binding_formation {program : record.Program}
    {consumer : record.continuation.Continuation} {captures : Slice Bool} {choose : Bool → Bool}
    (binding : BindingSemantics program consumer captures choose) :
    Selector.new program consumer captures = ok (.Ok ⟨program, consumer, captures⟩) := by
  have count : captures.val.length = program.assignment.«parameters».val := by
    by_contra mismatch
    obtain ⟨result, returned, _⟩ := binding Unit () false
    have refused := RecordBinding.bind_captures program () false captures mismatch
    rw [refused] at returned
    cases Result.ok.inj returned
  have sameCount : Slice.len captures = program.assignment.«parameters» := UScalar.eq_of_val_eq count
  simp only [Selector.new, vav.record.Program.assignment, record.Program.impl.assignment,
    vav.assignment.Quotation.declaration, assignment.Quotation.declaration,
    encoding.Quotation.checked_bytes,
    vav.assignment.Declaration.parameters, assignment.Declaration.impl.parameters,
    bind_tc_ok, sameCount, bne_self_eq_false, Bool.false_eq_true, if_false]

theorem binding_selection {program : record.Program}
    {consumer : record.continuation.Continuation} {captures : Slice Bool} {choose : Bool → Bool}
    (binding : BindingSemantics program consumer captures choose)
    (receipt : InventoryAcceptance) (readout : Bool) :
    Selector.select ⟨program, consumer, captures⟩ receipt readout = ok (.Ok (choose readout)) := by
  obtain ⟨result, returned, selected⟩ := binding InventoryAcceptance receipt readout
  change (do
    let bound ← bind_record program receipt readout captures
    match bound with
    | .Ok record => do
      let chosen ← apply_record_continuation consumer record
      ok (core.result.Result.Ok chosen)
    | .Err error => ok (core.result.Result.Err error)) = ok (core.result.Result.Ok (choose readout))
  simp only [returned, bind_tc_ok, selected]

theorem Checked.binding (source : Checked) :
    BindingSemantics source.program source.consumer source.captures source.output := by
  intro W witness readout
  obtain ⟨result, returned⟩ : ∃ result,
      bind_record source.program witness readout source.captures = ok (.Ok result) :=
    ⟨_, RecordBinding.bind_return source.program source.declaration source.view source.assignment
      witness readout source.values source.captures source.captureSource⟩
  exact ⟨result, returned, RecordContinuation.bind_apply source.consumer source.cases
    source.consumerSource source.program source.declaration source.view source.assignment
    source.entry source.body witness readout source.values source.captures source.captureSource result returned⟩

theorem Checked.formation (source : Checked) :
    Selector.new source.program source.consumer source.captures = ok (.Ok source.native) :=
  binding_formation source.binding

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

theorem Checked.execution (source : Checked) (original : continuation.DelayPlan)
    (initial : Caller.Owner) (policy : InventoryPolicy) :
    Selector.execute source.native original initial.1 policy initial.2 = (do
      let returned ← continuation.DelayPlan.execute (Routing.plan source.output original) initial.1 policy initial.2
      ok (Routing.embed source.output returned)) :=
  Routing.execution source.native source.output (binding_selection source.binding) original initial policy

theorem Checked.substituted_execution (source : Checked)
    (parameters : Usize) (targetBound : parameters.val ≤ 7)
    (σ : Indexed.Substitution source.declaration.«parameters».val parameters.val)
    (replacements : Slice term.Term) (entries : SubstitutionExecution.Replacements σ replacements)
    (budgets : ∀ slot, SubstitutionPreflight.WithinBudget
      ((σ slot).substitute (fun index => .param index.succ)))
    (conditionBudget : SubstitutionPreflight.WithinBudget
      (source.assignment.checked.code.condition.substitute σ.lift))
    (bodyBudget : RecordSubstitution.WithinBudget (source.entry.reindex σ.lift))
    (values : Indexed.Env parameters.val) (captures : Slice Bool)
    (agree : Evaluation.Captures values captures) :
    let choose := fun readout => source.cases.eval
      ((source.assignment.checked.code.recordCode source.entry).eval (σ.inputs values) readout)
    ∃ output, substitute_record source.program parameters replacements = ok (.Ok output) ∧
      Selector.new output source.consumer captures = ok (.Ok ⟨output, source.consumer, captures⟩) ∧
      ∀ (original : continuation.DelayPlan) (initial : Caller.Owner) (policy : InventoryPolicy),
        Selector.execute ⟨output, source.consumer, captures⟩ original initial.1 policy initial.2 = (do
          let returned ← continuation.DelayPlan.execute (Routing.plan choose original) initial.1 policy initial.2
          ok (Routing.embed choose returned)) := by
  obtain ⟨output, substituted, interpreted⟩ := RecordContinuation.substitute_interprets
    source.consumer source.cases source.consumerSource source.program source.declaration source.view
    source.assignment source.entry source.body parameters targetBound σ replacements entries budgets
    conditionBudget bodyBudget
  let choose := fun readout => source.cases.eval
    ((source.assignment.checked.code.recordCode source.entry).eval (σ.inputs values) readout)
  have binding : BindingSemantics output source.consumer captures choose := by
    intro W witness readout
    obtain ⟨result, returned, selected, _⟩ := interpreted W witness readout values captures agree
    exact ⟨result, returned, selected⟩
  exact ⟨output, substituted, binding_formation binding,
    Routing.execution _ choose (binding_selection binding)⟩

end Navier.SourceProofs.Selection

/-- info: 'Navier.SourceProofs.Selection.binding_formation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Selection.binding_formation
/-- info: 'Navier.SourceProofs.Selection.binding_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Selection.binding_selection
/-- info: 'Navier.SourceProofs.Selection.Checked.binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Selection.Checked.binding
/-- info: 'Navier.SourceProofs.Selection.Checked.formation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Selection.Checked.formation
/-- info: 'Navier.SourceProofs.Selection.Checked.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Selection.Checked.execution
/-- info: 'Navier.SourceProofs.Selection.Checked.substituted_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Selection.Checked.substituted_execution
