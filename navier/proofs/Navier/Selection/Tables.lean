import Navier.Selection.Checked
import Vav.Checker.Canonical

/-! Every Boolean map has an admitted selector and a capture-free substitution. -/

namespace Navier.SourceProofs.Selection.Tables

open Aeneas Aeneas.Std Result vav_core
open Vav Vav.Indexed Vav.Observation

private def lowered : term.Term :=
  ⟨2#usize, .Choose (.Parameter 0#usize) (.Parameter 1#usize) (.Literal false)⟩

private def bytes : alloc.vec.Vec U8 :=
  ⟨targetCanonicalBytes lowered.body, by change 55 ≤ Usize.max; scalar_tac⟩

private def condition : encoding.Quotation :=
  ⟨⟨2#usize, quoteTarget lowered.body⟩, lowered, bytes⟩

private def lengths : assignment.Lengths := ⟨2#usize, 2#usize⟩

private def declaration : assignment.Declaration :=
  ⟨⟨lowered, alloc.vec.Vec.deref bytes⟩, 1#usize, lengths⟩

private def packet : assignment.Quotation := ⟨condition, 1#usize, lengths⟩

private def code : Indexed.Term 2 := .branch (.param 0) (.param 1) (.lit false)

private theorem encoded : Indexed.Encodes lowered.body code :=
  .conditional (.parameter 0#usize (by decide)) (.parameter 1#usize (by decide)) (.literal false)

private theorem quoted : quote_encoding lowered bytes = ok (.Ok condition) :=
  (Quotation.construct_iff lowered bytes condition).mpr
    ⟨Checker.validate_canonical _ _ _ rfl (by decide), rfl⟩

private theorem admitted : admit_assignment declaration.condition lengths = ok (.Ok declaration) :=
  (AssignmentAdmission.admit_iff _ _ _).mpr ⟨rfl, rfl, rfl, by decide⟩

private theorem realized : AssignmentRealization.Realizes condition.source.body ⟨2, by decide⟩ declaration :=
  Quotation.realizes lowered bytes condition ⟨2, by decide⟩ rfl (by simp [lowered, targetScoped])
    quoted _ rfl lengths declaration admitted

private def entrySource : program.Program := ⟨2#usize, .Parameter 0#usize⟩
private def entry : Entry 2 := .value (.param 0)

private theorem constructed_body : ∃ body,
    value_record entrySource = ok (.Ok body) ∧ RecordSource.Checked body entry :=
  RecordConstruction.value entrySource ⟨2#usize, .Parameter 0#usize⟩ (.param 0)
    (by simp [entrySource, program.Program.lower, term.Term.lower, core.lower])
    (by simp [entrySource, sourceScoped]) rfl rfl (.parameter 0#usize (by decide))
    (by decide) (by decide) (by decide)

def choose (no yes readout : Bool) : Bool := if readout then yes else no

private def tailTerm (no yes : Bool) : term.Term :=
  ⟨2#usize, .Choose (.Parameter 1#usize) (.Literal yes) (.Literal no)⟩
private def tailBytes (no yes : Bool) : alloc.vec.Vec U8 :=
  ⟨targetCanonicalBytes (tailTerm no yes).body, by
    apply Nat.le_trans (m := 64) ?_ (by scalar_tac)
    cases no <;> cases yes <;> decide⟩
private def tailQuote (no yes : Bool) : encoding.Quotation :=
  ⟨⟨2#usize, quoteTarget (tailTerm no yes).body⟩, tailTerm no yes, tailBytes no yes⟩
private def tail (no yes : Bool) : record.continuation.Continuation := ⟨no, tailQuote no yes⟩
private def cases (no yes : Bool) : RecordContinuation.Cases :=
  ⟨no, .branch (.param 1) (.lit yes) (.lit no)⟩

private theorem tail_quoted (no yes : Bool) :
    quote_encoding (tailTerm no yes) (tailBytes no yes) = ok (.Ok (tailQuote no yes)) :=
  (Quotation.construct_iff _ _ _).mpr
    ⟨Checker.validate_canonical _ _ _ rfl (by cases no <;> cases yes <;> decide), rfl⟩

private theorem tail_realized (no yes : Bool) : RecordContinuation.Realizes (tail no yes) (cases no yes) :=
  ⟨rfl, rfl, .conditional (.parameter 1#usize (by decide)) (.literal yes) (.literal no), tail_quoted no yes⟩

private def captures : Slice Bool := ⟨[true], by scalar_tac⟩
private theorem capture_source : Evaluation.Captures (arity := 1) (true, ()) captures :=
  ⟨rfl, fun slot => by fin_cases slot; rfl⟩

theorem constructed (no yes : Bool) : ∃ selector : Navier.SourceProofs.Selection.Checked,
    quote_assignment condition lengths = ok (.Ok selector.program.assignment) ∧
    value_record entrySource = ok (.Ok selector.program.body) ∧
    admit_record selector.program.assignment selector.program.body = ok (.Ok selector.program) ∧
    admit_record_continuation no (tailQuote no yes) = ok (.Ok selector.consumer) ∧
    selector.output = choose no yes := by
  obtain ⟨body, built, checked⟩ := constructed_body
  have actualCode := SubstitutionExecution.realized_code realized code encoded
  let source : record.Program := ⟨packet, body⟩
  let selector : Navier.SourceProofs.Selection.Checked :=
    ⟨source, declaration, rfl, condition.source.body, ⟨2, by decide⟩, realized,
      entry, checked, tail no yes, cases no yes, tail_realized no yes,
      (true, ()), captures, capture_source⟩
  refine ⟨selector, (RecordBinding.quotation_return condition lengths declaration admitted).1,
    built, ?_, ?_, ?_⟩
  · exact (RecordBinding.admit_iff packet body source).mpr
      ⟨UScalar.eq_of_val_eq checked.context, rfl⟩
  · exact (RecordContinuation.admit_iff no (tailQuote no yes) (tail no yes)).mpr ⟨rfl, rfl⟩
  · funext readout
    change (cases no yes).eval ((realized.checked.code.recordCode entry).eval (true, ()) readout) = _
    rw [actualCode]
    cases readout <;> rfl

private def substitution : Substitution 1 0 := fun _ => .lit true
private def replacements : Slice term.Term := ⟨[⟨0#usize, .Literal true⟩], by scalar_tac⟩
private theorem replacements_source : SubstitutionExecution.Replacements substitution replacements := by
  refine ⟨rfl, ?_⟩
  intro slot
  refine ⟨⟨0#usize, .Literal true⟩, ?_, rfl, .literal true⟩
  fin_cases slot
  rfl
private def noCaptures : Slice Bool := ⟨[], by scalar_tac⟩
private theorem no_capture_source : Evaluation.Captures (arity := 0) () noCaptures :=
  ⟨rfl, fun slot => Fin.elim0 slot⟩

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

theorem constructed_execution (no yes : Bool) : ∃ selector : NavierSource.hybrid.selection.Selector,
    NavierSource.hybrid.selection.Selector.new selector.program selector.consumer selector.captures = ok (.Ok selector) ∧
    ∀ (plan : NavierSource.hybrid.continuation.DelayPlan)
      (initial : Navier.SourceProofs.Caller.Owner) (policy : NavierSource.inventory.InventoryPolicy),
      NavierSource.hybrid.selection.Selector.execute selector plan initial.1 policy initial.2 = (do
        let returned ← NavierSource.hybrid.continuation.DelayPlan.execute
          (Navier.SourceProofs.Selection.Routing.plan (choose no yes) plan) initial.1 policy initial.2
        ok (Navier.SourceProofs.Selection.Routing.embed (choose no yes) returned)) := by
  obtain ⟨source, _, _, _, _, output⟩ := constructed no yes
  refine ⟨source.native, source.formation, ?_⟩
  simpa only [output] using source.execution

theorem substituted_execution (no yes : Bool) : ∃ original output,
    admit_record packet original.body = ok (.Ok original) ∧
    substitute_record original 0#usize replacements = ok (.Ok output) ∧
    NavierSource.hybrid.selection.Selector.new output (tail no yes) noCaptures =
      ok (.Ok ⟨output, tail no yes, noCaptures⟩) ∧
    ∀ (plan : NavierSource.hybrid.continuation.DelayPlan)
      (initial : Navier.SourceProofs.Caller.Owner) (policy : NavierSource.inventory.InventoryPolicy),
      NavierSource.hybrid.selection.Selector.execute ⟨output, tail no yes, noCaptures⟩
        plan initial.1 policy initial.2 = (do
        let returned ← NavierSource.hybrid.continuation.DelayPlan.execute
          (Navier.SourceProofs.Selection.Routing.plan (choose no yes) plan) initial.1 policy initial.2
        ok (Navier.SourceProofs.Selection.Routing.embed (choose no yes) returned)) := by
  obtain ⟨body, _, checked⟩ := constructed_body
  let original : record.Program := ⟨packet, body⟩
  let selector : Navier.SourceProofs.Selection.Checked :=
    ⟨original, declaration, rfl, condition.source.body, ⟨2, by decide⟩, realized,
      entry, checked, tail no yes, cases no yes, tail_realized no yes,
      (true, ()), captures, capture_source⟩
  have actualCode := SubstitutionExecution.realized_code realized code encoded
  obtain ⟨output, substituted, formed, executed⟩ := selector.substituted_execution
    0#usize (by decide) substitution replacements replacements_source
    (fun slot => by change 1 ≤ 193 ∧ 1 ≤ 32 ∧ 10 ≤ 262144; decide)
    (by rw [actualCode]; change 4 ≤ 193 ∧ 2 ≤ 32 ∧ 45 ≤ 262144; decide)
    (by change 1 ≤ 193 ∧ 1 ≤ 32 ∧ (1 ≤ 193 ∧ 1 ≤ 32 ∧ 13 ≤ 262144); decide)
    () noCaptures no_capture_source
  have table : (fun readout => (cases no yes).eval
      ((realized.checked.code.recordCode entry).eval (substitution.inputs ()) readout)) =
      choose no yes := by
    rw [actualCode]
    funext readout
    cases readout <;> rfl
  refine ⟨original, output, (RecordBinding.admit_iff packet body original).mpr
    ⟨UScalar.eq_of_val_eq checked.context, rfl⟩, substituted, formed, ?_⟩
  erw [table] at executed
  exact executed

end Navier.SourceProofs.Selection.Tables

/-- info: 'Navier.SourceProofs.Selection.Tables.constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Selection.Tables.constructed
/-- info: 'Navier.SourceProofs.Selection.Tables.constructed_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Selection.Tables.constructed_execution

/-- info: 'Navier.SourceProofs.Selection.Tables.substituted_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Selection.Tables.substituted_execution
