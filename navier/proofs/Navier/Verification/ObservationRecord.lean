import Navier.Verification.ObservedCaller
import Vav.RecordBinding
import Vav.RecordConstruction
import Vav.RecordSubstitution
import Vav.Checker.Canonical

/-! Checked records retain the actual first contact and its three discrete readings. -/

namespace Navier.Verification.ObservationRecord

open Aeneas Aeneas.Std Result vav_core
open Vav Vav.Indexed Vav.Observation
open NavierSource NavierSource.hybrid NavierSource.inventory
open Navier.SourceProofs Caller

private def lowered : term.Term := ⟨3#usize, .Parameter 0#usize⟩

private def bytes : alloc.vec.Vec U8 :=
  ⟨targetCanonicalBytes lowered.body, by change 13 ≤ Usize.max; scalar_tac⟩

private def condition : encoding.Quotation :=
  ⟨⟨3#usize, .Parameter 0#usize⟩, lowered, bytes⟩

private def lengths : assignment.Lengths := ⟨3#usize, 3#usize⟩

private def declaration : assignment.Declaration :=
  ⟨⟨lowered, alloc.vec.Vec.deref bytes⟩, 2#usize, lengths⟩

private def packet : assignment.Quotation := ⟨condition, 2#usize, lengths⟩

private theorem quoted : quote_encoding lowered bytes = ok (.Ok condition) :=
  (Quotation.construct_iff lowered bytes condition).mpr
    ⟨Checker.validate_canonical _ _ _ rfl (by decide), rfl⟩

private theorem admitted : admit_assignment declaration.condition lengths = ok (.Ok declaration) :=
  (AssignmentAdmission.admit_iff _ _ _).mpr ⟨rfl, rfl, rfl, by decide⟩

private theorem realized : AssignmentRealization.Realizes condition.source.body ⟨3, by decide⟩ declaration :=
  Quotation.realizes lowered bytes condition ⟨3, by decide⟩ rfl (by simp [lowered, targetScoped])
    quoted _ rfl lengths declaration admitted

def entries : Entry 3 :=
  .branch .first (.value (.param 1))
    (.branch .last (.value (.param 0)) (.value (.param 2)))

private theorem parameter_body (slot : Fin 3) :
    ∃ body, value_record ⟨3#usize, .Parameter (Usize.ofNat slot.val (by scalar_tac))⟩ = ok (.Ok body) ∧
      RecordSource.Checked body (.value (.param slot)) := by
  let index := Usize.ofNat slot.val (by scalar_tac)
  exact RecordConstruction.value (arity := 3) ⟨3#usize, .Parameter index⟩
    ⟨3#usize, .Parameter index⟩ (.param slot)
    (by simp [program.Program.lower, term.Term.lower, core.lower])
    (by simp [sourceScoped, index])
    rfl rfl (.parameter index (by simp [index]))
    (by decide) (by simp [Term.measure, Term.measureWith, Size.leaf])
    (by simp [Term.measure, Term.measureWith, Size.leaf])

structure Prepared (program : record.Program) : Prop where
  assignment : program.assignment = packet
  body : RecordSource.Checked program.body entries
  constructed : admit_record packet program.body = ok (.Ok program)

theorem prepare :
    quote_encoding lowered bytes = ok (.Ok condition) ∧
    quote_assignment condition lengths = ok (.Ok packet) ∧
    ∃ program, Prepared program := by
  obtain ⟨allowances, _, ha⟩ := parameter_body 1
  obtain ⟨credit, _, hc⟩ := parameter_body 2
  obtain ⟨exact, _, he⟩ := parameter_body 0
  obtain ⟨first, _, hf⟩ := RecordConstruction.first 3#usize (by decide)
  obtain ⟨last, _, hl⟩ := RecordConstruction.last 3#usize (by decide)
  obtain ⟨tail, _, ht⟩ := RecordConstruction.branch last exact credit _ _ _ hl he hc
    (by decide) (by decide)
  obtain ⟨body, _, checked⟩ := RecordConstruction.branch first allowances tail _ _ _ hf ha ht
    (by decide) (by decide)
  let program : record.Program := ⟨packet, body⟩
  refine ⟨quoted, (RecordBinding.quotation_return condition lengths declaration admitted).1,
    program, rfl, checked, ?_⟩
  exact (RecordBinding.admit_iff packet body program).mpr
    ⟨UScalar.eq_of_val_eq checked.context, rfl⟩

theorem Prepared.bounded {program : record.Program} (prepared : Prepared program) :
    program.body.arity.val = 3 ∧ program.body.nodes.val = 7 ∧ program.body.depth.val = 3 :=
  ⟨prepared.body.context, prepared.body.nodes, prepared.body.depth⟩

private def nativeValues (allowances credit : Bool) : Env 2 := (allowances, credit, ())

private def nativeCaptures (allowances credit : Bool) : Slice Bool :=
  ⟨[allowances, credit], by scalar_tac⟩

private theorem nativeCaptures_agree (allowances credit : Bool) :
    Evaluation.Captures (nativeValues allowances credit) (nativeCaptures allowances credit) := by
  refine ⟨rfl, ?_⟩
  intro slot
  fin_cases slot <;> rfl

private theorem native_bind {W : Type} {program : record.Program} (prepared : Prepared program)
    (witness : W) (allowances credit exact : Bool) :
    bind_record program witness exact (nativeCaptures allowances credit) =
      ok (.Ok ⟨witness, program.body, nativeCaptures allowances credit, exact, 3#usize⟩) := by
  have view : declaration_quoted_assignment program.assignment = ok declaration := by
    rw [prepared.assignment]; rfl
  have source := RecordBinding.bind_return program declaration view realized witness exact
    (nativeValues allowances credit) (nativeCaptures allowances credit) (nativeCaptures_agree allowances credit)
  have code := SubstitutionExecution.realized_code realized (.param 0) (.parameter 0#usize (by decide))
  rw [code] at source
  change bind_record program witness exact (nativeCaptures allowances credit) =
    ok (.Ok ⟨witness, program.body, nativeCaptures allowances credit, exact,
      if exact then 3#usize else 3#usize⟩) at source
  simpa only [ite_self] using source

private theorem native_get {W : Type} {program : record.Program} (prepared : Prepared program)
    (witness : W) (allowances credit exact : Bool) (index : Usize) :
    get_record (⟨witness, program.body, nativeCaptures allowances credit, exact, 3#usize⟩ : record.Record W) index =
      if index.val < 3 then
        ok (some (if index.val == 0 then allowances else if index.val + 1 == 3 then exact else credit))
      else ok none := by
  let result : record.Record W := ⟨witness, program.body, nativeCaptures allowances credit, exact, 3#usize⟩
  by_cases inside : index.val < 3
  · rw [if_pos inside]
    exact RecordSource.get (arity := 2) result prepared.body (nativeValues allowances credit)
      (nativeCaptures_agree allowances credit) index inside
  · rw [if_neg inside]
    exact RecordSource.get_outside result index (Nat.le_of_not_lt inside)

private theorem native_exact {W : Type} {program : record.Program} (prepared : Prepared program)
    (witness : W) (allowances credit exact : Bool) :
    get_record (⟨witness, program.body, nativeCaptures allowances credit, exact, 3#usize⟩ : record.Record W) 2#usize =
      ok (some exact) := by
  simpa using native_get prepared witness allowances credit exact 2#usize

def slot : observation.DelayObservation → Usize
  | .DelayAllowances => 0#usize
  | .CheckerCredit => 1#usize
  | .ExactInventory => 2#usize

private theorem native_read {W : Type} {program : record.Program} (prepared : Prepared program)
    (witness : W) (allowances credit exact : Bool) (selected : observation.DelayObservation) :
    get_record (⟨witness, program.body, nativeCaptures allowances credit, exact, 3#usize⟩ : record.Record W)
        (slot selected) =
      ok (some (match selected with
        | .DelayAllowances => allowances | .CheckerCredit => credit | .ExactInventory => exact)) := by
  cases selected with
  | ExactInventory => exact native_exact prepared witness allowances credit exact
  | CheckerCredit => simpa [slot] using native_get prepared witness allowances credit exact 1#usize
  | DelayAllowances => simpa [slot] using native_get prepared witness allowances credit exact 0#usize

private def constants (allowances credit : Bool) : Substitution 2 0 :=
  fun slot => .lit (lookup slot (nativeValues allowances credit))

private def literals (allowances credit : Bool) : Slice term.Term :=
  ⟨[⟨0#usize, .Literal allowances⟩, ⟨0#usize, .Literal credit⟩], by scalar_tac⟩

private theorem literals_encode (allowances credit : Bool) :
    SubstitutionExecution.Replacements (constants allowances credit) (literals allowances credit) := by
  refine ⟨rfl, ?_⟩
  intro slot
  fin_cases slot <;> exact ⟨_, rfl, rfl, .literal _⟩

private def emptyCaptures : Slice Bool := ⟨[], by scalar_tac⟩

private theorem native_specialize {program : record.Program} (prepared : Prepared program)
    (allowances credit : Bool) :
    ∃ output, substitute_record program 0#usize (literals allowances credit) = ok (.Ok output) ∧
      ∀ (W : Type) (witness : W) (exact : Bool), ∃ result,
        bind_record output witness exact emptyCaptures = ok (.Ok result) ∧
        result.witness = witness ∧ result.length.val = 3 ∧
        ∀ index : Usize, get_record result index =
          get_record (⟨witness, program.body, nativeCaptures allowances credit, exact, 3#usize⟩ : record.Record W)
            index := by
  have view : declaration_quoted_assignment program.assignment = ok declaration := by
    rw [prepared.assignment]; rfl
  have code := SubstitutionExecution.realized_code realized (.param 0) (.parameter 0#usize (by decide))
  obtain ⟨output, substituted, interpreted⟩ := RecordSubstitution.construct_interprets
    program declaration view realized entries prepared.body 0#usize (by decide)
    (constants allowances credit) (literals allowances credit) (literals_encode allowances credit)
    (fun slot => by
      unfold SubstitutionPreflight.WithinBudget
      fin_cases slot <;> cases allowances <;> cases credit <;> decide)
    (by rw [code]; change 1 ≤ 193 ∧ 1 ≤ 32 ∧ 13 ≤ 262144; decide)
    (by
      change 7 ≤ 193 ∧ 3 ≤ 32 ∧ True ∧
        SubstitutionPreflight.WithinBudget (.lit allowances : Indexed.Term 1) ∧
        True ∧ SubstitutionPreflight.WithinBudget (.param 0 : Indexed.Term 1) ∧
        SubstitutionPreflight.WithinBudget (.lit credit : Indexed.Term 1)
      unfold SubstitutionPreflight.WithinBudget
      cases allowances <;> cases credit <;> decide)
  refine ⟨output, substituted, ?_⟩
  intro W witness exact
  have captures : Evaluation.Captures (arity := 0) () emptyCaptures :=
    ⟨rfl, fun slot => Fin.elim0 slot⟩
  obtain ⟨result, returned, retained, size, indexed⟩ := interpreted W witness exact () _ captures
  rw [code] at size indexed
  refine ⟨result, returned, retained, ?_, ?_⟩
  · cases exact <;> exact size
  · intro index
    rw [native_get prepared]
    cases exact <;> exact indexed index

variable [PublicTypes]

private def label {initial : Owner} {policy : Policy.AdmittedPolicy}
    (selected : observation.DelayObservation) (witness : PublicObservation.Witness initial policy) : Bool :=
  Caller.read selected witness.1.1.2 witness.1.2

private def captures {initial : Owner} {policy : Policy.AdmittedPolicy}
    (witness : PublicObservation.Witness initial policy) : Slice Bool :=
  ⟨[label .DelayAllowances witness, label .CheckerCredit witness], by scalar_tac⟩

def bound {initial : Owner} {policy : Policy.AdmittedPolicy}
    (program : record.Program) (witness : PublicObservation.Witness initial policy) :
    record.Record (PublicObservation.Witness initial policy) :=
  ⟨witness, program.body, captures witness, label .ExactInventory witness, 3#usize⟩

def bind {initial : Owner} {policy : Policy.AdmittedPolicy}
    (program : record.Program) (witness : PublicObservation.Witness initial policy) := do
  let allowances ← observation.DelayObservation.read .DelayAllowances
    witness.1.1.2 witness.1.2.1.budget witness.1.2.2
  let credit ← observation.DelayObservation.read .CheckerCredit
    witness.1.1.2 witness.1.2.1.budget witness.1.2.2
  let exact ← observation.DelayObservation.read .ExactInventory
    witness.1.1.2 witness.1.2.1.budget witness.1.2.2
  bind_record program witness exact (⟨[allowances, credit], by scalar_tac⟩ : Slice Bool)

theorem bind_returns {initial : Owner} {policy : Policy.AdmittedPolicy}
    {program : record.Program} (prepared : Prepared program)
    (witness : PublicObservation.Witness initial policy) :
    bind program witness = ok (.Ok (bound program witness)) := by
  simp only [bind, Observation.read_source, bind_tc_ok]
  exact native_bind prepared witness _ _ _

theorem bind_returned_iff {initial : Owner} {policy : Policy.AdmittedPolicy}
    {program : record.Program} (prepared : Prepared program)
    (witness : PublicObservation.Witness initial policy)
    (result : record.Record (PublicObservation.Witness initial policy)) :
    bind program witness = ok (.Ok result) ↔ result = bound program witness := by
  rw [bind_returns prepared]
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, eq_comm]

theorem get_returns {initial : Owner} {policy : Policy.AdmittedPolicy}
    {program : record.Program} (prepared : Prepared program)
    (witness : PublicObservation.Witness initial policy) (index : Usize) :
    get_record (bound program witness) index =
      if index.val < 3 then
        ok (some (if index.val == 0 then label .DelayAllowances witness
          else if index.val + 1 == 3 then label .ExactInventory witness
          else label .CheckerCredit witness))
      else ok none :=
  native_get prepared witness _ _ _ index

theorem read_returns {initial : Owner} {policy : Policy.AdmittedPolicy}
    {program : record.Program} (prepared : Prepared program)
    (witness : PublicObservation.Witness initial policy) (selected : observation.DelayObservation) :
    get_record (bound program witness) (slot selected) =
      ok (some (Caller.read selected witness.1.1.2 witness.1.2)) := by
  cases selected <;> exact native_read prepared witness _ _ _ _

theorem read_source {initial : Owner} {policy : Policy.AdmittedPolicy}
    {program : record.Program} (prepared : Prepared program)
    (witness : PublicObservation.Witness initial policy) (selected : observation.DelayObservation) :
    get_record (bound program witness) (slot selected) = (do
      let reading ← observation.DelayObservation.read selected
        witness.1.1.2 witness.1.2.1.budget witness.1.2.2
      ok (some reading)) := by
  rw [read_returns prepared, Observation.read_source]
  rfl

theorem bound_retains {initial : Owner} {policy : Policy.AdmittedPolicy}
    (program : record.Program) (witness : PublicObservation.Witness initial policy) :
    (bound program witness).witness = witness ∧ (bound program witness).length.val = 3 := ⟨rfl, rfl⟩

def select {initial : Owner} {policy : Policy.AdmittedPolicy} (plan : continuation.DelayPlan)
    (result : record.Record (PublicObservation.Witness initial policy)) : Result (Option F64) := do
  let exact ← get_record result (slot .ExactInventory)
  ok (exact.map (fun bit => if bit then plan.exact else plan.inexact))

theorem select_returns {initial : Owner} {policy : Policy.AdmittedPolicy}
    {program : record.Program} (prepared : Prepared program) (plan : continuation.DelayPlan)
    (witness : PublicObservation.Witness initial policy) :
    select plan (bound program witness) = ok (some (Caller.selected plan witness.1.1.2 witness.1.2)) := by
  have entry : get_record (bound program witness) 2#usize = ok (some (label .ExactInventory witness)) :=
    native_exact prepared witness _ _ _
  simp only [select, slot, entry, bind_tc_ok, Option.map_some]
  rfl

def specialize {initial : Owner} {policy : Policy.AdmittedPolicy}
    (program : record.Program) (witness : PublicObservation.Witness initial policy) :=
  substitute_record program 0#usize
    (literals (label .DelayAllowances witness) (label .CheckerCredit witness))

theorem specialize_returns {initial : Owner} {policy : Policy.AdmittedPolicy}
    {program : record.Program} (prepared : Prepared program) (plan : continuation.DelayPlan)
    (witness : PublicObservation.Witness initial policy) :
    ∃ output result, specialize program witness = ok (.Ok output) ∧
      bind_record output witness (Caller.read .ExactInventory witness.1.1.2 witness.1.2) emptyCaptures =
        ok (.Ok result) ∧
      result.witness = witness ∧ result.length.val = 3 ∧
      (∀ index, get_record result index = get_record (bound program witness) index) ∧
      select plan result = ok (some (Caller.selected plan witness.1.1.2 witness.1.2)) := by
  obtain ⟨output, substituted, interpreted⟩ :=
    native_specialize prepared (label .DelayAllowances witness) (label .CheckerCredit witness)
  obtain ⟨result, returned, retained, size, indexed⟩ :=
    interpreted _ witness (label .ExactInventory witness)
  refine ⟨output, result, substituted, returned, retained, size, indexed, ?_⟩
  have same : select plan result = select plan (bound program witness) := by
    simp only [select, indexed]
    rfl
  exact same.trans (select_returns prepared plan witness)

theorem exact_inventory {initial : Owner} {policy : Policy.AdmittedPolicy}
    {program : record.Program} (prepared : Prepared program)
    (witness : PublicObservation.Witness initial policy) :
    get_record (bound program witness) 2#usize = ok (some true) ↔
      ((Adapter.words (Construction.buffer initial.1.state)).val.map Word.magnitude).sum =
        ((Adapter.words (Construction.buffer witness.1.2.1.state)).val.map Word.magnitude).sum := by
  have exact : label .ExactInventory witness = true ↔ _ :=
    PublicObservation.exact_inventory witness (PublicObservation.bind .ExactInventory witness)
  have entry : get_record (bound program witness) 2#usize = ok (some (label .ExactInventory witness)) :=
    native_exact prepared witness _ _ _
  rw [entry]
  simpa only [Result.ok.injEq, Option.some.injEq] using exact

variable [PublicOperations]

theorem followed {plan : continuation.DelayPlan} {initial : Owner} {policy : Policy.AdmittedPolicy}
    {value : Value} {middle : Owner} {second : Decision × Owner}
    {program : record.Program} (prepared : Prepared program)
    (contact : ObservedCaller.Followed plan initial policy value middle second) :
    bind program contact.contact.witness = ok (.Ok (bound program contact.contact.witness)) ∧
      select plan (bound program contact.contact.witness) =
        ok (some (if contact.exact.val then plan.exact else plan.inexact)) ∧
      Caller.call middle (if contact.exact.val then plan.exact else plan.inexact) policy.val = ok second := by
  refine ⟨bind_returns prepared _, ?_, contact.next⟩
  rw [select_returns prepared]
  exact congrArg (fun target => ok (some target)) (contact.contact.selected_eq plan contact.exact).symm

end Navier.Verification.ObservationRecord

/-- info: 'Navier.Verification.ObservationRecord.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservationRecord.prepare
/-- info: 'Navier.Verification.ObservationRecord.Prepared.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservationRecord.Prepared.bounded
/-- info: 'Navier.Verification.ObservationRecord.bind_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservationRecord.bind_returns
/-- info: 'Navier.Verification.ObservationRecord.bind_returned_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservationRecord.bind_returned_iff
/-- info: 'Navier.Verification.ObservationRecord.get_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservationRecord.get_returns
/-- info: 'Navier.Verification.ObservationRecord.read_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservationRecord.read_returns
/-- info: 'Navier.Verification.ObservationRecord.read_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservationRecord.read_source
/-- info: 'Navier.Verification.ObservationRecord.bound_retains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservationRecord.bound_retains
/-- info: 'Navier.Verification.ObservationRecord.select_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservationRecord.select_returns
/-- info: 'Navier.Verification.ObservationRecord.specialize_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservationRecord.specialize_returns
/-- info: 'Navier.Verification.ObservationRecord.exact_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservationRecord.exact_inventory
/-- info: 'Navier.Verification.ObservationRecord.followed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservationRecord.followed
