import Minerva.Process.Packet.Substitution
import Navier.Verification.OwnedRelease

/-! Packet interpretation of the audited dispatcher's complete ordinary return. -/

namespace Navier.Verification.ReleasePacket

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open Navier.SourceProofs
open Minerva.Process.Packet

variable [PublicTypes]

abbrev Owner := OwnedRelease.Owner
abbrev Dispatch := OwnedRelease.Dispatch

/-- One atom represents the whole native return, including receipt state. Keys describe it. -/
def packet {Name : Type} (label : Name) (target : Dispatch) : ResourceValue Dispatch Name :=
  .packet (.key target) (.owner ⟨target, label⟩)

def ownerCode {Name : Type} {n : Nat} (label : Name) (target : Dispatch) :
    ResourceCode Dispatch Name n := .owner (.literal (.key target)) (.literal (.rightName label))

def body {Name : Type} (label : Name) (n : Nat) : ResourceCode Dispatch Name (n + 1) :=
  .owner (.var 0) (.literal (.rightName label))

def code {Name : Type} (label : Name) : ResourceCode Dispatch Name 0 := .packet .key (body label 0)

/-- Formation consumes one resource variable; stable data cannot introduce it. -/
def formation {Name : Type} (label : Name) (target : Dispatch) : Value Dispatch Name 0 1 :=
  .packet .key (body label 0) (.literal (.key target)) (.var 0)

theorem formation_formed {Name : Type} (label : Name) (target : Dispatch) :
    (formation label target).Formed Fin.elim0 (fun _ => ownerCode label target) (code label) := by
  refine ⟨.packet rfl ⟨rfl, rfl⟩ (.var 0 ⟨rfl, rfl⟩), ?_⟩
  simp [formation, Value.uses]

theorem formation_return {Name : Type} (label : Name) (target : Dispatch) :
    (formation label target).evaluate Fin.elim0 (fun _ => .owner ⟨target, label⟩) =
      some (packet label target) ∧ (formation label target).uses = {0} := ⟨rfl, rfl⟩

theorem packet_matches {Name : Type} (label : Name) (target : Dispatch) :
    (code label).Matches Fin.elim0 (packet label target) := ⟨rfl, rfl, rfl⟩

theorem packet_inventory {Name : Type} (label : Name) (target : Dispatch) :
    (packet label target).occurrences = {⟨target, label⟩} ∧ (packet label target).Unique := by
  exact ⟨rfl, ResourceValue.unique_owner ⟨target, label⟩⟩

theorem association_iff {Name : Type} (expected actual : Name) (observed returned : Dispatch) :
    (code expected).Matches Fin.elim0 (.packet (.key observed) (.owner ⟨returned, actual⟩)) ↔
      observed = returned ∧ expected = actual := by
  simp [code, body, ResourceCode.Matches, DataExpr.evaluate, DataEnvironment.extend, Data.type]

theorem wrong_owner_rejected {Name : Type} (label : Name) (observed returned : Dispatch)
    (different : observed.owner ≠ returned.owner) :
    ¬ (code label).Matches Fin.elim0 (.packet (.key observed) (.owner ⟨returned, label⟩)) := by
  intro matched
  exact different (congrArg (fun dispatch : Dispatch => dispatch.owner) ((association_iff label label _ _).mp matched).1)

theorem wrong_result_rejected {Name : Type} (label : Name) (observed returned : Dispatch)
    (different : observed.execution ≠ returned.execution) :
    ¬ (code label).Matches Fin.elim0 (.packet (.key observed) (.owner ⟨returned, label⟩)) := by
  intro matched
  exact different (congrArg (fun dispatch : Dispatch => dispatch.execution) ((association_iff label label _ _).mp matched).1)

theorem wrong_name_rejected {Name : Type} (expected actual : Name) (observed returned : Dispatch)
    (different : expected ≠ actual) :
    ¬ (code expected).Matches Fin.elim0 (.packet (.key observed) (.owner ⟨returned, actual⟩)) := by
  intro matched
  exact different ((association_iff expected actual _ _).mp matched).2

theorem equal_field_different_credit_rejected {Name : Type} (label : Name) (observed returned : Dispatch)
    (same : observed.owner.control.simulation.state.dissolved = returned.owner.control.simulation.state.dissolved)
    (different : observed.owner.audit ≠ returned.owner.audit) :
    observed.owner.control.simulation.state.dissolved = returned.owner.control.simulation.state.dissolved ∧
      ¬ (code label).Matches Fin.elim0 (.packet (.key observed) (.owner ⟨returned, label⟩)) := by
  refine ⟨same, wrong_owner_rejected label observed returned ?_⟩
  intro equal
  exact different (congrArg (fun owner : Owner => owner.audit) equal)

theorem changed_receipt_state_rejected {Name : Type} (label : Name) (owner : Owner)
    (steps : alloc.vec.Vec program.Step) (observed returned : ReleaseHistory.Receipt)
    (different : observed.1 ≠ returned.1) :
    ¬ (code label).Matches Fin.elim0
      (.packet (.key ⟨.Ok ⟨steps, .Completed (.Ok observed)⟩, owner⟩)
        (.owner ⟨⟨.Ok ⟨steps, .Completed (.Ok returned)⟩, owner⟩, label⟩)) := by
  apply wrong_result_rejected
  intro equal
  cases equal
  exact different rfl

/-- Erasure reads the resource association, rather than trusting a copied observation. -/
def erase {Name : Type} : ResourceValue Dispatch Name → Option Dispatch
  | .packet _ (.owner atom) => some atom.key
  | _ => none

theorem packet_erases {Name : Type} (label : Name) (target : Dispatch) :
    erase (packet label target) = some target := rfl

theorem matches_canonical {Name : Type} (label : Name) (value : ResourceValue Dispatch Name)
    (matched : (code label).Matches Fin.elim0 value) : ∃ target, value = packet label target := by
  cases value with
  | unit => cases matched
  | owner _ => cases matched
  | tensor _ _ => cases matched
  | closure _ => cases matched
  | packet datum payload =>
    cases payload with
    | unit => cases matched.2
    | tensor _ _ => cases matched.2
    | packet _ _ => cases matched.2
    | closure _ => cases matched.2
    | owner atom =>
      obtain ⟨target, actual⟩ := atom
      have association : datum = .key target ∧ label = actual := by
        simpa only [code, body, ResourceCode.Matches, DataExpr.evaluate,
          DataEnvironment.extend, Fin.cases_zero, Data.rightName.injEq] using matched.2
      obtain ⟨rfl, rfl⟩ := association
      exact ⟨target, rfl⟩

/-- Matching, not raw erasure, validates the descriptive witness and nominal name. -/
theorem matching_erasure {Name : Type} (label : Name) (value : ResourceValue Dispatch Name)
    (target : Dispatch) (matched : (code label).Matches Fin.elim0 value)
    (erased : erase value = some target) : value = packet label target := by
  obtain ⟨actual, rfl⟩ := matches_canonical label value matched
  cases Option.some.inj erased
  rfl

theorem duplicate_owner_rejected {Name : Type} (label : Name) (target : Dispatch) :
    ¬ (Value.tensor (.var 0) (.var 0) : Value Dispatch Name 0 1).Formed Fin.elim0
      (fun _ => ownerCode label target) (.tensor (ownerCode label target) (ownerCode label target)) := by
  intro formed
  simpa [Value.uses] using formed.2

theorem observation_cannot_mint {Name : Type} (label : Name) (target : Dispatch)
    (value : Value Dispatch Name 1 0) :
    value.evaluate (fun _ => .key target) Fin.elim0 ≠ some (.owner ⟨target, label⟩) := by
  intro returned
  have empty := Value.empty_occurrences value (fun _ => .key target) (.owner ⟨target, label⟩) returned
  simp [ResourceValue.occurrences] at empty

def repack {Name : Type} (label : Name) : Value Dispatch Name 1 1 :=
  .packet .key (body label 1) (.var 0) (.var 0)

theorem repack_formed {Name : Type} (label : Name) :
    Continuation.Formed Fin.elim0 Fin.elim0 .key (body label 0) (repack label) (code label) := by
  refine ⟨⟨rfl, rfl⟩, ⟨.packet rfl ⟨rfl, rfl⟩ (.var 0 ⟨rfl, rfl⟩), ?_⟩, ?_⟩ <;>
    simp [repack, Value.uses]

private theorem empty_realizes {Name : Type} : Context.Realizes
    (Fin.elim0 : DataContext 0) (Fin.elim0 : ResourceContext Dispatch Name 0 0) Fin.elim0 Fin.elim0 := by
  refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
  simp [ResourceEnvironment.names, ResourceEnvironment.occurrences]

theorem actual_return_substitutes {Name : Type} (label : Name) (target : Dispatch) :
    ∃ value, (repack label).bindReturned Fin.elim0 Fin.elim0 (.returned (packet label target)) = some value ∧
      (code label).Matches Fin.elim0 value ∧ value.Unique ∧
      value.occurrences = (repack label).uses.bind
        (fun i => ((ResourceEnvironment.extend (Fin.elim0 : ResourceEnvironment Dispatch Name 0)
          (.owner ⟨target, label⟩)) i).occurrences) := by
  apply actual_return_substitution (repack_formed label) Fin.elim0 Fin.elim0 empty_realizes
    (.key target) (.owner ⟨target, label⟩) (packet_matches label target)
  simp [ResourceValue.names, ResourceValue.occurrences, ResourceEnvironment.names,
    ResourceEnvironment.occurrences]

theorem repack_exact {Name : Type} (label : Name) (target : Dispatch) :
    (repack label).bindReturned Fin.elim0 Fin.elim0 (.returned (packet label target)) =
      some (packet label target) := rfl

theorem payload_once {Name : Type} (label : Name) (target : Dispatch) :
    (packet label target).occurrences = (.owner ⟨target, label⟩ : ResourceValue Dispatch Name).occurrences +
      ((repack label).uses.erase 0).bind
        (fun i => ((ResourceEnvironment.extend (Fin.elim0 : ResourceEnvironment Dispatch Name 0)
          (.owner ⟨target, label⟩)) i).occurrences) ∧
      (0 : Fin 1) ∉ (repack label).uses.erase 0 := by
  exact Continuation.Formed.payload_once (repack_formed label) Fin.elim0 Fin.elim0
    (.key target) (.owner ⟨target, label⟩) (packet label target) (repack_exact label target)

/-- Success-binding projection only; the original result distinguishes outer failure and divergence. -/
def bindingOutcome {Name : Type} (label : Name) : Result Dispatch → Outcome Dispatch Name
  | .ok target => .returned (packet label target)
  | .fail _ => .nonreturning
  | .div => .nonreturning

theorem outer_failure_skips_binding {Name : Type} (label : Name) (error : Error) :
    (repack label).bindReturned Fin.elim0 Fin.elim0 (bindingOutcome label (.fail error)) = none := rfl

theorem outer_divergence_skips_binding {Name : Type} (label : Name) :
    (repack label).bindReturned Fin.elim0 Fin.elim0 (bindingOutcome label .div) = none := rfl

variable [PublicOperations] [ProgramOperations] [NavierReleaseCallerSource.Operations]
variable {C : Type} (cancel : core.ops.function.FnMut C Unit Bool) (policy : InventoryPolicy)

theorem dispatch_binding {Name : Type} (label : Name) (instructions : program.Program)
    (cancelled : C) (source : Owner) (target : Dispatch)
    (actual : OwnedRelease.dispatch cancel instructions source policy cancelled = ok target) :
    bindingOutcome label (OwnedRelease.dispatch cancel instructions source policy cancelled) =
      .returned (packet label target) ∧
      (formation label target).evaluate Fin.elim0 (fun _ => .owner ⟨target, label⟩) =
        some (packet label target) ∧
      (repack label).bindReturned Fin.elim0 Fin.elim0
        (bindingOutcome label (OwnedRelease.dispatch cancel instructions source policy cancelled)) =
        some (packet label target) ∧ erase (packet label target) = some target := by
  rw [actual]
  exact ⟨rfl, (formation_return label target).1, repack_exact label target, packet_erases label target⟩

/-- Actual dispatch equations retain each ordinary stop, returned owner and ordered history. -/
theorem returned_history {Name : Type} (label : Name) (instructions : program.Program)
    (cancelled : C) (source : Owner) (target : Dispatch)
    (actual : OwnedRelease.dispatch cancel instructions source policy cancelled = ok target) :
    ∃ result, ∃ sender : program.Owner,
      program.Program.execute cancel instructions source.control.simulation policy
        source.control.checks source.control.fuel cancelled =
        ok (result, sender.simulation, sender.checks, sender.fuel) ∧
      ∃ history : ReleaseHistory.History cancel policy (OwnedRelease.project source) (OwnedRelease.project target.owner),
        history.events = OwnedRelease.events result target.execution ∧
        bindingOutcome label (OwnedRelease.dispatch cancel instructions source policy cancelled) =
          .returned (packet label target) ∧
        (formation label target).Formed Fin.elim0 (fun _ => ownerCode label target) (code label) ∧
        (formation label target).evaluate Fin.elim0 (fun _ => .owner ⟨target, label⟩) =
          some (packet label target) ∧
        (repack label).bindReturned Fin.elim0 Fin.elim0
          (bindingOutcome label (OwnedRelease.dispatch cancel instructions source policy cancelled)) =
          some (packet label target) ∧
        (code label).Matches Fin.elim0 (packet label target) ∧
        erase (packet label target) = some target ∧
        (packet label target).occurrences = {⟨target, label⟩} ∧ (packet label target).Unique := by
  obtain ⟨result, sender, called, history, events⟩ :=
    OwnedRelease.returned_history cancel policy instructions cancelled source target actual
  obtain ⟨bound, formed, repacked, erased⟩ := dispatch_binding cancel policy label instructions cancelled source target actual
  exact ⟨result, sender, called, history, events, bound, formation_formed label target, formed, repacked,
    packet_matches label target, erased, packet_inventory label target⟩

theorem append_history {Name : Type} (label : Name) {start : ReleaseHistory.Owner} (source : Owner)
    (prior : ReleaseHistory.History cancel policy start (OwnedRelease.project source))
    (instructions : program.Program) (cancelled : C) (target : Dispatch)
    (actual : OwnedRelease.dispatch cancel instructions source policy cancelled = ok target) :
    ∃ result, ∃ sender : program.Owner,
      program.Program.execute cancel instructions source.control.simulation policy
        source.control.checks source.control.fuel cancelled =
        ok (result, sender.simulation, sender.checks, sender.fuel) ∧
      ∃ history : ReleaseHistory.History cancel policy start (OwnedRelease.project target.owner),
        history.events = prior.events ++ OwnedRelease.events result target.execution ∧
        (ReleaseHistory.system cancel policy).Path
          (prior.events ++ OwnedRelease.events result target.execution) start (OwnedRelease.project target.owner) ∧
        bindingOutcome label (OwnedRelease.dispatch cancel instructions source policy cancelled) =
          .returned (packet label target) ∧
        (repack label).bindReturned Fin.elim0 Fin.elim0
          (bindingOutcome label (OwnedRelease.dispatch cancel instructions source policy cancelled)) =
          some (packet label target) ∧ erase (packet label target) = some target := by
  obtain ⟨result, sender, called, history, events, path⟩ :=
    OwnedRelease.append_history cancel policy source prior instructions cancelled target actual
  obtain ⟨bound, _, repacked, erased⟩ := dispatch_binding cancel policy label instructions cancelled source target actual
  exact ⟨result, sender, called, history, events, path, bound, repacked, erased⟩

end Navier.Verification.ReleasePacket

/-- info: 'Navier.Verification.ReleasePacket.formation_formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.formation_formed

/-- info: 'Navier.Verification.ReleasePacket.formation_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.formation_return

/-- info: 'Navier.Verification.ReleasePacket.packet_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.packet_matches

/-- info: 'Navier.Verification.ReleasePacket.packet_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.packet_inventory

/-- info: 'Navier.Verification.ReleasePacket.association_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.association_iff

/-- info: 'Navier.Verification.ReleasePacket.wrong_owner_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.wrong_owner_rejected

/-- info: 'Navier.Verification.ReleasePacket.wrong_result_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.wrong_result_rejected

/-- info: 'Navier.Verification.ReleasePacket.wrong_name_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.wrong_name_rejected

/-- info: 'Navier.Verification.ReleasePacket.equal_field_different_credit_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.equal_field_different_credit_rejected

/-- info: 'Navier.Verification.ReleasePacket.changed_receipt_state_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.changed_receipt_state_rejected

/-- info: 'Navier.Verification.ReleasePacket.packet_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.packet_erases

/-- info: 'Navier.Verification.ReleasePacket.matches_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.matches_canonical

/-- info: 'Navier.Verification.ReleasePacket.matching_erasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.matching_erasure

/-- info: 'Navier.Verification.ReleasePacket.duplicate_owner_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.duplicate_owner_rejected

/-- info: 'Navier.Verification.ReleasePacket.observation_cannot_mint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.observation_cannot_mint

/-- info: 'Navier.Verification.ReleasePacket.repack_formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.repack_formed

/-- info: 'Navier.Verification.ReleasePacket.actual_return_substitutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.actual_return_substitutes

/-- info: 'Navier.Verification.ReleasePacket.repack_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.repack_exact

/-- info: 'Navier.Verification.ReleasePacket.payload_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.payload_once

/-- info: 'Navier.Verification.ReleasePacket.outer_failure_skips_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.outer_failure_skips_binding

/-- info: 'Navier.Verification.ReleasePacket.outer_divergence_skips_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.outer_divergence_skips_binding

/-- info: 'Navier.Verification.ReleasePacket.dispatch_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.dispatch_binding

/-- info: 'Navier.Verification.ReleasePacket.returned_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.returned_history

/-- info: 'Navier.Verification.ReleasePacket.append_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleasePacket.append_history
