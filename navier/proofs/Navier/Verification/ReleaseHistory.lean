import Navier.Release.PublicCaller
import Navier.Verification.NativePassage

/-! Release and checked execution compose only at their actual returned owners. -/

namespace Navier.Verification.ReleaseHistory

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open Navier.SourceProofs

variable [PublicTypes] [NavierReleaseCallerSource.Operations]

abbrev Pending := NavierAuditedSource.hybrid.audit.PreparedAuditedRelease
abbrev AuditError := NavierAuditedSource.hybrid.audit.AuditedReleaseError
abbrev Audit := NavierAuditedSource.hybrid.audit.ReleaseAudit
abbrev Receipt := State × Acceptance × Audit

/-- Audit credit travels alongside the complete program owner. -/
structure Owner where
  control : program.Owner
  audit : PublicRelease.Budget

abbrev acquire := NavierReleaseCallerSource.hybrid.audit.Simulation.prepare_release_audited
abbrev commit := NavierAuditedSource.hybrid.audit.PreparedAuditedRelease.commit

inductive Event where
  | released (receipt : Receipt)
  | cancelled (audit : Audit)
  | refused (error : AuditError)
  | executed (result : core.result.Result (program.Execution Unit) alloc.collections.TryReserveError)

variable [PublicOperations] [ProgramOperations]

/-- Every constructor retains source equations, including ordinary refusals. -/
inductive Call (cancel : core.ops.function.FnMut C Unit Bool) (policy : InventoryPolicy) :
    Owner → Event → Owner → Type where
  | released (source : Owner) (pending installed : Pending)
      (back : PublicRelease.Audited → Simulation) (next : PublicRelease.Budget) (receipt : Receipt)
      (prepared : acquire source.control.simulation source.audit = ok (.Ok pending, back, next))
      (committed : commit pending = ok (receipt, installed)) :
      Call cancel policy source (.released receipt)
        ⟨{ source.control with simulation := back (.Ok installed) }, next⟩
  | cancelled (source : Owner) (pending : Pending)
      (back : PublicRelease.Audited → Simulation) (next : PublicRelease.Budget)
      (prepared : acquire source.control.simulation source.audit = ok (.Ok pending, back, next)) :
      Call cancel policy source (.cancelled pending.audit)
        ⟨{ source.control with simulation := back (.Ok pending) }, next⟩
  | refused (source : Owner) (error : AuditError)
      (back : PublicRelease.Audited → Simulation) (next : PublicRelease.Budget)
      (returned : acquire source.control.simulation source.audit = ok (.Err error, back, next)) :
      Call cancel policy source (.refused error)
        ⟨{ source.control with simulation := back (.Err error) }, next⟩
  /-- Audit framing belongs to this protocol; native capture isolation is not established here. -/
  | executed (source : Owner) (instructions : program.Program) (cancelled : C)
      (result : core.result.Result (program.Execution Unit) alloc.collections.TryReserveError)
      (returned : program.Owner)
      (actual : program.Program.execute cancel instructions source.control.simulation policy
        source.control.checks source.control.fuel cancelled =
        ok (result, returned.simulation, returned.checks, returned.fuel)) :
      Call cancel policy source (.executed result) ⟨returned, source.audit⟩

variable {cancel : core.ops.function.FnMut C Unit Bool} {policy : InventoryPolicy}

inductive History (cancel : core.ops.function.FnMut C Unit Bool) (policy : InventoryPolicy) :
    Owner → Owner → Type where
  | nil (source : Owner) : History cancel policy source source
  | cons {source middle target : Owner} {event : Event} (first : Call cancel policy source event middle)
      (rest : History cancel policy middle target) : History cancel policy source target

def History.events {source target : Owner} : History cancel policy source target → List Event
  | .nil _ => []
  | .cons (event := event) _ rest => event :: rest.events

def History.append {source middle target : Owner}
    (first : History cancel policy source middle) (second : History cancel policy middle target) :
    History cancel policy source target :=
  match first with
  | .nil _ => second
  | .cons step rest => .cons step (rest.append second)

theorem History.append_events {source middle target : Owner}
    (first : History cancel policy source middle) (second : History cancel policy middle target) :
    (first.append second).events = first.events ++ second.events := by
  induction first with
  | nil => rfl
  | cons step rest ih => simp only [append, events, ih, List.cons_append]

theorem History.append_assoc {source first second target : Owner}
    (left : History cancel policy source first) (middle : History cancel policy first second)
    (right : History cancel policy second target) :
    (left.append middle).append right = left.append (middle.append right) := by
  induction left with
  | nil => rfl
  | cons step rest ih => simp only [append, ih]

/-- A cut retains the entire owner, including credit spent by a refused call. -/
def History.split {source target : Owner} (history : History cancel policy source target) (count : Nat) :
    Σ middle, History cancel policy source middle × History cancel policy middle target :=
  match count, history with
  | 0, history => ⟨source, .nil source, history⟩
  | _ + 1, .nil source => ⟨source, .nil source, .nil source⟩
  | count + 1, .cons first rest =>
    let cut := rest.split count
    ⟨cut.1, .cons first cut.2.1, cut.2.2⟩

theorem History.split_join {source target : Owner} (history : History cancel policy source target)
    (count : Nat) : (history.split count).2.1.append (history.split count).2.2 = history := by
  induction history generalizing count with
  | nil => cases count <;> rfl
  | cons first rest ih =>
    cases count with
    | zero => rfl
    | succ count => simp only [split, append, ih]

/-- Face evidence names the installed field, rather than an unattached candidate. -/
def Faces (source target : Simulation) (report : Audit) : Prop :=
  ∃ (particle : Particle) (words : NavierAuditedSource.reference.release.audit.Words)
    (valid : ReleaseAudit.InputAdmitted words),
    source.state.particle = some particle ∧
    words = AuditedRelease.inputWords (alloc.vec.Vec.deref source.state.dissolved)
      (alloc.vec.Vec.deref target.state.dissolved) source.model.length particle ∧
    NavierAuditedSource.hybrid.audit.ReleaseAudit.words report = ok words ∧
    AuditedRelease.FaceEvidence report words valid

theorem Call.release_evidence {source target : Owner} {receipt : Receipt}
    (call : Call cancel policy source (.released receipt) target) :
    receipt.1 = source.control.simulation.state ∧
    target.audit.remaining.val + 1 = source.audit.remaining.val ∧
    target.control.simulation.gate.state.remaining.val + 1 = source.control.simulation.gate.state.remaining.val ∧
    target.control.checks = source.control.checks ∧ target.control.fuel = source.control.fuel ∧
    target.control.simulation.budget = source.control.simulation.budget ∧
    target.control.simulation.model = source.control.simulation.model ∧
    Faces source.control.simulation target.control.simulation receipt.2.2 := by
  cases call with
  | released pending installed back next receipt prepared committed =>
    obtain ⟨remaining, firingDebit, auditDebit, actualCommit, restored⟩ :=
      PublicRelease.commit_returns_owner _ _ _ _ _ prepared
    have same := Result.ok.inj (committed.symm.trans actualCommit)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    obtain ⟨particle, words, valid, present, bound, read, faces⟩ := PublicRelease.face_evidence _ _ _ _ _ prepared
    refine ⟨rfl, auditDebit, ?_, rfl, rfl, ?_, ?_, particle, words, valid, present, ?_, read, faces⟩
    · change (back (.Ok (AuditedRelease.installedAudit pending remaining))).gate.state.remaining.val + 1 = _
      rw [restored]
      exact firingDebit
    · rw [restored]
    · rw [restored]
    · simpa only [restored] using bound

theorem Call.cancellation_evidence {source target : Owner} {report : Audit}
    (call : Call cancel policy source (.cancelled report) target) :
    ∃ scratch, target.control.simulation =
      { source.control.simulation with gate := { source.control.simulation.gate with state :=
        { source.control.simulation.gate.state with candidate := scratch } } } ∧
      target.audit.remaining.val + 1 = source.audit.remaining.val ∧
      target.control.checks = source.control.checks ∧ target.control.fuel = source.control.fuel := by
  cases call with
  | cancelled pending back next prepared =>
    obtain ⟨scratch, restored, debit⟩ := PublicRelease.cancellation_returns_owner _ _ _ _ _ prepared
    exact ⟨scratch, restored, debit, rfl, rfl⟩

theorem Call.refusal_budget {source target : Owner} {error : AuditError}
    (call : Call cancel policy source (.refused error) target) :
    target.audit = source.audit ∨ target.audit.remaining.val + 1 = source.audit.remaining.val := by
  cases call with
  | refused error back next actual =>
    obtain ⟨refusal⟩ := PublicRelease.refusal_returned _ _ _ _ _ actual
    cases refusal with
    | preparation cause prepareBack prepared => exact .inl rfl
    | audited prepared prepareBack error auditBack next prepared_call audit_call =>
      have result := PublicRelease.audit_refusal_returns_owner _ _ _ _ _ _ _ prepared_call audit_call
      rcases result.2.2 with ⟨_, same, _⟩ | spent
      · exact .inl same
      · exact .inr spent

def Call.auditCost {source target : Owner} {event : Event}
    (_call : Call cancel policy source event target) : Nat :=
  source.audit.remaining.val - target.audit.remaining.val

theorem Call.audit_accounting {source target : Owner} {event : Event}
    (call : Call cancel policy source event target) :
    target.audit.remaining.val + call.auditCost = source.audit.remaining.val ∧ call.auditCost ≤ 1 := by
  have alternatives : target.audit.remaining.val = source.audit.remaining.val ∨
      target.audit.remaining.val + 1 = source.audit.remaining.val := by
    cases event with
    | released receipt => exact .inr call.release_evidence.2.1
    | cancelled report => obtain ⟨_, _, debit, _⟩ := call.cancellation_evidence; exact .inr debit
    | refused error =>
      rcases call.refusal_budget with same | debit
      · exact .inl (congrArg (fun credit : PublicRelease.Budget => credit.remaining.val) same)
      · exact .inr debit
    | executed result => cases call; exact .inl rfl
  unfold auditCost
  omega

def History.auditCost {source target : Owner} : History cancel policy source target → Nat
  | .nil _ => 0
  | .cons call rest => call.auditCost + rest.auditCost

theorem History.audit_accounting {source target : Owner} (history : History cancel policy source target) :
    target.audit.remaining.val + history.auditCost = source.audit.remaining.val ∧
      history.auditCost ≤ history.events.length := by
  induction history with
  | nil => simp only [auditCost, events, List.length_nil, Nat.add_zero, Nat.le_refl, and_self]
  | cons call rest ih =>
    have charge := call.audit_accounting
    simp only [auditCost, events, List.length_cons]
    omega

theorem History.audit_bounded {source target : Owner} (history : History cancel policy source target) :
    history.auditCost ≤ source.audit.remaining.val := by
  have := history.audit_accounting
  omega

/-- Public program evidence retains selected instructions and refused work. -/
theorem Call.checked_history {source target : Owner} {execution : program.Execution Unit}
    {admitted : Policy.AdmittedPolicy}
    (call : Call cancel admitted.val source (.executed (.Ok execution)) target) :
    target.audit = source.audit ∧
    target.control.fuel.remaining.val + execution.steps.val.length + Program.refusalCost execution.termination =
      source.control.fuel.remaining.val ∧
    ∃ (instructions : program.Program) (cancelled : C),
      program.Program.execute cancel instructions source.control.simulation admitted.val source.control.checks
        source.control.fuel cancelled = ok (.Ok execution, target.control.simulation, target.control.checks, target.control.fuel) ∧
      ∃ checked : CheckedHistory.Execution PublicExecution.Preflight PublicExecution.Build
          source.control.simulation.model.cells admitted
          (PublicReturn.project (source.control.simulation, source.control.checks))
          (PublicReturn.project (target.control.simulation, target.control.checks)),
        execution.steps.val.map program.Step.receipt = checked.values.map Prod.snd ∧
        ProgramHistory.stoppedError checked = ProgramHistory.refusal execution.termination ∧
        Nonempty (ProgramHistory.Aligned instructions.instructions source.control.simulation.model.cells admitted
          (Program.initial instructions source.control.simulation source.control.checks source.control.fuel cancelled)
          (target.control.simulation, target.control.checks, target.control.fuel.remaining,
            execution.steps, execution.termination) checked) := by
  cases call with
  | executed instructions cancelled result returned actual =>
    exact ⟨rfl, (Program.execute_accounting _ _ _ _ actual).1, instructions, cancelled, actual,
      ProgramHistory.execute_history _ _ _ _ _ _ _ _ _ actual⟩

def Event.fuelCost : Event → Nat
  | .executed (.Ok execution) => execution.steps.val.length + Program.refusalCost execution.termination
  | _ => 0

theorem Call.fuel_accounting {source target : Owner} {event : Event}
    (call : Call cancel policy source event target) :
    target.control.fuel.remaining.val + event.fuelCost = source.control.fuel.remaining.val := by
  cases call with
  | released => rfl
  | cancelled => rfl
  | refused => rfl
  | executed instructions cancelled result returned actual =>
    cases result with
    | Ok execution =>
      simpa only [Event.fuelCost, Nat.add_assoc] using (Program.execute_accounting _ _ _ _ actual).1
    | Err error =>
      rcases Program.execute_returned _ actual with ⟨cause, _, same⟩ | ⟨_, value, _, same⟩
      · exact congrArg (fun value : Program.ExecutionReturn => value.2.2.2.remaining.val) same
      · cases same

def History.fuelCost {source target : Owner} : History cancel policy source target → Nat
  | .nil _ => 0
  | .cons (event := event) _ rest => event.fuelCost + rest.fuelCost

theorem History.fuel_accounting {source target : Owner} (history : History cancel policy source target) :
    target.control.fuel.remaining.val + history.fuelCost = source.control.fuel.remaining.val := by
  induction history with
  | nil => rfl
  | cons call rest ih =>
    have debit := call.fuel_accounting
    simp only [fuelCost]
    omega

theorem History.spent_audit_not_restored {source target : Owner} (history : History cancel policy source target)
    (spent : 0 < history.auditCost) : target.audit ≠ source.audit := by
  have debit := history.audit_accounting.1
  intro same
  rw [same] at debit
  omega

/-- The same transition foundation used by Minerva's scoped passage calculus. -/
def system (cancel : core.ops.function.FnMut C Unit Bool) (policy : InventoryPolicy) :
    MinervaOrder.Spine.LTS Owner Event := ⟨fun source event target => Nonempty (Call cancel policy source event target)⟩

theorem History.path {source target : Owner} (history : History cancel policy source target) :
    (system cancel policy).Path history.events source target := by
  induction history with
  | nil => exact .nil _
  | cons call rest ih => exact .cons ⟨call⟩ ih

theorem path_history {source target : Owner} {events : List Event}
    (path : (system cancel policy).Path events source target) :
    ∃ history : History cancel policy source target, history.events = events := by
  induction path with
  | nil source => exact ⟨.nil source, rfl⟩
  | cons transition rest ih =>
    obtain ⟨call⟩ := transition
    obtain ⟨history, same⟩ := ih
    exact ⟨.cons call history, by simp only [History.events, same]⟩

/-- Outer failure or divergence supplies no ordinary release link or invented owner. -/
theorem Call.release_requires_return {source target : Owner} {event : Event}
    (call : Call cancel policy source event target)
    (release : ∀ result, event ≠ .executed result) :
    ∃ result back next, acquire source.control.simulation source.audit = ok (result, back, next) := by
  cases call with
  | released _ _ _ _ _ actual _ => exact ⟨_, _, _, actual⟩
  | cancelled _ _ _ actual => exact ⟨_, _, _, actual⟩
  | refused _ _ _ actual => exact ⟨_, _, _, actual⟩
  | executed _ _ result _ _ => exact False.elim (release result rfl)

/-- Completion hands off the exact owner reached after the release history. -/
theorem History.completed_passage {source start : Owner}
    (prior : History cancel policy source start)
    (receiver : core.ops.function.FnOnce D (program.Owner × Slice program.Step) (R × program.Owner))
    (receive : D) (instructions : program.Program) (cancelled : C)
    (steps : alloc.vec.Vec program.Step) (value : R) (returned : program.Owner)
    (actual : program.Program.execute_then cancel receiver instructions start.control policy cancelled receive =
      ok ⟨.Ok ⟨steps, .Completed value⟩, returned⟩) :
    ∃ middle : program.Owner,
      (∃ history : History cancel policy source ⟨middle, start.audit⟩,
        history.events = prior.events ++ [.executed (.Ok ⟨steps, .Completed ()⟩)]) ∧
      program.Program.execute cancel instructions start.control.simulation policy start.control.checks
        start.control.fuel cancelled = ok (.Ok ⟨steps, .Completed ()⟩, middle.simulation, middle.checks, middle.fuel) ∧
      receiver.call_once receive (middle, alloc.vec.Vec.deref steps) = ok (value, returned) ∧
      middle.fuel.remaining.val + steps.val.length = start.control.fuel.remaining.val ∧
      (NativePassage.passage cancel receiver receive instructions.instructions policy).Path
        (((steps.val.map ProgramPassage.Event.committed ++ [ProgramPassage.Event.stopped (.Completed ())]).map
          Minerva.Process.Passage.Label.upstream) ++ [.handoff, .downstream (value, returned)])
        (.upstream (.running (Program.initial instructions start.control.simulation start.control.checks start.control.fuel cancelled)))
        (.downstream (.returned (middle.simulation, middle.checks, middle.fuel.remaining, steps, .Completed ()))
          (middle.simulation, middle.checks, middle.fuel.remaining, steps, .Completed ())
          (.returned value returned)) := by
  obtain ⟨middle, executed, called, trace⟩ :=
    NativePassage.public_dispatch_trace cancel receiver receive policy instructions start.control cancelled steps value returned actual
  refine ⟨middle, ⟨prior.append (.cons (.executed start instructions cancelled _ middle executed) (.nil _)),
    by simp only [History.append_events, events]⟩, executed, called, ?_, trace⟩
  simpa only [Program.refusalCost, Nat.add_zero] using (Program.execute_accounting _ _ _ _ executed).1

/-- A stopped sender extends the history but remains terminal before handoff. -/
theorem History.stopped_passage {source start : Owner}
    (prior : History cancel policy source start)
    (receiver : core.ops.function.FnOnce D (program.Owner × Slice program.Step) (R × program.Owner))
    (receive : D) (instructions : program.Program) (cancelled : C)
    (steps : alloc.vec.Vec program.Step) (reason : NativePassage.Stop) (returned : program.Owner)
    (actual : program.Program.execute_then cancel receiver instructions start.control policy cancelled receive =
      ok ⟨.Ok ⟨steps, reason.termination⟩, returned⟩) :
    (∃ history : History cancel policy source ⟨returned, start.audit⟩,
      history.events = prior.events ++ [.executed (.Ok ⟨steps, reason.termination⟩)]) ∧
      returned.fuel.remaining.val + steps.val.length + Program.refusalCost reason.termination =
        start.control.fuel.remaining.val ∧
      (NativePassage.passage cancel receiver receive instructions.instructions policy).Path
        ((steps.val.map ProgramPassage.Event.committed ++ [ProgramPassage.Event.stopped reason.termination]).map
          Minerva.Process.Passage.Label.upstream)
        (.upstream (.running (Program.initial instructions start.control.simulation start.control.checks start.control.fuel cancelled)))
        (.upstream (.returned (returned.simulation, returned.checks, returned.fuel.remaining, steps, reason.termination))) ∧
      (NativePassage.passage cancel receiver receive instructions.instructions policy).Terminal
        (.upstream (.returned (returned.simulation, returned.checks, returned.fuel.remaining, steps, reason.termination))) := by
  obtain ⟨_, executed, trace, terminal⟩ :=
    NativePassage.public_stopped_trace cancel receiver receive policy instructions start.control cancelled steps reason returned actual
  exact ⟨⟨prior.append (.cons (.executed start instructions cancelled _ returned executed) (.nil _)),
    by simp only [History.append_events, events]⟩,
    (Program.execute_accounting _ _ _ _ executed).1, trace, terminal⟩

/-- Reservation refusal records the attempt without changing any owner resource. -/
theorem History.allocation_refused {source start : Owner}
    (prior : History cancel policy source start)
    (receiver : core.ops.function.FnOnce D (program.Owner × Slice program.Step) (R × program.Owner))
    (receive : D) (instructions : program.Program) (cancelled : C)
    (error : alloc.collections.TryReserveError) (returned : program.Owner)
    (actual : program.Program.execute_then cancel receiver instructions start.control policy cancelled receive =
      ok ⟨.Err error, returned⟩) :
    returned = start.control ∧
      ∃ history : History cancel policy source start,
        history.events = prior.events ++ [.executed (.Err error)] ∧
        history.auditCost = prior.auditCost ∧ history.fuelCost = prior.fuelCost := by
  obtain ⟨reserved, same⟩ :=
    (NativePassage.public_allocation_iff cancel receiver receive policy instructions start.control cancelled error returned).mp actual
  subst returned
  have executed : program.Program.execute cancel instructions start.control.simulation policy start.control.checks
      start.control.fuel cancelled = ok (.Err error, start.control.simulation, start.control.checks, start.control.fuel) := by
    rw [Program.execute_source, reserved]
    rfl
  let attempt : Call cancel policy start (.executed (.Err error)) start :=
    .executed start instructions cancelled (.Err error) start.control executed
  let history := prior.append (.cons attempt (.nil start))
  refine ⟨rfl, history, by simp only [history, History.append_events, events], ?_, ?_⟩
  · have first := prior.audit_accounting.1
    have second := history.audit_accounting.1
    omega
  · have first := prior.fuel_accounting
    have second := history.fuel_accounting
    omega

end Navier.Verification.ReleaseHistory

/-- info: 'Navier.Verification.ReleaseHistory.Pending' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.Pending

/-- info: 'Navier.Verification.ReleaseHistory.AuditError' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.AuditError

/-- info: 'Navier.Verification.ReleaseHistory.Audit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.Audit

/-- info: 'Navier.Verification.ReleaseHistory.Receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.Receipt

/-- info: 'Navier.Verification.ReleaseHistory.Owner' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.Owner

/-- info: 'Navier.Verification.ReleaseHistory.acquire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.acquire

/-- info: 'Navier.Verification.ReleaseHistory.commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.commit

/-- info: 'Navier.Verification.ReleaseHistory.Event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.Event

/-- info: 'Navier.Verification.ReleaseHistory.Call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.Call

/-- info: 'Navier.Verification.ReleaseHistory.History' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.History

/-- info: 'Navier.Verification.ReleaseHistory.History.events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.History.events

/-- info: 'Navier.Verification.ReleaseHistory.History.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.History.append

/-- info: 'Navier.Verification.ReleaseHistory.History.append_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.History.append_events

/-- info: 'Navier.Verification.ReleaseHistory.History.append_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.History.append_assoc

/-- info: 'Navier.Verification.ReleaseHistory.History.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.History.split

/-- info: 'Navier.Verification.ReleaseHistory.History.split_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.History.split_join

/-- info: 'Navier.Verification.ReleaseHistory.Faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.Faces

/-- info: 'Navier.Verification.ReleaseHistory.Call.release_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.Call.release_evidence

/-- info: 'Navier.Verification.ReleaseHistory.Call.cancellation_evidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.Call.cancellation_evidence

/-- info: 'Navier.Verification.ReleaseHistory.Call.refusal_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.Call.refusal_budget

/-- info: 'Navier.Verification.ReleaseHistory.Call.auditCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.Call.auditCost

/-- info: 'Navier.Verification.ReleaseHistory.Call.audit_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.Call.audit_accounting

/-- info: 'Navier.Verification.ReleaseHistory.History.auditCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.History.auditCost

/-- info: 'Navier.Verification.ReleaseHistory.History.audit_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.History.audit_accounting

/-- info: 'Navier.Verification.ReleaseHistory.History.audit_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.History.audit_bounded

/-- info: 'Navier.Verification.ReleaseHistory.Call.checked_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.Call.checked_history

/-- info: 'Navier.Verification.ReleaseHistory.Event.fuelCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.Event.fuelCost

/-- info: 'Navier.Verification.ReleaseHistory.Call.fuel_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.Call.fuel_accounting

/-- info: 'Navier.Verification.ReleaseHistory.History.fuelCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.History.fuelCost

/-- info: 'Navier.Verification.ReleaseHistory.History.fuel_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.History.fuel_accounting

/-- info: 'Navier.Verification.ReleaseHistory.History.spent_audit_not_restored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.History.spent_audit_not_restored

/-- info: 'Navier.Verification.ReleaseHistory.system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.system

/-- info: 'Navier.Verification.ReleaseHistory.History.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.History.path

/-- info: 'Navier.Verification.ReleaseHistory.path_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.path_history

/-- info: 'Navier.Verification.ReleaseHistory.Call.release_requires_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.Call.release_requires_return

/-- info: 'Navier.Verification.ReleaseHistory.History.completed_passage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.History.completed_passage

/-- info: 'Navier.Verification.ReleaseHistory.History.stopped_passage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.History.stopped_passage

/-- info: 'Navier.Verification.ReleaseHistory.History.allocation_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReleaseHistory.History.allocation_refused
