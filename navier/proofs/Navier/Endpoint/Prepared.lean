import Navier.Endpoint.Acquisition
import Navier.Preparation

/-! The audited wrapper retains the original prepared owner and its backward continuation. -/

open Aeneas Aeneas.Std Result NavierEndpointCallerSource
open NavierEndpointCallerSource.hybrid NavierEndpointCallerSource.hybrid.endpoint
open reference.transport.periodic.audit.endpoint
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit

namespace Navier.SourceProofs.PreparedEndpoint

abbrev Prepared := PreparedDelay State Acceptance
abbrev Decision := core.result.Result PreparedAuditedDelay AuditedDelayError

def restore (source : Prepared) (returned : Decision) : Prepared :=
  match returned with
  | .Ok pending => { source with state := pending.prepared.state, remaining := pending.prepared.remaining }
  | .Err _ => source

theorem commit_shared {X Report : Type} : @PreparedDelay.commit X Report =
    @NavierSource.hybrid.PreparedDelay.commit X Report := rfl

theorem preparation_shared {X Report E Builder : Type}
    (call : core.ops.function.FnOnce Builder X (core.result.Result (X × Report) E)) :
    preparation.prepare_delay call = NavierSource.hybrid.preparation.prepare_delay call := rfl

theorem commit (pending : PreparedAuditedDelay) (available : 0 < pending.prepared.remaining.val) :
    ∃ remaining : Std.U64, remaining.val + 1 = pending.prepared.remaining.val ∧
      PreparedAuditedDelay.commit pending =
        ok ((pending.prepared.state, pending.prepared.acceptance, pending.assessment),
          { pending with prepared := { pending.prepared with state := pending.prepared.candidate, remaining } }) := by
  obtain ⟨remaining, debit, committed⟩ := commit_installs_prepared_candidate pending.prepared available
  rw [← commit_shared] at committed
  refine ⟨remaining, debit, ?_⟩
  simp only [PreparedAuditedDelay.commit, committed, bind_tc_ok]
  rfl

theorem accessors (pending : PreparedAuditedDelay) :
    PreparedAuditedDelay.candidate pending = ok pending.prepared.candidate ∧
    PreparedAuditedDelay.impl.assessment pending = ok pending.assessment := ⟨rfl, rfl⟩

variable [NavierSource.PublicTypes]

theorem refused (prepared : Prepared) (native : periodic.PeriodicTransport)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (error : periodic.endpoint.EndpointAssessmentError)
    (actual : periodic.PeriodicTransport.assess_endpoint native
      (alloc.vec.Vec.deref prepared.state.dissolved) (alloc.vec.Vec.deref prepared.candidate.dissolved)
      duration limit budget endpointBudget = ok (.Err error, next, endpointNext)) :
    endpoint.assess_prepared prepared native duration limit budget endpointBudget =
      ok (.Err (.Assessment error), fun _ => prepared, next, endpointNext) := by
  simp only [endpoint.assess_prepared, actual, bind_tc_ok]
  rfl

theorem assessed (prepared : Prepared) (native : periodic.PeriodicTransport)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (report : EndpointReport)
    (actual : periodic.PeriodicTransport.assess_endpoint native
      (alloc.vec.Vec.deref prepared.state.dissolved) (alloc.vec.Vec.deref prepared.candidate.dissolved)
      duration limit budget endpointBudget = ok (.Ok report, next, endpointNext)) :
    endpoint.assess_prepared prepared native duration limit budget endpointBudget =
      ok (.Ok ⟨prepared, report⟩, restore prepared, next, endpointNext) := by
  simp only [endpoint.assess_prepared, actual, bind_tc_ok]
  apply congrArg Result.ok
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext returned
      cases returned with
      | Err error => rfl
      | Ok pending => cases pending; rfl
    · rfl

theorem returned (prepared : Prepared) (native : periodic.PeriodicTransport)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (pending : PreparedAuditedDelay) (back : Decision → Prepared)
    (actual : endpoint.assess_prepared prepared native duration limit budget endpointBudget =
      ok (.Ok pending, back, next, endpointNext)) :
    pending.prepared = prepared ∧ back = restore prepared ∧
      periodic.PeriodicTransport.assess_endpoint native
        (alloc.vec.Vec.deref prepared.state.dissolved) (alloc.vec.Vec.deref prepared.candidate.dissolved)
        duration limit budget endpointBudget = ok (.Ok pending.assessment, next, endpointNext) := by
  cases call : periodic.PeriodicTransport.assess_endpoint native
      (alloc.vec.Vec.deref prepared.state.dissolved) (alloc.vec.Vec.deref prepared.candidate.dissolved)
      duration limit budget endpointBudget with
  | fail error => simp only [endpoint.assess_prepared, call, bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [endpoint.assess_prepared, call, bind_tc_div, reduceCtorEq] at actual
  | ok triple =>
      obtain ⟨result, after_rhs, after_endpoint⟩ := triple
      cases result with
      | Err error => rw [refused prepared native duration limit budget after_rhs endpointBudget after_endpoint error call] at actual; cases actual
      | Ok report =>
          rw [assessed prepared native duration limit budget after_rhs endpointBudget after_endpoint report call] at actual
          simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at actual
          obtain ⟨rfl, rfl, rfl, rfl⟩ := actual
          exact ⟨rfl, rfl, rfl⟩

end Navier.SourceProofs.PreparedEndpoint

/-- info: 'Navier.SourceProofs.PreparedEndpoint.restore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PreparedEndpoint.restore
/-- info: 'Navier.SourceProofs.PreparedEndpoint.commit_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PreparedEndpoint.commit_shared
/-- info: 'Navier.SourceProofs.PreparedEndpoint.preparation_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PreparedEndpoint.preparation_shared
/-- info: 'Navier.SourceProofs.PreparedEndpoint.commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PreparedEndpoint.commit
/-- info: 'Navier.SourceProofs.PreparedEndpoint.accessors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PreparedEndpoint.accessors
/-- info: 'Navier.SourceProofs.PreparedEndpoint.refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PreparedEndpoint.refused
/-- info: 'Navier.SourceProofs.PreparedEndpoint.assessed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PreparedEndpoint.assessed
/-- info: 'Navier.SourceProofs.PreparedEndpoint.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PreparedEndpoint.returned
