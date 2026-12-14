import Navier.Endpoint.PublicCaller

/-! The committed caller returns the report for its installed owner, including inconclusive bounds. -/

open Aeneas Aeneas.Std Result NavierEndpointCallerSource
open NavierEndpointCallerSource.hybrid NavierEndpointCallerSource.hybrid.endpoint
open reference.transport.periodic.audit.endpoint
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open Navier.SourceProofs.PreparedEndpoint (Decision)

namespace Navier.SourceProofs.CommittedEndpoint

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

abbrev Receipt := State × Acceptance × EndpointReport

def resume (pending installed : PreparedAuditedDelay) : PreparedAuditedDelay :=
  { pending with prepared := { pending.prepared with
      state := installed.prepared.state, remaining := installed.prepared.remaining } }

structure Execution (source : Simulation) (target : F64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (receipt : Receipt) (owner : Simulation) where
  pending : PreparedAuditedDelay
  installed : PreparedAuditedDelay
  back : Decision → Simulation
  prepared : Simulation.prepare_until_audited source target limit budget endpointBudget =
    ok (.Ok pending, back, next, endpointNext)
  committed : PreparedAuditedDelay.commit pending = ok (receipt, installed)
  resumed : owner = back (.Ok (resume pending installed))

theorem returned (source : Simulation) (target : F64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (receipt : Receipt) (owner : Simulation)
    (actual : Simulation.advance_until_audited source target limit budget endpointBudget =
      ok (.Ok receipt, owner, next, endpointNext)) :
    Nonempty (Execution source target limit budget next endpointBudget endpointNext receipt owner) := by
  unfold Simulation.advance_until_audited at actual
  cases prepared : Simulation.prepare_until_audited source target limit budget endpointBudget with
  | fail error => simp! only [prepared, bind_tc_fail, reduceCtorEq] at actual
  | div => simp! only [prepared, bind_tc_div, reduceCtorEq] at actual
  | ok tuple =>
      obtain ⟨result, back, after_rhs, after_endpoint⟩ := tuple
      cases result with
      | Err error => simp! only [prepared, bind_tc_ok, reduceCtorEq, Result.ok.injEq, Prod.mk.injEq, false_and] at actual
      | Ok pending =>
          simp! only [prepared, bind_tc_ok] at actual
          cases committed : PreparedAuditedDelay.commit pending with
          | fail error => simp! only [committed, bind_tc_fail, reduceCtorEq] at actual
          | div => simp! only [committed, bind_tc_div, reduceCtorEq] at actual
          | ok pair =>
              obtain ⟨value, installed⟩ := pair
              simp! only [committed, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at actual
              obtain ⟨rfl, owner_eq, rfl, rfl⟩ := actual
              exact ⟨⟨pending, installed, back, prepared, committed, owner_eq.symm⟩⟩

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
theorem commit_resume (pending installed : PreparedAuditedDelay) (receipt : Receipt)
    (actual : PreparedAuditedDelay.commit pending = ok (receipt, installed)) :
    resume pending installed = installed := by
  unfold PreparedAuditedDelay.commit PreparedDelay.commit core.mem.replace at actual
  cases debit : pending.prepared.remaining - 1#u64 with
  | fail error => simp! only [debit, bind_tc_fail, reduceCtorEq] at actual
  | div => simp! only [debit, bind_tc_div, reduceCtorEq] at actual
  | ok remaining =>
      simp! only [debit, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at actual
      obtain ⟨rfl, rfl⟩ := actual
      rfl

theorem Execution.owner {source : Simulation} {target : F64} {limit : EndpointLimit}
    {budget next : reference.rhs.AuditBudget} {endpointBudget endpointNext : EndpointBudget}
    {receipt : Receipt} {owner : Simulation}
    (run : Execution source target limit budget next endpointBudget endpointNext receipt owner) :
    ∃ work remaining : Std.U64,
      work.val + 1 = source.budget.attempts.val ∧ remaining.val + 1 = source.budget.accepted.val ∧
      receipt = (source.state, run.pending.prepared.acceptance, run.pending.assessment) ∧
      owner = { source with state := run.pending.prepared.candidate, budget := ⟨work, remaining⟩ } := by
  obtain ⟨work, remaining, attempted, accepted, installed, committed, _, restored⟩ :=
    PublicEndpoint.commit source target limit budget next endpointBudget endpointNext run.pending run.back run.prepared
  have same := Result.ok.inj (run.committed.symm.trans committed)
  obtain ⟨receipt_eq, installed_eq⟩ := Prod.mk.inj same
  refine ⟨work, remaining, attempted, accepted, receipt_eq, ?_⟩
  exact run.resumed.trans ((congrArg (fun value => run.back (.Ok value))
    ((commit_resume run.pending run.installed receipt run.committed).trans installed_eq)).trans restored)

theorem bound_error (source : Simulation) (target : F64) (limitWord : Std.U64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (receipt : Receipt) (owner : Simulation)
    (admitted_limit : NavierArithmeticSource.reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit.from_bits
      limitWord = ok (.Ok limit))
    (actual : Simulation.advance_until_audited source target limit budget endpointBudget =
      ok (.Ok receipt, owner, next, endpointNext)) :
    receipt.1 = source.state ∧
    ∃ work remaining : Std.U64,
      work.val + 1 = source.budget.attempts.val ∧ remaining.val + 1 = source.budget.accepted.val ∧
      owner = { source with state := owner.state, budget := ⟨work, remaining⟩ } ∧
      ∃ span : hybrid.interval.DelayInterval,
        delay.DelayBuilder.build ⟨source.model, source.initial_inventory, source.tolerance, span⟩ source.state =
          ok (.Ok (owner.state, receipt.2.1)) ∧
        ∃ words : NavierArithmeticSource.reference.rhs.Words,
          ∃ admitted : RhsAudit.InputAdmitted words,
            Navier.Endpoint.Operator.Matches source.model (RhsAudit.inputRing words admitted) ∧
            words.source = Adapter.words (alloc.vec.Vec.deref source.state.dissolved) ∧
            words.right_rate = source.model.right_rate.bits ∧ words.left_rate = source.model.left_rate.bits ∧
            NavierArithmeticSource.reference.transport.periodic.audit.Audit.words receipt.2.2.audit = ok words ∧
            receipt.2.2.duration.bits = span.duration.bits ∧ receipt.2.2.limit.bits = limitWord ∧
            NavierArithmeticSource.reference.transport.periodic.audit.endpoint.EndpointReport.impl.candidate receipt.2.2 =
              ok (Adapter.words (alloc.vec.Vec.deref owner.state.dissolved)) ∧
            next.remaining.val + 2 = budget.remaining.val ∧ endpointNext.remaining.val + 1 = endpointBudget.remaining.val ∧
            Navier.Endpoint.distance
              (RhsAudit.storedField (Adapter.words (alloc.vec.Vec.deref owner.state.dissolved)) words.source.val.length)
              ((RhsAudit.inputRing words admitted).endpoint (Arithmetic.AffineTime.elapsed receipt.2.2.duration)
                (RhsAudit.storedField words.source words.source.val.length)) ≤
                  (Arithmetic.OwnedEndpoint.radius receipt.2.2 : ℝ) := by
  obtain ⟨run⟩ := returned source target limit budget next endpointBudget endpointNext receipt owner actual
  obtain ⟨work, remaining, attempted, accepted, receipt_eq, owner_eq⟩ := run.owner
  obtain ⟨span, built, evidence⟩ := PublicEndpoint.bound_error source target limitWord limit budget next
    endpointBudget endpointNext run.pending run.back admitted_limit run.prepared
  refine ⟨congrArg Prod.fst receipt_eq, work, remaining, attempted, accepted, ?_, span, ?_, ?_⟩
  · simp only [owner_eq]
  · simpa only [owner_eq, receipt_eq] using built
  · simpa only [owner_eq, receipt_eq] using evidence

theorem shape (source : Simulation) (target : F64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (receipt : Receipt) (owner : Simulation)
    (actual : Simulation.advance_until_audited source target limit budget endpointBudget =
      ok (.Ok receipt, owner, next, endpointNext)) :
    source.state.dissolved.val.length = source.model.cells.val ∧
      owner.state.dissolved.val.length = source.model.cells.val := by
  obtain ⟨committed⟩ := returned source target limit budget next endpointBudget endpointNext receipt owner actual
  obtain ⟨_, _, _, _, _, installed⟩ := committed.owner
  obtain ⟨run⟩ := PublicEndpoint.returned source target limit budget next endpointBudget endpointNext
    committed.pending committed.back committed.prepared
  obtain ⟨_, _, _, state, _, _, _⟩ := PublicEndpoint.prepared_returned source run.interval run.prepared run.prepareBack run.prepared_call
  obtain ⟨pending, _, audited⟩ := PreparedEndpoint.returned run.prepared source.model run.duration limit
    budget next endpointBudget endpointNext committed.pending run.auditBack run.audited_call
  obtain ⟨acquired⟩ := EndpointAcquisition.returned source.model
    (alloc.vec.Vec.deref run.prepared.state.dissolved)
    (alloc.vec.Vec.deref committed.pending.prepared.candidate.dissolved)
    run.duration limit budget next endpointBudget endpointNext committed.pending.assessment
    (by simpa only [pending] using audited)
  constructor
  · simpa only [state, alloc.vec.Vec.deref] using acquired.source_length
  · simpa only [installed, alloc.vec.Vec.deref] using acquired.candidate_length

theorem refused (source : Simulation) (target : F64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (error : AuditedDelayError) (back : Decision → Simulation)
    (actual : Simulation.prepare_until_audited source target limit budget endpointBudget =
      ok (.Err error, back, next, endpointNext)) :
    Simulation.advance_until_audited source target limit budget endpointBudget =
      ok (.Err error, back (.Err error), next, endpointNext) := by
  simp! only [Simulation.advance_until_audited, actual, bind_tc_ok]

end Navier.SourceProofs.CommittedEndpoint

/-- info: 'Navier.SourceProofs.CommittedEndpoint.resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedEndpoint.resume

/-- info: 'Navier.SourceProofs.CommittedEndpoint.Execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedEndpoint.Execution

/-- info: 'Navier.SourceProofs.CommittedEndpoint.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedEndpoint.returned

/-- info: 'Navier.SourceProofs.CommittedEndpoint.commit_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedEndpoint.commit_resume

/-- info: 'Navier.SourceProofs.CommittedEndpoint.Execution.owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedEndpoint.Execution.owner

/-- info: 'Navier.SourceProofs.CommittedEndpoint.bound_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedEndpoint.bound_error

/-- info: 'Navier.SourceProofs.CommittedEndpoint.refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedEndpoint.refused

/-- info: 'Navier.SourceProofs.CommittedEndpoint.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedEndpoint.shape
