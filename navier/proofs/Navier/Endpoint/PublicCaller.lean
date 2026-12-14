import Navier.Endpoint.Prepared

/-! The actual public caller shares one admitted interval between evolution and assessment. -/

open Aeneas Aeneas.Std Result NavierEndpointCallerSource
open NavierEndpointCallerSource.hybrid NavierEndpointCallerSource.hybrid.endpoint
open reference.transport.periodic.audit.endpoint
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open Navier.SourceProofs.PreparedEndpoint (Prepared Decision)

namespace Navier.SourceProofs.PublicEndpoint

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

abbrev Preparation := core.result.Result Prepared (preparation.PreparationError HybridError)
abbrev Build := Simulation.prepare_until_audited.closure.Insts.CoreOpsFunctionFnOnceTupleSharedStateResultPairStateAcceptanceHybridError

def resume (source : Simulation) (prepared : Prepared)
    (prepareBack : Preparation → State × DelayBudget) (auditBack : Decision → Prepared)
    (returned : Decision) : Simulation :=
  let owner := prepareBack (.Ok { prepared with state := (auditBack returned).state, remaining := (auditBack returned).remaining })
  { source with state := owner.1, budget := owner.2 }

structure Execution (source : Simulation) (target : F64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (pending : PreparedAuditedDelay) (back : Decision → Simulation) where
  interval : hybrid.interval.DelayInterval
  duration : reference.duration.Duration
  prepared : Prepared
  prepareBack : Preparation → State × DelayBudget
  auditBack : Decision → Prepared
  interval_call : hybrid.interval.DelayInterval.new source.state.time target = ok (.Ok interval)
  admitted_time : reference.duration.Duration.from_bits interval.duration.bits = ok (.Ok duration)
  bounded : ¬source.model.cells > 64#usize
  prepared_call : preparation.prepare_delay Build source.state source.budget
    (source.model, source.initial_inventory, source.tolerance, interval) = ok (.Ok prepared, prepareBack)
  audited_call : endpoint.assess_prepared prepared source.model duration limit budget endpointBudget =
    ok (.Ok pending, auditBack, next, endpointNext)
  backward : back = resume source prepared prepareBack auditBack

theorem returned (source : Simulation) (target : F64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (pending : PreparedAuditedDelay) (back : Decision → Simulation)
    (actual : Simulation.prepare_until_audited source target limit budget endpointBudget =
      ok (.Ok pending, back, next, endpointNext)) :
    Nonempty (Execution source target limit budget next endpointBudget endpointNext pending back) := by
  unfold Simulation.prepare_until_audited at actual
  cases interval_call : hybrid.interval.DelayInterval.new source.state.time target with
  | fail error => simp only [interval_call, bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [interval_call, bind_tc_div, reduceCtorEq] at actual
  | ok result =>
      cases result with
      | Err error => simp! only [interval_call, bind_tc_ok, reduceCtorEq, Result.ok.injEq, Prod.mk.injEq, false_and] at actual
      | Ok interval =>
          simp! only [interval_call, bind_tc_ok, hybrid.interval.DelayInterval.impl.duration,
            core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits] at actual
          cases admitted_time : reference.duration.Duration.from_bits interval.duration.bits with
          | fail error => simp only [admitted_time, bind_tc_fail, reduceCtorEq] at actual
          | div => simp only [admitted_time, bind_tc_div, reduceCtorEq] at actual
          | ok result =>
              cases result with
              | Err error => simp! only [admitted_time, bind_tc_ok, reduceCtorEq, Result.ok.injEq, Prod.mk.injEq, false_and] at actual
              | Ok duration =>
                  simp! only [admitted_time, bind_tc_ok, periodic.PeriodicTransport.impl.cells] at actual
                  by_cases high : source.model.cells > 64#usize
                  · rw [if_pos high] at actual
                    cases actual
                  rw [if_neg high] at actual
                  cases prepared_call : preparation.prepare_delay Build source.state source.budget
                      (source.model, source.initial_inventory, source.tolerance, interval) with
                  | fail error => simp! only [prepared_call, bind_tc_fail, reduceCtorEq] at actual
                  | div => simp! only [prepared_call, bind_tc_div, reduceCtorEq] at actual
                  | ok pair =>
                      obtain ⟨result, prepareBack⟩ := pair
                      cases result with
                      | Err error =>
                          simp! only [prepared_call, bind_tc_ok] at actual
                          cases converted : HybridError.Insts.CoreConvertFromPreparationErrorHybridError.from error <;>
                            simp! only [converted, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq,
                              Result.ok.injEq, Prod.mk.injEq, false_and] at actual
                      | Ok prepared =>
                          simp! only [prepared_call, bind_tc_ok] at actual
                          cases audited_call : endpoint.assess_prepared prepared source.model duration limit budget endpointBudget with
                          | fail error => simp only [audited_call, bind_tc_fail, reduceCtorEq] at actual
                          | div => simp only [audited_call, bind_tc_div, reduceCtorEq] at actual
                          | ok tuple =>
                              obtain ⟨result, auditBack, after_rhs, after_endpoint⟩ := tuple
                              cases result with
                              | Err error => simp! only [audited_call, bind_tc_ok, reduceCtorEq, Result.ok.injEq, Prod.mk.injEq, false_and] at actual
                              | Ok owner =>
                                  simp! only [audited_call, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at actual
                                  obtain ⟨rfl, backward, rfl, rfl⟩ := actual
                                  exact ⟨⟨interval, duration, prepared, prepareBack, auditBack,
                                    interval_call, admitted_time, high, prepared_call, audited_call, backward.symm⟩⟩

theorem prepared_returned (source : Simulation) (interval : hybrid.interval.DelayInterval)
    (prepared : Prepared) (back : Preparation → State × DelayBudget)
    (actual : preparation.prepare_delay Build source.state source.budget
      (source.model, source.initial_inventory, source.tolerance, interval) = ok (.Ok prepared, back)) :
    ∃ work : Std.U64, work.val + 1 = source.budget.attempts.val ∧
      0 < source.budget.accepted.val ∧ prepared.state = source.state ∧
      prepared.remaining = source.budget.accepted ∧
      delay.DelayBuilder.build ⟨source.model, source.initial_inventory, source.tolerance, interval⟩ source.state =
        ok (.Ok (prepared.candidate, prepared.acceptance)) ∧
      back = Navier.SourceProofs.Preparation.restore source.state { source.budget with attempts := work } := by
  rw [PreparedEndpoint.preparation_shared] at actual
  by_cases empty : source.budget.accepted = 0#u64
  · rw [Navier.SourceProofs.Preparation.no_delays _ _ _ _ empty] at actual; cases actual
  by_cases exhausted : source.budget.attempts = 0#u64
  · rw [Navier.SourceProofs.Preparation.no_attempts _ _ _ _ empty exhausted] at actual; cases actual
  have accepted : 0 < source.budget.accepted.val := by scalar_tac
  have attempts : 0 < source.budget.attempts.val := by scalar_tac
  let builder := (source.model, source.initial_inventory, source.tolerance, interval)
  cases built : Build.call_once builder source.state with
  | fail error =>
      rw [Navier.SourceProofs.Preparation.build_failure _ _ _ _ accepted attempts error built] at actual
      cases actual
  | div =>
      rw [Navier.SourceProofs.Preparation.build_divergence _ _ _ _ accepted attempts built] at actual
      cases actual
  | ok result =>
      cases result with
      | Err error =>
          obtain ⟨_, _, refused⟩ := Navier.SourceProofs.Preparation.build_refusal _ _ _ _ accepted attempts error built
          rw [refused] at actual
          cases actual
      | Ok pair =>
          obtain ⟨candidate, receipt⟩ := pair
          obtain ⟨work, count, successful⟩ := Navier.SourceProofs.Preparation.build_success _ _ _ _ accepted attempts candidate receipt built
          rw [successful] at actual
          simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at actual
          obtain ⟨rfl, rfl⟩ := actual
          exact ⟨work, count, accepted, rfl, rfl, built, rfl⟩

theorem bound_error (source : Simulation) (target : F64) (limitWord : Std.U64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (pending : PreparedAuditedDelay) (back : Decision → Simulation)
    (admitted_limit : NavierArithmeticSource.reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit.from_bits
      limitWord = ok (.Ok limit))
    (actual : Simulation.prepare_until_audited source target limit budget endpointBudget =
      ok (.Ok pending, back, next, endpointNext)) :
    ∃ span : hybrid.interval.DelayInterval,
      delay.DelayBuilder.build ⟨source.model, source.initial_inventory, source.tolerance, span⟩ source.state =
        ok (.Ok (pending.prepared.candidate, pending.prepared.acceptance)) ∧
      ∃ words : NavierArithmeticSource.reference.rhs.Words,
        ∃ admitted : Navier.SourceProofs.RhsAudit.InputAdmitted words,
          Navier.Endpoint.Operator.Matches source.model (RhsAudit.inputRing words admitted) ∧
          words.source = Adapter.words (alloc.vec.Vec.deref source.state.dissolved) ∧
          words.right_rate = source.model.right_rate.bits ∧ words.left_rate = source.model.left_rate.bits ∧
          NavierArithmeticSource.reference.transport.periodic.audit.Audit.words pending.assessment.audit = ok words ∧
          pending.assessment.duration.bits = span.duration.bits ∧ pending.assessment.limit.bits = limitWord ∧
          NavierArithmeticSource.reference.transport.periodic.audit.endpoint.EndpointReport.impl.candidate pending.assessment =
            ok (Adapter.words (alloc.vec.Vec.deref pending.prepared.candidate.dissolved)) ∧
          next.remaining.val + 2 = budget.remaining.val ∧ endpointNext.remaining.val + 1 = endpointBudget.remaining.val ∧
          Navier.Endpoint.distance
            (RhsAudit.storedField (Adapter.words (alloc.vec.Vec.deref pending.prepared.candidate.dissolved)) words.source.val.length)
            ((RhsAudit.inputRing words admitted).endpoint (Arithmetic.AffineTime.elapsed pending.assessment.duration)
              (RhsAudit.storedField words.source words.source.val.length)) ≤
                (Arithmetic.OwnedEndpoint.radius pending.assessment : ℝ) := by
  obtain ⟨run⟩ := returned source target limit budget next endpointBudget endpointNext pending back actual
  obtain ⟨_, _, _, state, _, built, _⟩ := prepared_returned source run.interval run.prepared run.prepareBack run.prepared_call
  obtain ⟨owner, _, audited⟩ := PreparedEndpoint.returned run.prepared source.model run.duration limit
    budget next endpointBudget endpointNext pending run.auditBack run.audited_call
  have observed : periodic.PeriodicTransport.assess_endpoint source.model
      (alloc.vec.Vec.deref source.state.dissolved) (alloc.vec.Vec.deref pending.prepared.candidate.dissolved)
      run.duration limit budget endpointBudget = ok (.Ok pending.assessment, next, endpointNext) := by
    simpa only [owner, state] using audited
  refine ⟨run.interval, ?_, ?_⟩
  · simpa only [owner] using built
  · exact EndpointAcquisition.bound_error source.model
      (alloc.vec.Vec.deref source.state.dissolved) (alloc.vec.Vec.deref pending.prepared.candidate.dissolved)
      run.interval.duration.bits run.duration limitWord limit budget next endpointBudget endpointNext
      pending.assessment run.admitted_time admitted_limit observed

theorem successful_error (source : Simulation) (target : F64) (limitWord : Std.U64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (pending : PreparedAuditedDelay) (back : Decision → Simulation)
    (admitted_limit : NavierArithmeticSource.reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit.from_bits
      limitWord = ok (.Ok limit))
    (actual : Simulation.prepare_until_audited source target limit budget endpointBudget =
      ok (.Ok pending, back, next, endpointNext))
    (within : pending.assessment.conclusion = .WithinLimit) :
    ∃ span : hybrid.interval.DelayInterval,
      delay.DelayBuilder.build ⟨source.model, source.initial_inventory, source.tolerance, span⟩ source.state =
        ok (.Ok (pending.prepared.candidate, pending.prepared.acceptance)) ∧
      ∃ words : NavierArithmeticSource.reference.rhs.Words,
        ∃ admitted : Navier.SourceProofs.RhsAudit.InputAdmitted words,
          words.source = Adapter.words (alloc.vec.Vec.deref source.state.dissolved) ∧
          words.right_rate = source.model.right_rate.bits ∧ words.left_rate = source.model.left_rate.bits ∧
          NavierArithmeticSource.reference.transport.periodic.audit.Audit.words pending.assessment.audit = ok words ∧
          pending.assessment.duration.bits = span.duration.bits ∧ pending.assessment.limit.bits = limitWord ∧
          NavierArithmeticSource.reference.transport.periodic.audit.endpoint.EndpointReport.impl.candidate pending.assessment =
            ok (Adapter.words (alloc.vec.Vec.deref pending.prepared.candidate.dissolved)) ∧
          next.remaining.val + 2 = budget.remaining.val ∧ endpointNext.remaining.val + 1 = endpointBudget.remaining.val ∧
          Navier.Endpoint.distance
            (RhsAudit.storedField (Adapter.words (alloc.vec.Vec.deref pending.prepared.candidate.dissolved)) words.source.val.length)
            ((RhsAudit.inputRing words admitted).endpoint (Arithmetic.AffineTime.elapsed pending.assessment.duration)
              (RhsAudit.storedField words.source words.source.val.length)) ≤
                Arithmetic.EndpointLimits.realLimit pending.assessment.limit := by
  obtain ⟨run⟩ := returned source target limit budget next endpointBudget endpointNext pending back actual
  obtain ⟨_, _, _, state, _, built, _⟩ := prepared_returned source run.interval run.prepared run.prepareBack run.prepared_call
  obtain ⟨owner, _, audited⟩ := PreparedEndpoint.returned run.prepared source.model run.duration limit
    budget next endpointBudget endpointNext pending run.auditBack run.audited_call
  have observed : periodic.PeriodicTransport.assess_endpoint source.model
      (alloc.vec.Vec.deref source.state.dissolved) (alloc.vec.Vec.deref pending.prepared.candidate.dissolved)
      run.duration limit budget endpointBudget = ok (.Ok pending.assessment, next, endpointNext) := by
    simpa only [owner, state] using audited
  refine ⟨run.interval, ?_, ?_⟩
  · simpa only [owner] using built
  · exact EndpointAcquisition.successful_error source.model
      (alloc.vec.Vec.deref source.state.dissolved) (alloc.vec.Vec.deref pending.prepared.candidate.dissolved)
      run.interval.duration.bits run.duration limitWord limit budget next endpointBudget endpointNext
      pending.assessment run.admitted_time admitted_limit observed within

theorem cancellation (source : Simulation) (target : F64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (pending : PreparedAuditedDelay) (back : Decision → Simulation)
    (actual : Simulation.prepare_until_audited source target limit budget endpointBudget =
      ok (.Ok pending, back, next, endpointNext)) :
    ∃ work : Std.U64, work.val + 1 = source.budget.attempts.val ∧
      back (.Ok pending) = { source with budget := { source.budget with attempts := work } } := by
  obtain ⟨run⟩ := returned source target limit budget next endpointBudget endpointNext pending back actual
  obtain ⟨work, debit, _, state, remaining, _, prepared_back⟩ :=
    prepared_returned source run.interval run.prepared run.prepareBack run.prepared_call
  obtain ⟨owner, audit_back, _⟩ := PreparedEndpoint.returned run.prepared source.model run.duration limit
    budget next endpointBudget endpointNext pending run.auditBack run.audited_call
  refine ⟨work, debit, ?_⟩
  simp only [run.backward, resume, audit_back, PreparedEndpoint.restore, owner,
    prepared_back, Navier.SourceProofs.Preparation.restore, state, remaining]

theorem commit (source : Simulation) (target : F64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (pending : PreparedAuditedDelay) (back : Decision → Simulation)
    (actual : Simulation.prepare_until_audited source target limit budget endpointBudget =
      ok (.Ok pending, back, next, endpointNext)) :
    ∃ work remaining : Std.U64,
      work.val + 1 = source.budget.attempts.val ∧ remaining.val + 1 = source.budget.accepted.val ∧
      ∃ installed : PreparedAuditedDelay,
        PreparedAuditedDelay.commit pending = ok ((source.state, pending.prepared.acceptance, pending.assessment), installed) ∧
        installed.assessment = pending.assessment ∧
        back (.Ok installed) = { source with state := pending.prepared.candidate, budget := ⟨work, remaining⟩ } := by
  obtain ⟨run⟩ := returned source target limit budget next endpointBudget endpointNext pending back actual
  obtain ⟨work, debit, available, state, retained, _, prepared_back⟩ :=
    prepared_returned source run.interval run.prepared run.prepareBack run.prepared_call
  obtain ⟨owner, audit_back, _⟩ := PreparedEndpoint.returned run.prepared source.model run.duration limit
    budget next endpointBudget endpointNext pending run.auditBack run.audited_call
  have positive : 0 < pending.prepared.remaining.val := by simpa only [owner, retained] using available
  obtain ⟨remaining, spent, installed⟩ := PreparedEndpoint.commit pending positive
  refine ⟨work, remaining, debit, ?_,
    { pending with prepared := { pending.prepared with state := pending.prepared.candidate, remaining } }, ?_, rfl, ?_⟩
  · simpa only [owner, retained] using spent
  · simpa only [owner, state] using installed
  · simp only [run.backward, resume, audit_back, PreparedEndpoint.restore, owner,
      prepared_back, Navier.SourceProofs.Preparation.restore]

end Navier.SourceProofs.PublicEndpoint

/-- info: 'Navier.SourceProofs.PublicEndpoint.resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PublicEndpoint.resume
/-- info: 'Navier.SourceProofs.PublicEndpoint.Execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PublicEndpoint.Execution
/-- info: 'Navier.SourceProofs.PublicEndpoint.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PublicEndpoint.returned
/-- info: 'Navier.SourceProofs.PublicEndpoint.prepared_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PublicEndpoint.prepared_returned
/-- info: 'Navier.SourceProofs.PublicEndpoint.successful_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PublicEndpoint.successful_error
/-- info: 'Navier.SourceProofs.PublicEndpoint.cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PublicEndpoint.cancellation
/-- info: 'Navier.SourceProofs.PublicEndpoint.commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PublicEndpoint.commit

/-- info: 'Navier.SourceProofs.PublicEndpoint.bound_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PublicEndpoint.bound_error
