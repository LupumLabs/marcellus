import Navier.Endpoint.Committed

/-! Ordinary refusals retain the live physical state and the returned charged owner. -/

open Aeneas Aeneas.Std Result NavierEndpointCallerSource
open NavierEndpointCallerSource.hybrid NavierEndpointCallerSource.hybrid.endpoint
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open Navier.SourceProofs.PreparedEndpoint (Prepared Decision)

namespace Navier.SourceProofs.EndpointRefusal

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

private theorem preparation_frame (source : Simulation) (span : hybrid.interval.DelayInterval)
    (result : PublicEndpoint.Preparation) (back : PublicEndpoint.Preparation → State × DelayBudget)
    (actual : preparation.prepare_delay PublicEndpoint.Build source.state source.budget
      (source.model, source.initial_inventory, source.tolerance, span) = ok (result, back)) :
    (back result).1 = source.state := by
  rw [PreparedEndpoint.preparation_shared] at actual
  by_cases empty : source.budget.accepted = 0#u64
  · rw [Preparation.no_delays _ _ _ _ empty] at actual
    cases actual
    rfl
  by_cases exhausted : source.budget.attempts = 0#u64
  · rw [Preparation.no_attempts _ _ _ _ empty exhausted] at actual
    cases actual
    rfl
  have accepted : 0 < source.budget.accepted.val := by scalar_tac
  have attempts : 0 < source.budget.attempts.val := by scalar_tac
  let builder := (source.model, source.initial_inventory, source.tolerance, span)
  cases built : PublicEndpoint.Build.call_once builder source.state with
  | fail error => rw [Preparation.build_failure _ _ _ _ accepted attempts error built] at actual; cases actual
  | div => rw [Preparation.build_divergence _ _ _ _ accepted attempts built] at actual; cases actual
  | ok outcome =>
    cases outcome with
    | Err error =>
      obtain ⟨_, _, refused⟩ := Preparation.build_refusal _ _ _ _ accepted attempts error built
      rw [refused] at actual
      cases actual
      rfl
    | Ok pair =>
      obtain ⟨candidate, receipt⟩ := pair
      obtain ⟨_, _, prepared⟩ := Preparation.build_success _ _ _ _ accepted attempts candidate receipt built
      rw [prepared] at actual
      cases actual
      rfl

omit [NavierSource.PublicOperations] in
theorem audit_frame (prepared : Prepared) (native : periodic.PeriodicTransport)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (error : AuditedDelayError) (back : Decision → Prepared)
    (actual : endpoint.assess_prepared prepared native duration limit budget endpointBudget =
      ok (.Err error, back, next, endpointNext)) : back = fun _ => prepared := by
  cases called : periodic.PeriodicTransport.assess_endpoint native
      (alloc.vec.Vec.deref prepared.state.dissolved) (alloc.vec.Vec.deref prepared.candidate.dissolved)
      duration limit budget endpointBudget with
  | fail error => simp only [endpoint.assess_prepared, called, bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [endpoint.assess_prepared, called, bind_tc_div, reduceCtorEq] at actual
  | ok tuple =>
    obtain ⟨outcome, after_rhs, after_endpoint⟩ := tuple
    cases outcome with
    | Ok report => simp! only [endpoint.assess_prepared, called, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq,
        reduceCtorEq, false_and] at actual
    | Err refused =>
      rw [PreparedEndpoint.refused _ _ _ _ _ _ _ _ _ called] at actual
      exact (congrArg Prod.fst (Prod.mk.inj (Result.ok.inj actual)).2).symm

theorem prepared_frame (source : Simulation) (time : F64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (error : AuditedDelayError) (back : Decision → Simulation)
    (actual : Simulation.prepare_until_audited source time limit budget endpointBudget =
      ok (.Err error, back, next, endpointNext)) :
    (back (.Err error)).state = source.state ∧ (back (.Err error)).model = source.model := by
  unfold Simulation.prepare_until_audited at actual
  cases interval : hybrid.interval.DelayInterval.new source.state.time time with
  | fail error => simp only [interval, bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [interval, bind_tc_div, reduceCtorEq] at actual
  | ok result =>
    cases result with
    | Err refused =>
      simp! only [interval, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
      obtain ⟨rfl, rfl, rfl, rfl⟩ := actual
      exact ⟨rfl, rfl⟩
    | Ok span =>
      simp! only [interval, bind_tc_ok, hybrid.interval.DelayInterval.impl.duration,
        core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits] at actual
      cases duration : reference.duration.Duration.from_bits span.duration.bits with
      | fail error => simp only [duration, bind_tc_fail, reduceCtorEq] at actual
      | div => simp only [duration, bind_tc_div, reduceCtorEq] at actual
      | ok result =>
        cases result with
        | Err refused =>
          simp! only [duration, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
          obtain ⟨rfl, rfl, rfl, rfl⟩ := actual
          exact ⟨rfl, rfl⟩
        | Ok elapsed =>
          simp! only [duration, bind_tc_ok, periodic.PeriodicTransport.impl.cells] at actual
          by_cases high : source.model.cells > 64#usize
          · simp only [if_pos high, core.convert.IntoFrom.into,
              AuditedDelayError.Insts.CoreConvertFromEndpointAssessmentError.from, bind_tc_ok,
              Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
            obtain ⟨rfl, rfl, rfl, rfl⟩ := actual
            exact ⟨rfl, rfl⟩
          rw [if_neg high] at actual
          cases prepared : preparation.prepare_delay PublicEndpoint.Build source.state source.budget
              (source.model, source.initial_inventory, source.tolerance, span) with
          | fail error => simp! only [prepared, bind_tc_fail, reduceCtorEq] at actual
          | div => simp! only [prepared, bind_tc_div, reduceCtorEq] at actual
          | ok pair =>
            obtain ⟨result, restore⟩ := pair
            have frame := preparation_frame source span result restore prepared
            cases result with
            | Err refused =>
              simp! only [prepared, bind_tc_ok] at actual
              cases converted : HybridError.Insts.CoreConvertFromPreparationErrorHybridError.from refused with
              | fail error => simp only [converted, bind_tc_fail, reduceCtorEq] at actual
              | div => simp only [converted, bind_tc_div, reduceCtorEq] at actual
              | ok failure =>
                simp! only [converted, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
                obtain ⟨rfl, rfl, rfl, rfl⟩ := actual
                exact ⟨frame, rfl⟩
            | Ok pending =>
              simp! only [prepared, bind_tc_ok] at actual
              cases audited : endpoint.assess_prepared pending source.model elapsed limit budget endpointBudget with
              | fail error => simp only [audited, bind_tc_fail, reduceCtorEq] at actual
              | div => simp only [audited, bind_tc_div, reduceCtorEq] at actual
              | ok tuple =>
                obtain ⟨outcome, auditBack, after_rhs, after_endpoint⟩ := tuple
                cases outcome with
                | Ok report => simp! only [audited, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at actual
                | Err refused =>
                  have same := audit_frame _ _ _ _ _ _ _ _ _ _ audited
                  simp! only [audited, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := actual
                  simpa only [same] using And.intro frame (Eq.refl source.model)

theorem committed_frame (source owner : Simulation) (time : F64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (error : AuditedDelayError)
    (actual : Simulation.advance_until_audited source time limit budget endpointBudget =
      ok (.Err error, owner, next, endpointNext)) : owner.state = source.state ∧ owner.model = source.model := by
  unfold Simulation.advance_until_audited at actual
  cases prepared : Simulation.prepare_until_audited source time limit budget endpointBudget with
  | fail error => simp! only [prepared, bind_tc_fail, reduceCtorEq] at actual
  | div => simp! only [prepared, bind_tc_div, reduceCtorEq] at actual
  | ok tuple =>
    obtain ⟨outcome, back, after_rhs, after_endpoint⟩ := tuple
    cases outcome with
    | Err refused =>
      simp! only [prepared, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
      obtain ⟨rfl, rfl, rfl, rfl⟩ := actual
      exact prepared_frame _ _ _ _ _ _ _ _ _ prepared
    | Ok pending =>
      simp! only [prepared, bind_tc_ok] at actual
      cases installed : PreparedAuditedDelay.commit pending <;>
        simp! only [installed, bind_tc_ok, bind_tc_fail, bind_tc_div, Result.ok.injEq, Prod.mk.injEq,
          reduceCtorEq, false_and] at actual

end Navier.SourceProofs.EndpointRefusal

/-- info: 'Navier.SourceProofs.EndpointRefusal.prepared_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointRefusal.prepared_frame

/-- info: 'Navier.SourceProofs.EndpointRefusal.committed_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointRefusal.committed_frame
