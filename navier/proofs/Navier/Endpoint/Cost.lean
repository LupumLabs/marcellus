import Navier.Endpoint.Refusal
import Navier.Arithmetic.AuditCost

/-! Endpoint callers preserve exact successful costs and bound work spent before refusal. -/

open Aeneas Aeneas.Std Result NavierEndpointCallerSource
open NavierEndpointCallerSource.hybrid NavierEndpointCallerSource.hybrid.endpoint
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open Navier.SourceProofs.PreparedEndpoint (Prepared Decision)

namespace Navier.SourceProofs.EndpointCost

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

omit [NavierSource.PublicOperations] in
theorem native (model : periodic.PeriodicTransport) (source candidate : Slice F64)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (result : core.result.Result reference.transport.periodic.audit.endpoint.EndpointReport periodic.endpoint.EndpointAssessmentError)
    (actual : periodic.PeriodicTransport.assess_endpoint model source candidate duration limit budget endpointBudget =
      ok (result, next, endpointNext)) : Arithmetic.AuditCost.Bounded budget next endpointBudget endpointNext := by
  unfold periodic.PeriodicTransport.assess_endpoint periodic.endpoint.assess at actual
  by_cases low : model.cells < 3#usize
  · simp! only [if_pos low, Result.ok.injEq, Prod.mk.injEq] at actual
    obtain ⟨rfl, rfl, rfl⟩ := actual
    simp [Arithmetic.AuditCost.Bounded]
  rw [if_neg low] at actual
  by_cases high : model.cells > 64#usize
  · simp! only [if_pos high, Result.ok.injEq, Prod.mk.injEq] at actual
    obtain ⟨rfl, rfl, rfl⟩ := actual
    simp [Arithmetic.AuditCost.Bounded]
  rw [if_neg high] at actual
  by_cases source_shape : Slice.len source = model.cells
  swap
  · simp! only [bne_iff_ne, if_pos source_shape, core.convert.IntoFrom.into,
      periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
      bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at actual
    obtain ⟨rfl, rfl, rfl⟩ := actual
    simp [Arithmetic.AuditCost.Bounded]
  by_cases candidate_shape : Slice.len candidate = model.cells
  swap
  · simp! only [source_shape, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      bne_iff_ne, if_pos candidate_shape, core.convert.IntoFrom.into,
      periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
      bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at actual
    obtain ⟨rfl, rfl, rfl⟩ := actual
    simp [Arithmetic.AuditCost.Bounded]
  simp only [source_shape, candidate_shape, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at actual
  cases captured : periodic.endpoint.capture source candidate <;>
    simp! only [captured, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
  rename_i captured_value
  cases captured_value with
  | Err error =>
    simp! only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
      bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at actual
    obtain ⟨rfl, rfl, rfl⟩ := actual
    simp [Arithmetic.AuditCost.Bounded]
  | Ok pair =>
    rcases pair with ⟨source_words, candidate_words⟩
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
    cases right : periodic.endpoint.finite model.right_rate <;>
      simp! only [right, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
    rename_i right_value
    cases right_value with
    | Err error =>
      simp! only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
        bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at actual
      obtain ⟨rfl, rfl, rfl⟩ := actual
      simp [Arithmetic.AuditCost.Bounded]
    | Ok right_rate =>
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
      cases left : periodic.endpoint.finite model.left_rate <;>
        simp! only [left, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
      rename_i left_value
      cases left_value with
      | Err error =>
        simp! only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
          bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at actual
        obtain ⟨rfl, rfl, rfl⟩ := actual
        simp [Arithmetic.AuditCost.Bounded]
      | Ok left_rate =>
        simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
        cases field : core.array.Array.index
            (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice reference.operations.FiniteBinary64))
            source_words ⟨model.cells⟩ <;>
          simp! only [field, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
        rename_i field_value
        cases admitted : reference.transport.periodic.Periodic.new field_value right_rate left_rate <;>
          simp! only [admitted, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
        rename_i admitted_value
        cases admitted_value with
        | Err error =>
          simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
          obtain ⟨rfl, rfl, rfl⟩ := actual
          simp [Arithmetic.AuditCost.Bounded]
        | Ok checked =>
          simp! only at actual
          cases candidate_read : core.array.Array.index
              (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64))
              candidate_words ⟨model.cells⟩ <;>
            simp! only [candidate_read, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
          rename_i candidate_value
          cases audited : reference.transport.periodic.Periodic.assess_endpoint
              checked candidate_value duration limit budget endpointBudget <;>
            simp! only [audited, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
          rename_i audited_value
          rcases audited_value with ⟨outcome, rhs, endpoint⟩
          have bounded := Arithmetic.AuditCost.assessment _ _ _ _ _ _ _ _ _ audited
          cases outcome <;>
            simp! only [Result.ok.injEq, Prod.mk.injEq] at actual <;>
            obtain ⟨rfl, rfl, rfl⟩ := actual <;> exact bounded

omit [NavierSource.PublicOperations] in
theorem assessed (prepared : Prepared) (model : periodic.PeriodicTransport)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (result : Decision) (back : Decision → Prepared)
    (actual : endpoint.assess_prepared prepared model duration limit budget endpointBudget =
      ok (result, back, next, endpointNext)) : Arithmetic.AuditCost.Bounded budget next endpointBudget endpointNext := by
  unfold endpoint.assess_prepared at actual
  cases audited : periodic.PeriodicTransport.assess_endpoint model
      (alloc.vec.Vec.deref prepared.state.dissolved) (alloc.vec.Vec.deref prepared.candidate.dissolved)
      duration limit budget endpointBudget <;>
    simp! only [audited, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
  rename_i audited_value
  rcases audited_value with ⟨outcome, rhs, endpoint⟩
  have bounded := native _ _ _ _ _ _ _ _ _ _ audited
  cases outcome <;>
    simp! only [Result.ok.injEq, Prod.mk.injEq] at actual <;>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := actual <;> exact bounded

def Refused (source owner : Simulation) (budget next : reference.rhs.AuditBudget)
    (endpointBudget endpointNext : EndpointBudget) : Prop :=
  owner.budget.accepted = source.budget.accepted ∧ owner.gate = source.gate ∧
    owner.budget.attempts.val ≤ source.budget.attempts.val ∧
    source.budget.attempts.val ≤ owner.budget.attempts.val + 1 ∧
    Arithmetic.AuditCost.Bounded budget next endpointBudget endpointNext

private theorem preparation_cost (source : Simulation) (span : hybrid.interval.DelayInterval)
    (result : PublicEndpoint.Preparation) (back : PublicEndpoint.Preparation → State × DelayBudget)
    (actual : preparation.prepare_delay PublicEndpoint.Build source.state source.budget
      (source.model, source.initial_inventory, source.tolerance, span) = ok (result, back)) :
    (back result).2.accepted = source.budget.accepted ∧
      (back result).2.attempts.val ≤ source.budget.attempts.val ∧
      source.budget.attempts.val ≤ (back result).2.attempts.val + 1 := by
  rw [PreparedEndpoint.preparation_shared] at actual
  by_cases empty : source.budget.accepted = 0#u64
  · rw [Preparation.no_delays _ _ _ _ empty] at actual
    cases actual
    exact ⟨rfl, by dsimp only [Preparation.restore]; omega, by dsimp only [Preparation.restore]; omega⟩
  by_cases exhausted : source.budget.attempts = 0#u64
  · rw [Preparation.no_attempts _ _ _ _ empty exhausted] at actual
    cases actual
    exact ⟨rfl, by dsimp only [Preparation.restore]; omega, by dsimp only [Preparation.restore]; omega⟩
  have accepted : 0 < source.budget.accepted.val := by scalar_tac
  have attempts : 0 < source.budget.attempts.val := by scalar_tac
  let builder := (source.model, source.initial_inventory, source.tolerance, span)
  cases built : PublicEndpoint.Build.call_once builder source.state with
  | fail error => rw [Preparation.build_failure _ _ _ _ accepted attempts error built] at actual; cases actual
  | div => rw [Preparation.build_divergence _ _ _ _ accepted attempts built] at actual; cases actual
  | ok outcome =>
    cases outcome with
    | Err error =>
      obtain ⟨work, debit, refused⟩ := Preparation.build_refusal _ _ _ _ accepted attempts error built
      rw [refused] at actual
      cases actual
      exact ⟨rfl, by dsimp only [Preparation.restore]; omega, by dsimp only [Preparation.restore]; omega⟩
    | Ok pair =>
      obtain ⟨candidate, receipt⟩ := pair
      obtain ⟨work, debit, prepared⟩ := Preparation.build_success _ _ _ _ accepted attempts candidate receipt built
      rw [prepared] at actual
      cases actual
      exact ⟨rfl, by dsimp only [Preparation.restore]; omega, by dsimp only [Preparation.restore]; omega⟩

theorem prepared_refusal (source : Simulation) (time : F64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (error : AuditedDelayError) (back : Decision → Simulation)
    (actual : Simulation.prepare_until_audited source time limit budget endpointBudget =
      ok (.Err error, back, next, endpointNext)) :
    Refused source (back (.Err error)) budget next endpointBudget endpointNext := by
  unfold Simulation.prepare_until_audited at actual
  cases interval : hybrid.interval.DelayInterval.new source.state.time time with
  | fail error => simp only [interval, bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [interval, bind_tc_div, reduceCtorEq] at actual
  | ok result =>
    cases result with
    | Err refused =>
      simp! only [interval, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
      obtain ⟨rfl, rfl, rfl, rfl⟩ := actual
      simp [Refused, Arithmetic.AuditCost.Bounded]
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
          simp [Refused, Arithmetic.AuditCost.Bounded]
        | Ok elapsed =>
          simp! only [duration, bind_tc_ok, periodic.PeriodicTransport.impl.cells] at actual
          by_cases high : source.model.cells > 64#usize
          · simp only [if_pos high, core.convert.IntoFrom.into,
              AuditedDelayError.Insts.CoreConvertFromEndpointAssessmentError.from, bind_tc_ok,
              Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
            obtain ⟨rfl, rfl, rfl, rfl⟩ := actual
            simp [Refused, Arithmetic.AuditCost.Bounded]
          rw [if_neg high] at actual
          cases prepared : preparation.prepare_delay PublicEndpoint.Build source.state source.budget
              (source.model, source.initial_inventory, source.tolerance, span) with
          | fail error => simp! only [prepared, bind_tc_fail, reduceCtorEq] at actual
          | div => simp! only [prepared, bind_tc_div, reduceCtorEq] at actual
          | ok pair =>
            obtain ⟨result, restore⟩ := pair
            have frame := preparation_cost source span result restore prepared
            cases result with
            | Err refused =>
              simp! only [prepared, bind_tc_ok] at actual
              cases converted : HybridError.Insts.CoreConvertFromPreparationErrorHybridError.from refused with
              | fail error => simp only [converted, bind_tc_fail, reduceCtorEq] at actual
              | div => simp only [converted, bind_tc_div, reduceCtorEq] at actual
              | ok failure =>
                simp! only [converted, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
                obtain ⟨rfl, rfl, rfl, rfl⟩ := actual
                exact ⟨frame.1, rfl, frame.2.1, frame.2.2, by simp [Arithmetic.AuditCost.Bounded]⟩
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
                  have same := EndpointRefusal.audit_frame _ _ _ _ _ _ _ _ _ _ audited
                  have bounded := assessed _ _ _ _ _ _ _ _ _ _ audited
                  simp! only [audited, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := actual
                  simpa only [Refused, same] using
                    And.intro frame.1 (And.intro (Eq.refl source.gate) (And.intro frame.2.1 (And.intro frame.2.2 bounded)))

theorem committed_refusal (source owner : Simulation) (time : F64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (error : AuditedDelayError)
    (actual : Simulation.advance_until_audited source time limit budget endpointBudget =
      ok (.Err error, owner, next, endpointNext)) : Refused source owner budget next endpointBudget endpointNext := by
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
      exact prepared_refusal _ _ _ _ _ _ _ _ _ prepared
    | Ok pending =>
      simp! only [prepared, bind_tc_ok] at actual
      cases installed : PreparedAuditedDelay.commit pending <;>
        simp! only [installed, bind_tc_ok, bind_tc_fail, bind_tc_div, Result.ok.injEq, Prod.mk.injEq,
          reduceCtorEq, false_and] at actual

theorem committed_success (source owner : Simulation) (time : F64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (receipt : CommittedEndpoint.Receipt)
    (actual : Simulation.advance_until_audited source time limit budget endpointBudget =
      ok (.Ok receipt, owner, next, endpointNext)) :
    owner.budget.attempts.val + 1 = source.budget.attempts.val ∧
      owner.budget.accepted.val + 1 = source.budget.accepted.val ∧ owner.gate = source.gate ∧
      next.remaining.val + 2 = budget.remaining.val ∧ endpointNext.remaining.val + 1 = endpointBudget.remaining.val := by
  obtain ⟨committed⟩ := CommittedEndpoint.returned _ _ _ _ _ _ _ _ _ actual
  obtain ⟨work, remaining, attempted, accepted, _, frame⟩ := committed.owner
  obtain ⟨run⟩ := PublicEndpoint.returned _ _ _ _ _ _ _ _ _ committed.prepared
  obtain ⟨pending, _, audited⟩ := PreparedEndpoint.returned _ _ _ _ _ _ _ _ _ _ run.audited_call
  obtain ⟨acquired⟩ := EndpointAcquisition.returned _ _ _ _ _ _ _ _ _ _ (by simpa only [pending] using audited)
  have costs := Arithmetic.AuditCost.assessment_success _ _ _ _ _ _ _ _ _ acquired.called
  exact ⟨by simpa only [frame] using attempted, by simpa only [frame] using accepted,
    by rw [frame], costs⟩

end Navier.SourceProofs.EndpointCost

/-- info: 'Navier.SourceProofs.EndpointCost.native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointCost.native

/-- info: 'Navier.SourceProofs.EndpointCost.assessed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointCost.assessed

/-- info: 'Navier.SourceProofs.EndpointCost.prepared_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointCost.prepared_refusal

/-- info: 'Navier.SourceProofs.EndpointCost.committed_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointCost.committed_refusal

/-- info: 'Navier.SourceProofs.EndpointCost.committed_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointCost.committed_success
