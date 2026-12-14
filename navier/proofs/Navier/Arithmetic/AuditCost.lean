import Navier.Arithmetic.OwnedEndpoint

/-! Ordinary audit returns retain a charge even when later arithmetic refuses. -/

open Aeneas Aeneas.Std Result NavierArithmeticSource
open reference.transport.periodic reference.transport.periodic.audit
open reference.transport.periodic.audit.affine reference.transport.periodic.audit.affine.time
open reference.transport.periodic.audit.affine.time.endpoint

namespace Navier.SourceProofs.Arithmetic.AuditCost

/-- Exhaustion is the only ordinary return without a charge. -/
theorem derivative (model : Periodic) (budget next : reference.rhs.AuditBudget)
    (result : core.result.Result AuditedDerivative AuditedError)
    (actual : Periodic.evaluate_audited model budget = ok (result, next)) :
    (next = budget ∧ result = .Err (.Audit .Exhausted)) ∨
      next.remaining.val + 1 = budget.remaining.val := by
  by_cases empty : budget.remaining = 0#usize
  · rw [PeriodicAudit.exhausted model budget empty] at actual
    cases actual
    exact Or.inl ⟨rfl, rfl⟩
  obtain ⟨remaining, debit, charged⟩ := RhsAudit.charge_available budget (by scalar_tac)
  unfold Periodic.evaluate_audited reference.transport.periodic.audit.evaluate at actual
  simp! only [charged, bind_tc_ok] at actual
  cases assembled : assemble model.source model.right_rate model.left_rate <;>
    simp! only [assembled, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
  rename_i assembled_value
  cases assembled_value with
  | Err error =>
    simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
    obtain ⟨rfl, rfl⟩ := actual
    exact Or.inr debit
  | Ok values =>
    simp! only at actual
    cases field : Derivative.impl.values values <;>
      simp! only [field, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
    rename_i field_value
    cases captured : capture model.source field_value <;>
      simp! only [captured, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
    rename_i pair
    rcases pair with ⟨source, derivative⟩
    simp! only [reference.operations.FiniteBinary64.to_bits, bind_tc_ok] at actual
    cases source_read : core.array.Array.index
        (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64))
        source ⟨Slice.len model.source⟩ <;>
      simp! only [source_read, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
    rename_i source_words
    cases derivative_read : core.array.Array.index
        (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64))
        derivative ⟨Slice.len model.source⟩ <;>
      simp! only [derivative_read, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
    rename_i derivative_words
    cases attempted : reference.rhs.AuditAttempt.evaluate ⟨()⟩
        ⟨source_words, derivative_words, model.right_rate.bits, model.left_rate.bits⟩ <;>
      simp! only [attempted, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
    rename_i outcome
    cases outcome <;>
      simp! only [reference.rhs.Residual.impl.numerator, clone_spec, bind_tc_ok,
        Result.ok.injEq, Prod.mk.injEq] at actual <;>
      obtain ⟨rfl, rfl⟩ := actual <;> exact Or.inr debit

theorem affine (audit : Audit) (budget next : reference.rhs.AuditBudget)
    (result : core.result.Result AffineResidual reference.rhs.AuditError)
    (actual : Audit.affine audit budget = ok (result, next)) :
    (next = budget ∧ result = .Err .Exhausted) ∨ next.remaining.val + 1 = budget.remaining.val := by
  by_cases empty : budget.remaining = 0#usize
  · rw [PeriodicAffine.exhausted audit budget empty] at actual
    cases actual
    exact Or.inl ⟨rfl, rfl⟩
  obtain ⟨remaining, debit, charged⟩ := RhsAudit.charge_available budget (by scalar_tac)
  unfold Audit.affine reference.transport.periodic.audit.affine.evaluate at actual
  simp! only [charged, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] at actual
  cases words : Audit.words audit <;>
    simp! only [words, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
  rename_i input
  cases zeros : core.array.Array.index
      (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64))
      (Array.repeat 64#usize 0#u64) ⟨Slice.len input.derivative⟩ <;>
    simp! only [zeros, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
  rename_i zeros_value
  cases attempted : reference.rhs.AuditAttempt.evaluate ⟨()⟩
      { input with source := input.derivative, derivative := zeros_value } <;>
    simp! only [attempted, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
  rename_i outcome
  cases outcome <;>
    simp! only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, reference.rhs.Residual.impl.numerator, clone_spec, bind_tc_ok,
      Result.ok.injEq, Prod.mk.injEq] at actual <;>
    obtain ⟨rfl, rfl⟩ := actual <;> exact Or.inr debit

theorem endpoint (bound : AffineBound) (candidate : Slice Std.U64) (budget next : EndpointBudget)
    (result : core.result.Result EndpointBound EndpointError)
    (actual : AffineBound.audit_endpoint bound candidate budget = ok (result, next)) :
    (next = budget ∧ result = .Err .Exhausted) ∨ next.remaining.val + 1 = budget.remaining.val := by
  by_cases empty : budget.remaining = 0#usize
  · rw [EndpointAudit.exhausted bound candidate budget empty] at actual
    cases actual
    exact Or.inl ⟨rfl, rfl⟩
  obtain ⟨remaining, debit, charged⟩ := EndpointAudit.charge_available budget (by scalar_tac)
  unfold AffineBound.audit_endpoint at actual
  simp! only [charged, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] at actual
  cases attempted : EndpointAttempt.evaluate ⟨()⟩ bound candidate <;>
    simp_all! only [bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq, Result.ok.injEq, Prod.mk.injEq]
  rcases actual with ⟨_, rfl⟩
  exact Or.inr debit

/-- Costs are measured from returned owners, including partial preparation. -/
def Bounded (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget) : Prop :=
  next.remaining.val ≤ budget.remaining.val ∧ budget.remaining.val ≤ next.remaining.val + 2 ∧
    endpointNext.remaining.val ≤ endpointBudget.remaining.val ∧
    endpointBudget.remaining.val ≤ endpointNext.remaining.val + 1

theorem assessment (model : Periodic) (candidate : Slice Std.U64)
    (duration : reference.duration.Duration) (limit : reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (result : core.result.Result reference.transport.periodic.audit.endpoint.EndpointReport reference.transport.periodic.audit.endpoint.EndpointAuditError)
    (actual : Periodic.assess_endpoint model candidate duration limit budget endpointBudget =
      ok (result, next, endpointNext)) : Bounded budget next endpointBudget endpointNext := by
  unfold Periodic.assess_endpoint audit.assess_endpoint reference.transport.periodic.audit.endpoint.assess at actual
  cases assembled : Periodic.evaluate_audited model budget <;>
    simp! only [assembled, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
  rename_i pair
  rcases pair with ⟨outcome, intermediate⟩
  have first := derivative model budget intermediate outcome assembled
  cases outcome with
  | Err error =>
    simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
    obtain ⟨rfl, rfl, rfl⟩ := actual
    rcases first with ⟨rfl, _⟩ | charged <;> simp only [Bounded] <;> omega
  | Ok rounded =>
    have first_debit : intermediate.remaining.val + 1 = budget.remaining.val := by
      rcases first with ⟨_, impossible⟩ | charged
      · contradiction
      · exact charged
    simp! only [AuditedDerivative.into_parts, bind_tc_ok] at actual
    cases audited : Audit.affine rounded.audit intermediate <;>
      simp! only [audited, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
    rename_i pair
    rcases pair with ⟨outcome, after_rhs⟩
    have second := affine rounded.audit intermediate after_rhs outcome audited
    cases outcome with
    | Err error =>
      simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
      obtain ⟨rfl, rfl, rfl⟩ := actual
      rcases second with ⟨rfl, _⟩ | charged <;> simp only [Bounded] <;> omega
    | Ok residual =>
      have second_debit : after_rhs.remaining.val + 1 = intermediate.remaining.val := by
        rcases second with ⟨_, impossible⟩ | charged
        · contradiction
        · exact charged
      simp! only at actual
      cases scaled : AffineResidual.bound residual duration <;>
        simp! only [scaled, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
      rename_i bound
      cases audited_endpoint : AffineBound.audit_endpoint bound candidate endpointBudget <;>
        simp! only [audited_endpoint, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
      rename_i pair
      rcases pair with ⟨outcome, after_endpoint⟩
      have last := endpoint bound candidate endpointBudget after_endpoint outcome audited_endpoint
      cases outcome with
      | Err error =>
        simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
        obtain ⟨rfl, rfl, rfl⟩ := actual
        rcases last with ⟨rfl, _⟩ | charged <;> simp only [Bounded] <;> omega
      | Ok report =>
        simp! only at actual
        cases assessed : EndpointBound.assess report limit <;>
          simp! only [assessed, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
        rename_i assessed_report
        simp! only [reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointAssessment.impl.bound, EndpointBound.jump_numerator,
          EndpointBound.impl.numerator, clone_spec, reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointAssessment.impl.conclusion,
          bind_tc_ok] at actual
        cases copied : reference.transport.periodic.audit.endpoint.capture candidate <;>
          simp! only [copied, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq,
            Result.ok.injEq, Prod.mk.injEq] at actual
        obtain ⟨rfl, rfl, rfl⟩ := actual
        rcases last with ⟨_, impossible⟩ | charged
        · contradiction
        · simp only [Bounded]; omega

theorem assessment_success (model : Periodic) (candidate : Slice Std.U64)
    (duration : reference.duration.Duration) (limit : reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (report : reference.transport.periodic.audit.endpoint.EndpointReport)
    (actual : Periodic.assess_endpoint model candidate duration limit budget endpointBudget =
      ok (.Ok report, next, endpointNext)) :
    next.remaining.val + 2 = budget.remaining.val ∧ endpointNext.remaining.val + 1 = endpointBudget.remaining.val := by
  obtain ⟨run⟩ := OwnedEndpoint.returned _ _ _ _ _ _ _ _ _ actual
  have first := derivative _ _ _ _ run.assembled
  have second := affine _ _ _ _ run.audited
  have last := endpoint _ _ _ _ _ run.endpoint_call
  rcases first with ⟨_, impossible⟩ | first
  · contradiction
  rcases second with ⟨_, impossible⟩ | second
  · contradiction
  rcases last with ⟨_, impossible⟩ | last
  · contradiction
  exact ⟨by omega, last⟩

end Navier.SourceProofs.Arithmetic.AuditCost

/-- info: 'Navier.SourceProofs.Arithmetic.AuditCost.derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AuditCost.derivative

/-- info: 'Navier.SourceProofs.Arithmetic.AuditCost.affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AuditCost.affine

/-- info: 'Navier.SourceProofs.Arithmetic.AuditCost.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AuditCost.endpoint

/-- info: 'Navier.SourceProofs.Arithmetic.AuditCost.assessment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AuditCost.assessment

/-- info: 'Navier.SourceProofs.Arithmetic.AuditCost.assessment_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AuditCost.assessment_success
