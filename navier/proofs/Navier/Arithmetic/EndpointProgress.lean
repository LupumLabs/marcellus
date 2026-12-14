import Navier.Arithmetic.OwnedEndpoint

/-! Admitted periodic models return an ordinary endpoint decision at every budget. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Arithmetic
open reference.transport.periodic reference.transport.periodic.audit
open reference.transport.periodic.audit.affine reference.transport.periodic.audit.affine.time
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open reference.transport.periodic.audit.endpoint

namespace Navier.SourceProofs.Arithmetic.OwnedEndpoint

theorem assess_total (model : Periodic) (valid : PeriodicAdmission.ValidInput model)
    (candidate : Slice Std.U64) (duration : reference.duration.Duration) (limit : EndpointLimit)
    (duration_valid : Duration.Valid duration) (limit_valid : EndpointLimits.Valid limit)
    (budget : reference.rhs.AuditBudget) (endpointBudget : EndpointBudget) :
    ∃ decision next endpointNext,
      Periodic.assess_endpoint model candidate duration limit budget endpointBudget = ok (decision, next, endpointNext) := by
  obtain ⟨⟨result, intermediate⟩, assembled, _⟩ := spec_imp_exists (PeriodicAudit.evaluate_spec model valid budget)
  cases result with
  | Err error =>
    simp! only [Periodic.assess_endpoint, audit.assess_endpoint, reference.transport.periodic.audit.endpoint.assess, assembled, bind_tc_ok]
    exact ⟨_, _, _, rfl⟩
  | Ok rounded =>
    obtain ⟨admitted, _, _, observed, _⟩ := PeriodicAudit.successful_distance model valid budget intermediate rounded assembled
    obtain ⟨⟨result, next⟩, audited, checked⟩ := spec_imp_exists
      (PeriodicAffine.evaluate_spec rounded.audit (PeriodicAudit.inputWords model rounded.values) observed admitted intermediate)
    cases result with
    | Err error =>
      simp! only [Periodic.assess_endpoint, audit.assess_endpoint, reference.transport.periodic.audit.endpoint.assess, assembled,
        AuditedDerivative.into_parts, audited, bind_tc_ok]
      exact ⟨_, _, _, rfl⟩
    | Ok residual =>
      have nonempty : intermediate.remaining ≠ 0#usize := by
        intro empty
        rw [PeriodicAffine.exhausted rounded.audit intermediate empty] at audited
        cases audited
      simp only [if_neg nonempty] at checked
      obtain ⟨bound, scaled, retained_audit, retained_time, _, bounded⟩ := spec_imp_exists
        (AffineTime.bound_spec residual duration duration_valid)
      have bound_words : Audit.words bound.audit = ok (PeriodicAudit.inputWords model rounded.values) := by
        rw [retained_audit, checked.2.1]
        exact observed
      obtain ⟨⟨result, endpointNext⟩, endpoint_call, endpoint_checked⟩ := spec_imp_exists
        (EndpointAudit.evaluate_spec bound (PeriodicAudit.inputWords model rounded.values) candidate
          bound_words admitted (retained_time ▸ duration_valid) bounded endpointBudget)
      cases result with
      | Err error =>
        simp! only [Periodic.assess_endpoint, audit.assess_endpoint, reference.transport.periodic.audit.endpoint.assess, assembled,
          AuditedDerivative.into_parts, audited, scaled, endpoint_call, bind_tc_ok]
        exact ⟨_, _, _, rfl⟩
      | Ok endpoint =>
        have available : endpointBudget.remaining ≠ 0#usize := by
          intro empty
          rw [EndpointAudit.exhausted bound candidate endpointBudget empty] at endpoint_call
          cases endpoint_call
        simp only [if_neg available, EndpointAudit.Outcome] at endpoint_checked
        have candidate_bound : candidate.val.length ≤ 64 := endpoint_checked.2.shape ▸ admitted.maximum
        obtain ⟨assessment, assessed, _⟩ := spec_imp_exists (EndpointLimits.assess_spec endpoint limit limit_valid)
        obtain ⟨captured, copied, _⟩ := spec_imp_exists (capture_spec candidate candidate_bound)
        simp! only [Periodic.assess_endpoint, audit.assess_endpoint, reference.transport.periodic.audit.endpoint.assess, assembled,
          AuditedDerivative.into_parts, audited, scaled, endpoint_call, assessed, copied, bind_tc_ok,
          EndpointAssessment.impl.bound, EndpointBound.jump_numerator, EndpointBound.impl.numerator,
          clone_spec, EndpointAssessment.impl.conclusion]
        exact ⟨_, _, _, rfl⟩

end Navier.SourceProofs.Arithmetic.OwnedEndpoint

/-- info: 'Navier.SourceProofs.Arithmetic.OwnedEndpoint.assess_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedEndpoint.assess_total
