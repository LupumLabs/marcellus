import Navier.Endpoint.AcquisitionProgress
import Navier.Endpoint.Committed

/-! Reached native duration and builder returns suffice for the audited delay caller. -/

open Aeneas Aeneas.Std Result WP NavierEndpointCallerSource
open NavierEndpointCallerSource.hybrid NavierEndpointCallerSource.hybrid.endpoint
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit

namespace Navier.SourceProofs.PublicEndpoint

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

/-- Numerical construction is required only after preflight and available delay credits. -/
structure NativeReturns (source : Simulation) (target : F64) : Prop where
  duration : ∃ elapsed, hybrid.interval.duration_between source.state.time target = ok elapsed
  build : ∀ span, hybrid.interval.DelayInterval.new source.state.time target = ok (.Ok span) →
    ∀ duration, reference.duration.Duration.from_bits span.duration.bits = ok (.Ok duration) →
      ¬source.model.cells > 64#usize → source.budget.accepted ≠ 0#u64 → source.budget.attempts ≠ 0#u64 →
        ∃ decision, delay.DelayBuilder.build ⟨source.model, source.initial_inventory, source.tolerance, span⟩
          source.state = ok decision

theorem interval_total (source : Simulation) (target : F64) (native : NativeReturns source target) :
    ∃ decision, hybrid.interval.DelayInterval.new source.state.time target = ok decision := by
  obtain ⟨elapsed, actual⟩ := native.duration
  simp! only [hybrid.interval.DelayInterval.new, actual, hybrid.interval.DelayInterval.admit,
    hybrid.horizon.Horizon.new, core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits,
    lift, bind_tc_ok]
  split_ifs <;> simp! only [hybrid.horizon.Horizon.value, bind_tc_ok] <;> exact ⟨_, rfl⟩

theorem prepare_total (source : Simulation) (target : F64) (limit : EndpointLimit)
    (limit_valid : Arithmetic.EndpointLimits.Valid limit) (native : NativeReturns source target)
    (budget : reference.rhs.AuditBudget) (endpointBudget : EndpointBudget) :
    ∃ decision back next endpointNext,
      Simulation.prepare_until_audited source target limit budget endpointBudget = ok (decision, back, next, endpointNext) := by
  obtain ⟨decision, interval_call⟩ := interval_total source target native
  unfold Simulation.prepare_until_audited
  rw [interval_call, bind_tc_ok]
  cases decision with
  | Err error => exact ⟨_, _, _, _, rfl⟩
  | Ok span =>
    simp only [hybrid.interval.DelayInterval.impl.duration, core.f64.F64.to_bits,
      NavierSource.core.f64.F64.to_bits, bind_tc_ok]
    obtain ⟨decision, admitted_time, duration_valid⟩ := spec_imp_exists (Arithmetic.Duration.from_bits_spec span.duration.bits)
    rw [← EndpointCapture.duration_shared] at admitted_time
    rw [admitted_time, bind_tc_ok]
    cases decision with
    | Err error => exact ⟨_, _, _, _, rfl⟩
    | Ok duration =>
      simp only [periodic.PeriodicTransport.impl.cells, bind_tc_ok]
      by_cases high : source.model.cells > 64#usize
      · simp! only [if_pos high, core.convert.IntoFrom.into,
          AuditedDelayError.Insts.CoreConvertFromEndpointAssessmentError,
          AuditedDelayError.Insts.CoreConvertFromEndpointAssessmentError.from, bind_tc_ok]
        exact ⟨_, _, _, _, rfl⟩
      rw [if_neg high]
      have prepared_total : ∃ result, preparation.prepare_delay Build source.state source.budget
          (source.model, source.initial_inventory, source.tolerance, span) = ok result := by
        rw [PreparedEndpoint.preparation_shared, Preparation.ordinary_outcome_iff]
        by_cases accepted : source.budget.accepted = 0#u64
        · exact Or.inl accepted
        by_cases attempts : source.budget.attempts = 0#u64
        · exact Or.inr (Or.inl attempts)
        exact Or.inr (Or.inr (native.build span interval_call duration admitted_time high accepted attempts))
      obtain ⟨⟨decision, prepareBack⟩, prepared_call⟩ := prepared_total
      rw [prepared_call, bind_tc_ok]
      cases decision with
      | Err error =>
        cases error with
        | Budget refusal => cases refusal <;> exact ⟨_, _, _, _, rfl⟩
        | Build error => exact ⟨_, _, _, _, rfl⟩
      | Ok prepared =>
        obtain ⟨decision, auditBack, next, endpointNext, assessed⟩ := PreparedEndpoint.assess_total
          prepared source.model duration limit duration_valid.2 limit_valid budget endpointBudget
        simp! only [assessed, bind_tc_ok]
        exact ⟨_, _, _, _, rfl⟩

theorem advance_total (source : Simulation) (target : F64) (limit : EndpointLimit)
    (limit_valid : Arithmetic.EndpointLimits.Valid limit) (native : NativeReturns source target)
    (budget : reference.rhs.AuditBudget) (endpointBudget : EndpointBudget) :
    ∃ result, Simulation.advance_until_audited source target limit budget endpointBudget = ok result := by
  obtain ⟨decision, back, next, endpointNext, prepared⟩ := prepare_total source target limit limit_valid native budget endpointBudget
  cases decision with
  | Err error => exact ⟨_, CommittedEndpoint.refused source target limit budget next endpointBudget endpointNext error back prepared⟩
  | Ok pending =>
    obtain ⟨_, _, _, _, _, committed, _, _⟩ := commit source target limit budget next endpointBudget endpointNext pending back prepared
    simp! only [Simulation.advance_until_audited, prepared, committed, bind_tc_ok]
    exact ⟨_, rfl⟩

end Navier.SourceProofs.PublicEndpoint

/-- info: 'Navier.SourceProofs.PublicEndpoint.interval_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PublicEndpoint.interval_total

/-- info: 'Navier.SourceProofs.PublicEndpoint.prepare_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PublicEndpoint.prepare_total

/-- info: 'Navier.SourceProofs.PublicEndpoint.advance_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PublicEndpoint.advance_total
