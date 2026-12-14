import Navier.Verification.GuardedRunCallerWorkAccounting

/-! Regressions follow actual call equations, including exhausted and paid refusals. -/
namespace Navier.Verification.GuardedRunCallerWorkAccountingRegressions

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.program hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open reference.transport.periodic.audit
open reference.transport.periodic.audit.endpoint
open reference.transport.periodic.audit.affine.time
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open reference.transport.periodic.audit.affine.time.guard
open reference.transport.periodic.audit.polygon
open Navier.Verification.GuardedRunBegin
open Navier.Verification.GuardedRunCaller
open Navier.Verification.GuardedRunBeginWorkAccounting
open Navier.Verification.GuardedRunCallerWorkAccounting
open public_session_tests

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Derivative exhaustion returns normally before affine or endpoint work. -/
theorem derivative_exhaustion_has_no_work (model : reference.transport.periodic.Periodic)
    (candidate : Slice Std.U64) (duration : reference.duration.Duration) (limit : EndpointLimit)
    (endpointBudget : EndpointBudget) :
    reference.transport.periodic.Periodic.assess_endpoint model candidate duration limit
        ⟨0#usize⟩ endpointBudget =
      ok (.Err (.Derivative (.Audit .Exhausted)), ⟨0#usize⟩, endpointBudget) ∧
      ∃ spent, Balance ⟨0#usize⟩ ⟨0#usize⟩ endpointBudget endpointBudget spent ∧ spent = .none := by
  have called : reference.transport.periodic.Periodic.assess_endpoint model candidate duration limit
      ⟨0#usize⟩ endpointBudget =
    ok (.Err (.Derivative (.Audit .Exhausted)), ⟨0#usize⟩, endpointBudget) := rfl
  obtain ⟨spent, paid, _⟩ := assessment_work model candidate duration limit ⟨0#usize⟩ ⟨0#usize⟩
    endpointBudget endpointBudget (.Err (.Derivative (.Audit .Exhausted))) called
  refine ⟨called, spent, paid, ?_⟩
  have rhs_paid := paid.rhs_paid
  have endpoint_paid := paid.endpoint_paid
  change 0 + spent.rhs = 0 at rhs_paid
  cases spent <;> simp only [Spend.rhs, Spend.endpointCredits] at rhs_paid endpoint_paid <;> first | rfl | omega

/-- A successful derivative and exhausted affine charge retain precisely one RHS debit. -/
theorem affine_exhaustion_retains_derivative (model : reference.transport.periodic.Periodic)
    (candidate : Slice Std.U64) (duration : reference.duration.Duration) (limit : EndpointLimit)
    (endpointBudget : EndpointBudget) (rounded : AuditedDerivative)
    (derivative : reference.transport.periodic.Periodic.evaluate_audited model ⟨1#usize⟩ =
      ok (.Ok rounded, ⟨0#usize⟩)) :
    reference.transport.periodic.Periodic.assess_endpoint model candidate duration limit
        ⟨1#usize⟩ endpointBudget =
      ok (.Err (.Affine .Exhausted), ⟨0#usize⟩, endpointBudget) ∧
      ∃ spent, Balance ⟨1#usize⟩ ⟨0#usize⟩ endpointBudget endpointBudget spent ∧ spent = .derivative := by
  have called : reference.transport.periodic.Periodic.assess_endpoint model candidate duration limit
      ⟨1#usize⟩ endpointBudget = ok (.Err (.Affine .Exhausted), ⟨0#usize⟩, endpointBudget) := by
    simp! only [reference.transport.periodic.Periodic.assess_endpoint,
      reference.transport.periodic.audit.assess_endpoint, reference.transport.periodic.audit.endpoint.assess,
      derivative, AuditedDerivative.into_parts, bind_tc_ok]
    rfl
  obtain ⟨spent, paid, _⟩ := assessment_work model candidate duration limit ⟨1#usize⟩ ⟨0#usize⟩
    endpointBudget endpointBudget (.Err (.Affine .Exhausted)) called
  refine ⟨called, spent, paid, ?_⟩
  have rhs_paid := paid.rhs_paid
  have endpoint_paid := paid.endpoint_paid
  change 0 + spent.rhs = 1 at rhs_paid
  cases spent <;> simp only [Spend.rhs, Spend.endpointCredits] at rhs_paid endpoint_paid <;> first | rfl | omega

/-- Endpoint exhaustion retains both actual preceding RHS charges. -/
theorem endpoint_exhaustion_retains_two_rhs (model : reference.transport.periodic.Periodic)
    (candidate : Slice Std.U64) (duration : reference.duration.Duration) (limit : EndpointLimit)
    (rounded : AuditedDerivative) (residual : affine.AffineResidual) (bound : AffineBound)
    (derivative : reference.transport.periodic.Periodic.evaluate_audited model ⟨2#usize⟩ =
      ok (.Ok rounded, ⟨1#usize⟩))
    (affineCall : Audit.affine rounded.audit ⟨1#usize⟩ = ok (.Ok residual, ⟨0#usize⟩))
    (scaled : affine.AffineResidual.bound residual duration = ok bound) :
    reference.transport.periodic.Periodic.assess_endpoint model candidate duration limit ⟨2#usize⟩ ⟨0#usize⟩ =
      ok (.Err (.Endpoint .Exhausted), ⟨0#usize⟩, ⟨0#usize⟩) ∧
      ∃ spent, Balance ⟨2#usize⟩ ⟨0#usize⟩ ⟨0#usize⟩ ⟨0#usize⟩ spent ∧ spent = .affine := by
  have called : reference.transport.periodic.Periodic.assess_endpoint model candidate duration limit
      ⟨2#usize⟩ ⟨0#usize⟩ = ok (.Err (.Endpoint .Exhausted), ⟨0#usize⟩, ⟨0#usize⟩) := by
    simp! only [reference.transport.periodic.Periodic.assess_endpoint,
      reference.transport.periodic.audit.assess_endpoint, reference.transport.periodic.audit.endpoint.assess,
      derivative, AuditedDerivative.into_parts, affineCall, scaled, bind_tc_ok]
    rfl
  obtain ⟨spent, paid, _⟩ := assessment_work model candidate duration limit ⟨2#usize⟩ ⟨0#usize⟩
    ⟨0#usize⟩ ⟨0#usize⟩ (.Err (.Endpoint .Exhausted)) called
  refine ⟨called, spent, paid, ?_⟩
  have rhs_paid := paid.rhs_paid
  have endpoint_paid := paid.endpoint_paid
  change 0 + spent.rhs = 2 at rhs_paid
  change 0 + spent.endpointCredits = 0 at endpoint_paid
  cases spent <;> simp only [Spend.rhs, Spend.endpointCredits] at rhs_paid endpoint_paid <;> first | rfl | omega

/-- Ordinary endpoint refusal occurs after its own charge and cannot refund prior work. -/
theorem endpoint_refusal_retains_full_work (model : reference.transport.periodic.Periodic)
    (candidate : Slice Std.U64) (duration : reference.duration.Duration) (limit : EndpointLimit)
    (rounded : AuditedDerivative) (residual : affine.AffineResidual) (bound : AffineBound)
    (error : EndpointError)
    (derivative : reference.transport.periodic.Periodic.evaluate_audited model ⟨2#usize⟩ =
      ok (.Ok rounded, ⟨1#usize⟩))
    (affineCall : Audit.affine rounded.audit ⟨1#usize⟩ = ok (.Ok residual, ⟨0#usize⟩))
    (scaled : affine.AffineResidual.bound residual duration = ok bound)
    (attempt : EndpointAttempt.evaluate ⟨()⟩ bound candidate = ok (.Err error)) :
    reference.transport.periodic.Periodic.assess_endpoint model candidate duration limit ⟨2#usize⟩ ⟨1#usize⟩ =
      ok (.Err (.Endpoint error), ⟨0#usize⟩, ⟨0#usize⟩) ∧
      ∃ spent, Balance ⟨2#usize⟩ ⟨0#usize⟩ ⟨1#usize⟩ ⟨0#usize⟩ spent ∧ spent = .endpoint := by
  have endpointCall : AffineBound.audit_endpoint bound candidate ⟨1#usize⟩ =
      ok (.Err error, ⟨0#usize⟩) := by
    change (do
      let checked ← EndpointAttempt.evaluate ⟨()⟩ bound candidate
      ok (checked, (⟨0#usize⟩ : EndpointBudget))) = _
    rw [attempt]
    rfl
  have called : reference.transport.periodic.Periodic.assess_endpoint model candidate duration limit
      ⟨2#usize⟩ ⟨1#usize⟩ = ok (.Err (.Endpoint error), ⟨0#usize⟩, ⟨0#usize⟩) := by
    simp! only [reference.transport.periodic.Periodic.assess_endpoint,
      reference.transport.periodic.audit.assess_endpoint, reference.transport.periodic.audit.endpoint.assess,
      derivative, AuditedDerivative.into_parts, affineCall, scaled, endpointCall, bind_tc_ok]
  obtain ⟨spent, paid, _⟩ := assessment_work model candidate duration limit ⟨2#usize⟩ ⟨0#usize⟩
    ⟨1#usize⟩ ⟨0#usize⟩ (.Err (.Endpoint error)) called
  refine ⟨called, spent, paid, ?_⟩
  have rhs_paid := paid.rhs_paid
  have endpoint_paid := paid.endpoint_paid
  change 0 + spent.rhs = 2 at rhs_paid
  change 0 + spent.endpointCredits = 1 at endpoint_paid
  cases spent <;> simp only [Spend.rhs, Spend.endpointCredits] at rhs_paid endpoint_paid <;> first | rfl | omega

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

theorem zero_fuel_has_no_work (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (rhs : reference.rhs.AuditBudget) (endpointBudget : EndpointBudget)
    (empty : fuel.remaining = 0#usize) :
    ∃ spent, Balance rhs rhs endpointBudget endpointBudget spent ∧ spent = .none := by
  have called := begin_zero_fuel owner target limit fuel rhs endpointBudget empty
  obtain ⟨spent, paid, _⟩ := begin_work owner target limit fuel rhs rhs endpointBudget endpointBudget
    (.Err ⟨fuel, .FuelExhausted⟩) (fun _ => owner) called
  refine ⟨spent, paid, ?_⟩
  exact Balance.unique rhs rhs endpointBudget endpointBudget spent .none paid
    ⟨by simp only [Spend.rhs, Nat.add_zero], by simp only [Spend.endpointCredits, Nat.add_zero]⟩

theorem ordinal_refusal_has_no_work (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (rhs : reference.rhs.AuditBudget) (endpointBudget : EndpointBudget)
    (nonempty : fuel.remaining ≠ 0#usize) (overflow : U64.checked_add owner.episode.ordinal 1#u64 = none) :
    ∃ spent, Balance rhs rhs endpointBudget endpointBudget spent ∧ spent = .none := by
  obtain ⟨issued, _, _, called⟩ := begin_ordinal_refusal owner target limit fuel rhs endpointBudget nonempty overflow
  obtain ⟨spent, paid, _⟩ := begin_work owner target limit fuel rhs rhs endpointBudget endpointBudget
    (.Err ⟨issued, .Episode .Ordinal⟩) (fun _ => owner) called
  refine ⟨spent, paid, ?_⟩
  exact Balance.unique rhs rhs endpointBudget endpointBudget spent .none paid
    ⟨by simp only [Spend.rhs, Nat.add_zero], by simp only [Spend.endpointCredits, Nat.add_zero]⟩

/-- The generated order excludes a normal return that spends an endpoint credit alone. -/
theorem begin_cannot_spend_endpoint_alone (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (rhs : reference.rhs.AuditBudget) (endpointBudget afterEndpoint : EndpointBudget)
    (returned : BeginReturned) (back : BeginReturned → GuardedEpisode)
    (actual : GuardedRun.begin owner target limit fuel rhs endpointBudget =
      ok (returned, back, rhs, afterEndpoint))
    (endpointPaid : afterEndpoint.remaining.val + 1 = endpointBudget.remaining.val) : False := by
  obtain ⟨spent, paid, _⟩ := begin_work owner target limit fuel rhs rhs endpointBudget afterEndpoint returned back actual
  have rhs_paid := paid.rhs_paid
  have endpoint_paid := paid.endpoint_paid
  cases spent <;> simp only [Spend.rhs, Spend.endpointCredits] at rhs_paid endpoint_paid <;> omega

theorem begin_cannot_spend_three_rhs (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (rhs afterRhs : reference.rhs.AuditBudget) (endpointBudget afterEndpoint : EndpointBudget)
    (returned : BeginReturned) (back : BeginReturned → GuardedEpisode)
    (actual : GuardedRun.begin owner target limit fuel rhs endpointBudget =
      ok (returned, back, afterRhs, afterEndpoint))
    (three : afterRhs.remaining.val + 3 = rhs.remaining.val) : False := by
  obtain ⟨spent, paid, _⟩ := begin_work owner target limit fuel rhs afterRhs endpointBudget afterEndpoint returned back actual
  have bounds := spent.bounds
  have rhs_paid := paid.rhs_paid
  omega

section Caller

variable (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit) (fuel : Fuel)
variable (first second : Slice GuardedRunInstruction)
variable (rhs afterRhs : reference.rhs.AuditBudget) (endpointBudget afterEndpoint : EndpointBudget)
variable (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
variable (guards afterGuards : CellGuardBudget) (returnedOwner : GuardedEpisode) (returnedFuel : Fuel)

theorem canceled_first_session_keeps_work (stop : GuardedRunStop)
    (actual : first_session owner target limit fuel first second rhs endpointBudget polygon capture guards =
      ok ((.Canceled stop, returnedFuel), returnedOwner, afterRhs, afterEndpoint,
        afterPolygon, afterCapture, afterGuards)) :
    afterRhs.remaining.val + 2 = rhs.remaining.val ∧
      afterEndpoint.remaining.val + 1 = endpointBudget.remaining.val := by
  have work := first_session_work owner target limit fuel first second rhs endpointBudget polygon capture guards _ actual
  exact FirstWork.begun_paid rhs afterRhs endpointBudget afterEndpoint (.Canceled stop) work trivial

theorem refused_first_session_keeps_work (error : GuardedRunError)
    (actual : first_session owner target limit fuel first second rhs endpointBudget polygon capture guards =
      ok ((.Refused error, returnedFuel), returnedOwner, afterRhs, afterEndpoint,
        afterPolygon, afterCapture, afterGuards)) :
    afterRhs.remaining.val + 2 = rhs.remaining.val ∧
      afterEndpoint.remaining.val + 1 = endpointBudget.remaining.val := by
  have work := first_session_work owner target limit fuel first second rhs endpointBudget polygon capture guards _ actual
  exact FirstWork.begun_paid rhs afterRhs endpointBudget afterEndpoint (.Refused error) work trivial

theorem two_canceled_sessions_keep_work (secondTarget : F64) (stop : GuardedRunStop)
    (actual : session_then_begin owner target secondTarget limit fuel first second rhs endpointBudget polygon capture guards =
      ok (⟨.Canceled stop, .Canceled, returnedFuel⟩, returnedOwner, afterRhs, afterEndpoint,
        afterPolygon, afterCapture, afterGuards)) :
    afterRhs.remaining.val + 4 = rhs.remaining.val ∧
      afterEndpoint.remaining.val + 2 = endpointBudget.remaining.val := by
  obtain ⟨work⟩ := session_then_begin_work owner target secondTarget limit fuel first second rhs endpointBudget
    polygon capture guards _ actual
  exact PairWork.both_paid rhs afterRhs endpointBudget afterEndpoint _ work trivial trivial

theorem pair_cannot_refund_work (secondTarget : F64) (returned : PairFields)
    (actual : session_then_begin owner target secondTarget limit fuel first second rhs endpointBudget polygon capture guards =
      ok returned) :
    returned.2.2.1.remaining.val ≤ rhs.remaining.val ∧
      returned.2.2.2.1.remaining.val ≤ endpointBudget.remaining.val := by
  obtain ⟨work⟩ := session_then_begin_work owner target secondTarget limit fuel first second rhs endpointBudget
    polygon capture guards returned actual
  have bounds := PairWork.bounds rhs returned.2.2.1 endpointBudget returned.2.2.2.1 returned.1 work
  exact ⟨bounds.1, bounds.2.2.1⟩

end Caller
end Navier.Verification.GuardedRunCallerWorkAccountingRegressions
