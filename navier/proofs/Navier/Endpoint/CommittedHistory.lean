import Navier.Endpoint.Committed
import Navier.Endpoint.Trace

/-! Committed delay reports compose at their actual returned owners and fixed stored-rate operator. -/

open scoped NNReal
open Aeneas Aeneas.Std Result NavierEndpointCallerSource
open NavierEndpointCallerSource.hybrid
open reference.transport.periodic.audit.endpoint
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit

namespace Navier.SourceProofs.CommittedHistory

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

structure Owner where
  simulation : Simulation
  rhs : reference.rhs.AuditBudget
  endpoint : EndpointBudget

inductive Call : Owner → CommittedEndpoint.Receipt → Owner → Type where
  | advanced (source target : Owner) (time : F64) (word : Std.U64) (limit : EndpointLimit)
      (receipt : CommittedEndpoint.Receipt)
      (admitted : NavierArithmeticSource.reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit.from_bits
        word = ok (.Ok limit))
      (actual : Simulation.advance_until_audited source.simulation time limit source.rhs source.endpoint =
        ok (.Ok receipt, target.simulation, target.rhs, target.endpoint)) :
      Call source receipt target

noncomputable def field (ring : Navier.Endpoint.Ring) (state : State) : Navier.Endpoint.State ring :=
  RhsAudit.storedField (Adapter.words (alloc.vec.Vec.deref state.dissolved)) ring.cells

noncomputable def elapsed (report : EndpointReport) : ℝ≥0 :=
  ⟨Arithmetic.AffineTime.elapsed report.duration, Arithmetic.AffineTime.elapsed_nonnegative report.duration⟩

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
theorem elapsed_coe (report : EndpointReport) :
    (elapsed report : ℝ) = Arithmetic.AffineTime.elapsed report.duration := rfl

theorem Call.evidence {source target : Owner} {receipt : CommittedEndpoint.Receipt}
    (call : Call source receipt target) (ring : Navier.Endpoint.Ring)
    (matched : Navier.Endpoint.Operator.Matches source.simulation.model ring) :
    target.simulation.model = source.simulation.model ∧
    target.simulation.budget.attempts.val + 1 = source.simulation.budget.attempts.val ∧
    target.simulation.budget.accepted.val + 1 = source.simulation.budget.accepted.val ∧
    target.rhs.remaining.val + 2 = source.rhs.remaining.val ∧
    target.endpoint.remaining.val + 1 = source.endpoint.remaining.val ∧
    ∃ step : Navier.Endpoint.Step (field ring source.simulation.state) (field ring target.simulation.state),
      step.duration = elapsed receipt.2.2 ∧ step.radius = Arithmetic.OwnedEndpoint.radius receipt.2.2 := by
  cases call with
  | advanced target time word limit receipt admitted actual =>
      obtain ⟨_, work, remaining, attempted, accepted, owner, span, _, words, valid,
        operator, source_bits, _, _, _, _, _, _, debit, endpoint_debit, error⟩ :=
        CommittedEndpoint.bound_error source.simulation time word limit source.rhs target.rhs
          source.endpoint target.endpoint receipt target.simulation admitted actual
      have model := congrArg (fun value : Simulation => value.model) owner
      have attempts := congrArg (fun value : Simulation => value.budget.attempts) owner
      have successes := congrArg (fun value : Simulation => value.budget.accepted) owner
      refine ⟨model, ?_, ?_, debit, endpoint_debit, ?_⟩
      · simpa only [attempts] using attempted
      · simpa only [successes] using accepted
      · have same := Navier.Endpoint.Operator.matches_unique operator matched
        cases same
        refine ⟨⟨elapsed receipt.2.2, Arithmetic.OwnedEndpoint.radius receipt.2.2, ?_⟩, rfl, rfl⟩
        simpa only [field, elapsed_coe, RhsAudit.inputRing, source_bits] using error

inductive History : Owner → Owner → Type where
  | nil (source : Owner) : History source source
  | cons {source middle target : Owner} {receipt : CommittedEndpoint.Receipt}
      (first : Call source receipt middle) (rest : History middle target) : History source target

def History.count {source target : Owner} : History source target → Nat
  | .nil _ => 0
  | .cons _ rest => rest.count + 1

noncomputable def History.elapsed {source target : Owner} : History source target → ℝ≥0
  | .nil _ => 0
  | .cons (receipt := receipt) _ rest => CommittedHistory.elapsed receipt.2.2 + rest.elapsed

noncomputable def History.radius {source target : Owner} : History source target → ℝ≥0
  | .nil _ => 0
  | .cons (receipt := receipt) _ rest => Arithmetic.OwnedEndpoint.radius receipt.2.2 + rest.radius

theorem History.evidence {source target : Owner} (history : History source target)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches source.simulation.model ring) :
    target.simulation.model = source.simulation.model ∧
    target.simulation.budget.attempts.val + history.count = source.simulation.budget.attempts.val ∧
    target.simulation.budget.accepted.val + history.count = source.simulation.budget.accepted.val ∧
    target.rhs.remaining.val + 2 * history.count = source.rhs.remaining.val ∧
    target.endpoint.remaining.val + history.count = source.endpoint.remaining.val ∧
    ∃ trace : Navier.Endpoint.Trace ring (field ring source.simulation.state) (field ring target.simulation.state),
      trace.elapsed = history.elapsed ∧ trace.radius = history.radius := by
  induction history with
  | nil source => exact ⟨rfl, by rfl, by rfl, by simp [count], by rfl, .nil _, rfl, rfl⟩
  | cons first rest ih =>
      obtain ⟨model, attempts, accepted, rhs, endpoint, step, time, radius⟩ := first.evidence ring matched
      obtain ⟨rest_model, rest_attempts, rest_accepted, rest_rhs, rest_endpoint, trace, trace_time, trace_radius⟩ :=
        ih (by simpa only [model] using matched)
      refine ⟨rest_model.trans model, ?_, ?_, ?_, ?_, .cons step trace, ?_, ?_⟩
      · simp only [count]; omega
      · simp only [count]; omega
      · simp only [count]; omega
      · simp only [count]; omega
      · simp only [Navier.Endpoint.Trace.elapsed, elapsed, time, trace_time]
      · simp only [Navier.Endpoint.Trace.radius, History.radius, radius, trace_radius]

theorem History.error {source target : Owner} (history : History source target)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches source.simulation.model ring)
    (reference : Navier.Endpoint.State ring) (initial : ℝ≥0)
    (prior : Navier.Endpoint.distance (field ring source.simulation.state) reference ≤ initial) :
    Navier.Endpoint.distance (field ring target.simulation.state)
      (ring.endpoint history.elapsed reference) ≤ initial + history.radius := by
  obtain ⟨_, _, _, _, _, trace, time, radius⟩ := history.evidence ring matched
  simpa only [time, radius] using trace.propagates reference initial prior

end Navier.SourceProofs.CommittedHistory

/-- info: 'Navier.SourceProofs.CommittedHistory.Owner' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedHistory.Owner

/-- info: 'Navier.SourceProofs.CommittedHistory.Call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedHistory.Call

/-- info: 'Navier.SourceProofs.CommittedHistory.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedHistory.field

/-- info: 'Navier.SourceProofs.CommittedHistory.elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedHistory.elapsed

/-- info: 'Navier.SourceProofs.CommittedHistory.Call.evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedHistory.Call.evidence

/-- info: 'Navier.SourceProofs.CommittedHistory.History' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedHistory.History

/-- info: 'Navier.SourceProofs.CommittedHistory.History.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedHistory.History.count

/-- info: 'Navier.SourceProofs.CommittedHistory.History.elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedHistory.History.elapsed

/-- info: 'Navier.SourceProofs.CommittedHistory.History.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedHistory.History.radius

/-- info: 'Navier.SourceProofs.CommittedHistory.History.evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedHistory.History.evidence

/-- info: 'Navier.SourceProofs.CommittedHistory.History.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedHistory.History.error

/-- info: 'Navier.SourceProofs.CommittedHistory.elapsed_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedHistory.elapsed_coe
