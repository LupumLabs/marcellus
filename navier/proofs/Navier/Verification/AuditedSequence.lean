import Navier.Evolution.Progress
import Navier.Evolution.Resources

/-! Public sequence returns retain resource accounting and an ordered audited error bound. -/

namespace Navier.Verification.AuditedSequence

open Aeneas Aeneas.Std Result
open NavierSource
open NavierEvolutionSource.hybrid.evolution
open Navier.SourceProofs.Evolution

variable [PublicTypes] [PublicOperations] [ProgramOperations] [NavierReleaseCallerSource.Operations]
variable {cancel : core.ops.function.FnMut C Unit Bool} {sequence : Sequence} {source target : Owner} {cancelled : C}

set_option backward.isDefEq.respectTransparency false in
theorem accounting (execution : NavierEvolutionSource.hybrid.evolution.Run)
    (actual : Sequence.execute cancel sequence source cancelled = ok ⟨.Ok execution, target⟩) :
    target.fuel.remaining.val + execution.receipts.val.length + refusalCost execution.termination = source.fuel.remaining.val ∧
      execution.receipts.val.length ≤ sequence.requests.val.length := by
  rcases execute_returned _ actual with ⟨error, _, impossible⟩ | ⟨_, value, ⟨history⟩, same⟩
  · cases impossible
  · rcases value with ⟨returned, receipts, termination⟩
    simp only [finish, Dispatch.mk.injEq, core.result.Result.Ok.injEq] at same
    rcases same with ⟨rfl, rfl⟩
    obtain ⟨count, suffix, words, length⟩ := history.accounting
    have bound := history.bounded (by simp [initial])
    simp only [initial, alloc.vec.Vec.new, List.nil_append] at words
    simp only [initial] at count bound
    rw [words, length]
    exact ⟨count, by simpa using bound⟩

theorem receipt_bound (execution : NavierEvolutionSource.hybrid.evolution.Run)
    (actual : Sequence.execute cancel sequence source cancelled = ok ⟨.Ok execution, target⟩)
    (bounded : sequence.requests.val.length ≤ 256) :
    execution.receipts.val.length ≤ (capacity sequence source).val ∧ execution.receipts.val.length ≤ 256 := by
  obtain ⟨fuel, requests⟩ := accounting execution actual
  refine ⟨?_, requests.trans bounded⟩
  simp only [capacity, core.cmp.impls.OrdUsize.min_val, alloc.vec.Vec.len_val, le_min_iff]
  exact ⟨requests, by omega⟩

theorem history (execution : NavierEvolutionSource.hybrid.evolution.Run)
    (actual : Sequence.execute cancel sequence source cancelled = ok ⟨.Ok execution, target⟩)
    (ring : Navier.Endpoint.Ring) (valid : ∀ request ∈ sequence.requests.val, Admitted request)
    (matched : Navier.Endpoint.Operator.Matches source.simulation.model ring)
    (shape : AuditedEvolution.Shaped ring (owner source)) :
    ∃ evolution : AuditedEvolution.History ring (owner source) (owner target),
      evolution.radius = radii execution.receipts.val := by
  rcases execute_returned _ actual with ⟨error, _, impossible⟩ | ⟨_, value, ⟨run⟩, same⟩
  · cases impossible
  · rcases value with ⟨returned, receipts, termination⟩
    simp only [finish, Dispatch.mk.injEq, core.result.Result.Ok.injEq] at same
    rcases same with ⟨rfl, rfl⟩
    obtain ⟨evolution, bounds⟩ := run.history ring valid matched shape
    exact ⟨evolution, by simpa [initial, alloc.vec.Vec.new, radii] using bounds⟩

theorem error (execution : NavierEvolutionSource.hybrid.evolution.Run)
    (actual : Sequence.execute cancel sequence source cancelled = ok ⟨.Ok execution, target⟩)
    (ring : Navier.Endpoint.Ring) (valid : ∀ request ∈ sequence.requests.val, Admitted request)
    (matched : Navier.Endpoint.Operator.Matches source.simulation.model ring)
    (shape : AuditedEvolution.Shaped ring (owner source))
    (reference : Navier.Endpoint.State ring) (initial : NNReal)
    (prior : Navier.Endpoint.distance (AuditedEvolution.field ring (owner source)) reference ≤ initial) :
    ∃ evolution : AuditedEvolution.History ring (owner source) (owner target),
      evolution.radius = radii execution.receipts.val ∧
      Navier.Endpoint.distance (AuditedEvolution.field ring (owner target)) (evolution.reference reference) ≤
        initial + radii execution.receipts.val := by
  obtain ⟨evolution, bound⟩ := history execution actual ring valid matched shape
  exact ⟨evolution, bound, by simpa only [bound] using evolution.error matched shape reference initial prior⟩

/-- Only the terminal refused request can spend resources beyond the successful receipts. -/
theorem resources (execution : NavierEvolutionSource.hybrid.evolution.Run)
    (actual : Sequence.execute cancel sequence source cancelled = ok ⟨.Ok execution, target⟩)
    (resource : Resource) :
    balance target resource + costs execution.receipts.val resource ≤ balance source resource ∧
      balance source resource ≤ balance target resource + costs execution.receipts.val resource +
        terminationBound execution.termination resource := by
  rcases execute_returned _ actual with ⟨error, _, impossible⟩ | ⟨_, value, ⟨run⟩, same⟩
  · cases impossible
  · rcases value with ⟨returned, receipts, termination⟩
    simp only [finish, Dispatch.mk.injEq, core.result.Result.Ok.injEq] at same
    rcases same with ⟨rfl, rfl⟩
    simpa only [initial, alloc.vec.Vec.new, costs, List.map_nil, List.sum_nil, Nat.add_zero] using run.resources resource

/-- The residual debit is reconstructed from the returned balances, never refunded. -/
theorem resource_ledger (execution : NavierEvolutionSource.hybrid.evolution.Run)
    (actual : Sequence.execute cancel sequence source cancelled = ok ⟨.Ok execution, target⟩) :
    ∃ spent : Resource → Nat, ∀ resource,
      spent resource ≤ terminationBound execution.termination resource ∧
        balance target resource + costs execution.receipts.val resource + spent resource = balance source resource := by
  refine ⟨fun resource => balance source resource - (balance target resource + costs execution.receipts.val resource), ?_⟩
  intro resource
  have bounds := resources execution actual resource
  dsimp only
  omega

theorem allocation_preserves_owner (error : alloc.collections.TryReserveError)
    (actual : Sequence.execute cancel sequence source cancelled = ok ⟨.Err error, target⟩) : target = source := by
  rcases execute_returned _ actual with ⟨error, _, same⟩ | ⟨_, value, _, impossible⟩
  · exact congrArg Dispatch.owner same
  · cases impossible

/-- An admitted driver returns with its accounting when every reached effect returns. -/
theorem progress (requests : Slice Request)
    (admission : Sequence.new requests = ok (.Ok sequence))
    (reservation : ∃ decision, ProgramOperations.reserve (alloc.vec.Vec.new Receipt) (capacity sequence source) = ok decision)
    (effects : ProgramOperations.reserve (alloc.vec.Vec.new Receipt) (capacity sequence source) = ok (.Ok ()) →
      (system cancel sequence.requests).interior (EffectsReturn cancel sequence.requests) (initial source cancelled)) :
    ∃ returned, Sequence.execute cancel sequence source cancelled = ok returned ∧
      match returned.execution with
      | .Err _ => returned.owner = source
      | .Ok execution =>
        execution.receipts.val.length ≤ (capacity sequence source).val ∧
        execution.receipts.val.length ≤ 256 ∧
        returned.owner.fuel.remaining.val + execution.receipts.val.length + refusalCost execution.termination = source.fuel.remaining.val ∧
        ∃ spent : Resource → Nat, ∀ resource,
          spent resource ≤ terminationBound execution.termination resource ∧
          balance returned.owner resource + costs execution.receipts.val resource + spent resource = balance source resource := by
  have bounded := (admitted requests sequence admission).2
  obtain ⟨⟨execution, target⟩, actual⟩ := execute_progress cancel sequence source cancelled bounded reservation effects
  refine ⟨⟨execution, target⟩, actual, ?_⟩
  cases execution with
  | Err error => exact allocation_preserves_owner error actual
  | Ok execution =>
    obtain ⟨capacity, size⟩ := receipt_bound execution actual bounded
    exact ⟨capacity, size, (accounting execution actual).1, resource_ledger execution actual⟩

/-- Initial gate validity suffices; every returned owner retains it for the next sequence. -/
theorem native_progress (requests : Slice Request)
    (admission : Sequence.new requests = ok (.Ok sequence))
    (valid : ∀ request ∈ sequence.requests.val, Admitted request)
    (aligned : Navier.ReleasePreparation.Aligned source.simulation.gate)
    (reservation : ∃ decision, ProgramOperations.reserve (alloc.vec.Vec.new Receipt) (capacity sequence source) = ok decision)
    (effects : ProgramOperations.reserve (alloc.vec.Vec.new Receipt) (capacity sequence source) = ok (.Ok ()) →
      (system cancel sequence.requests).interior (NativeEffectsReturn cancel sequence.requests) (initial source cancelled)) :
    ∃ returned, Sequence.execute cancel sequence source cancelled = ok returned ∧
      Navier.ReleasePreparation.Aligned returned.owner.simulation.gate ∧
      match returned.execution with
      | .Err _ => returned.owner = source
      | .Ok execution =>
        execution.receipts.val.length ≤ (capacity sequence source).val ∧
        execution.receipts.val.length ≤ 256 ∧
        returned.owner.fuel.remaining.val + execution.receipts.val.length + refusalCost execution.termination = source.fuel.remaining.val ∧
        ∃ spent : Resource → Nat, ∀ resource,
          spent resource ≤ terminationBound execution.termination resource ∧
          balance returned.owner resource + costs execution.receipts.val resource + spent resource = balance source resource := by
  obtain ⟨returned, actual, accounted⟩ := progress requests admission reservation
    (fun reserved => reached_effects cancel sequence.requests (initial source cancelled) valid aligned (effects reserved))
  exact ⟨returned, actual, execute_aligned aligned returned actual, accounted⟩

end Navier.Verification.AuditedSequence

/-- info: 'Navier.Verification.AuditedSequence.accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.AuditedSequence.accounting

/-- info: 'Navier.Verification.AuditedSequence.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.AuditedSequence.history

/-- info: 'Navier.Verification.AuditedSequence.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.AuditedSequence.error

/-- info: 'Navier.Verification.AuditedSequence.receipt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.AuditedSequence.receipt_bound

/-- info: 'Navier.Verification.AuditedSequence.resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.AuditedSequence.resources

/-- info: 'Navier.Verification.AuditedSequence.resource_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.AuditedSequence.resource_ledger

/-- info: 'Navier.Verification.AuditedSequence.allocation_preserves_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.AuditedSequence.allocation_preserves_owner

/-- info: 'Navier.Verification.AuditedSequence.progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.AuditedSequence.progress

/-- info: 'Navier.Verification.AuditedSequence.native_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.AuditedSequence.native_progress
