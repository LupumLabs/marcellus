import Navier.Endpoint.CommittedHistory
import Navier.Endpoint.Evolution
import Navier.Release.Endpoint
import Navier.Endpoint.Refusal
import Navier.Release.Refusal

/-! Actual delay and release callers share an ordered reference and complete audit owners. -/

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid
open scoped NNReal

namespace Navier.Verification.AuditedEvolution

open Navier.SourceProofs

variable [PublicTypes] [PublicOperations] [NavierReleaseCallerSource.Operations]

abbrev EndpointLimit := NavierArithmeticSource.reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit
abbrev EndpointBudget := NavierArithmeticSource.reference.transport.periodic.audit.affine.time.endpoint.EndpointBudget

structure Owner where
  simulation : Simulation
  rhs : NavierArithmeticSource.reference.rhs.AuditBudget
  endpoint : EndpointBudget
  release : PublicRelease.Budget

def Owner.delay (owner : Owner) : CommittedHistory.Owner := ⟨owner.simulation, owner.rhs, owner.endpoint⟩

noncomputable def field (ring : Navier.Endpoint.Ring) (owner : Owner) : Navier.Endpoint.State ring :=
  CommittedHistory.field ring owner.simulation.state

def Shaped (ring : Navier.Endpoint.Ring) (owner : Owner) : Prop :=
  owner.simulation.state.dissolved.val.length = ring.cells

noncomputable def deposition (ring : Navier.Endpoint.Ring)
    (words : NavierArithmeticSource.reference.release.audit.Words) (valid : ReleaseAudit.InputAdmitted words)
    (dimension : words.source.val.length = ring.cells) : Navier.Endpoint.State ring :=
  fun cell => ReleaseEndpoint.amounts words valid (Fin.cast dimension.symm cell)

inductive Call (ring : Navier.Endpoint.Ring) :
    Owner → Navier.Endpoint.Action ring → ℝ≥0 → Owner → Type where
  | delayed (source : Owner) (simulation : Simulation)
      (rhs : NavierArithmeticSource.reference.rhs.AuditBudget) (endpoint : EndpointBudget)
      (time : F64) (word : Std.U64) (limit : EndpointLimit) (receipt : CommittedEndpoint.Receipt)
      (admitted : NavierArithmeticSource.reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit.from_bits
        word = ok (.Ok limit))
      (actual : NavierEndpointCallerSource.hybrid.Simulation.advance_until_audited
        source.simulation time limit source.rhs source.endpoint = ok (.Ok receipt, simulation, rhs, endpoint)) :
      Call ring source (.delay (CommittedHistory.elapsed receipt.2.2)) (Arithmetic.OwnedEndpoint.radius receipt.2.2)
        { source with simulation, rhs, endpoint }
  | released (source : Owner) (simulation : Simulation) (next : PublicRelease.Budget)
      (receipt : CommittedRelease.Receipt) (particle : Particle)
      (words : NavierArithmeticSource.reference.release.audit.Words) (valid : ReleaseAudit.InputAdmitted words)
      (dimension : words.source.val.length = ring.cells)
      (actual : NavierReleaseCallerSource.hybrid.audit.Simulation.release_audited source.simulation source.release =
        ok (.Ok receipt, simulation, next))
      (captured : words = AuditedRelease.inputWords (alloc.vec.Vec.deref source.simulation.state.dissolved)
        (alloc.vec.Vec.deref simulation.state.dissolved) source.simulation.model.length particle)
      (read : NavierAuditedSource.hybrid.audit.ReleaseAudit.words receipt.2.2 = ok words) :
      Call ring source (.release (deposition ring words valid dimension)) (ReleaseEndpoint.radius receipt.2.2)
        { source with simulation, release := next }
  | delay_cancelled (source : Owner) (time : F64) (limit : EndpointLimit)
      (pending : NavierEndpointCallerSource.hybrid.endpoint.PreparedAuditedDelay)
      (back : PreparedEndpoint.Decision → Simulation)
      (rhs : NavierArithmeticSource.reference.rhs.AuditBudget) (endpoint : EndpointBudget)
      (actual : NavierEndpointCallerSource.hybrid.Simulation.prepare_until_audited
        source.simulation time limit source.rhs source.endpoint = ok (.Ok pending, back, rhs, endpoint)) :
      Call ring source .unchanged 0 { source with simulation := back (.Ok pending), rhs, endpoint }
  | release_cancelled (source : Owner) (pending : NavierAuditedSource.hybrid.audit.PreparedAuditedRelease)
      (back : PublicRelease.Audited → Simulation) (next : PublicRelease.Budget)
      (actual : NavierReleaseCallerSource.hybrid.audit.Simulation.prepare_release_audited source.simulation source.release =
        ok (.Ok pending, back, next)) :
      Call ring source .unchanged 0 { source with simulation := back (.Ok pending), release := next }
  | delay_refused (source : Owner) (simulation : Simulation)
      (rhs : NavierArithmeticSource.reference.rhs.AuditBudget) (endpoint : EndpointBudget)
      (time : F64) (limit : EndpointLimit) (error : NavierEndpointCallerSource.hybrid.endpoint.AuditedDelayError)
      (actual : NavierEndpointCallerSource.hybrid.Simulation.advance_until_audited
        source.simulation time limit source.rhs source.endpoint = ok (.Err error, simulation, rhs, endpoint)) :
      Call ring source .unchanged 0 { source with simulation, rhs, endpoint }
  | release_refused (source : Owner) (simulation : Simulation) (next : PublicRelease.Budget)
      (error : NavierAuditedSource.hybrid.audit.AuditedReleaseError)
      (actual : NavierReleaseCallerSource.hybrid.audit.Simulation.release_audited source.simulation source.release =
        ok (.Err error, simulation, next)) :
      Call ring source .unchanged 0 { source with simulation, release := next }

theorem released_call (ring : Navier.Endpoint.Ring) (source : Owner) (simulation : Simulation)
    (next : PublicRelease.Budget) (receipt : CommittedRelease.Receipt) (shape : Shaped ring source)
    (actual : NavierReleaseCallerSource.hybrid.audit.Simulation.release_audited source.simulation source.release =
      ok (.Ok receipt, simulation, next)) :
    ∃ action, Nonempty (Call ring source action (ReleaseEndpoint.radius receipt.2.2)
      { source with simulation, release := next }) := by
  obtain ⟨particle, words, valid, _, captured, read, _⟩ := ReleaseEndpoint.bound_error _ _ _ _ _ actual
  have dimension : words.source.val.length = ring.cells := by
    simpa only [captured, AuditedRelease.inputWords, Adapter.words, alloc.vec.Vec.deref, List.length_map, Shaped] using shape
  exact ⟨_, ⟨.released source simulation next receipt particle words valid dimension actual captured read⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem Call.evidence {ring : Navier.Endpoint.Ring} {source target : Owner}
    {action : Navier.Endpoint.Action ring} {radius : ℝ≥0} (call : Call ring source action radius target)
    (matched : Navier.Endpoint.Operator.Matches source.simulation.model ring) (shape : Shaped ring source) :
    target.simulation.model = source.simulation.model ∧ Shaped ring target ∧
      Navier.Endpoint.distance (field ring target) (action.apply (field ring source)) ≤ radius := by
  cases call with
  | delayed simulation rhs endpoint time word limit receipt admitted actual =>
    have run : CommittedHistory.Call source.delay receipt ⟨simulation, rhs, endpoint⟩ :=
      .advanced source.delay ⟨simulation, rhs, endpoint⟩ time word limit receipt admitted actual
    obtain ⟨model, _, _, _, _, step, elapsed, error⟩ := run.evidence ring matched
    have dimension := (CommittedEndpoint.shape _ _ _ _ _ _ _ _ _ actual).2
    refine ⟨model, by simpa only [Shaped, matched.1] using dimension, ?_⟩
    simpa only [field, Owner.delay, Navier.Endpoint.Action.apply, elapsed, error] using step.within
  | released simulation next receipt particle words valid dimension actual captured read =>
    obtain ⟨_, _, _, _, _, model, _, _, _⟩ := CommittedRelease.installed _ _ _ _ _ actual
    have bound := ReleaseEndpoint.bound_words _ _ _ _ _ actual words valid read
    have target_shape : simulation.state.dissolved.val.length = ring.cells := by
      have dimensions := valid.shape
      simpa only [captured, AuditedRelease.inputWords, Adapter.words, alloc.vec.Vec.deref, List.length_map] using
        dimensions.symm.trans dimension
    refine ⟨model, target_shape, ?_⟩
    have lifted := (ReleaseEndpoint.distance_cast dimension
      (RhsAudit.storedField words.candidate words.source.val.length)
      (RhsAudit.storedField words.source words.source.val.length + ReleaseEndpoint.amounts words valid)).trans bound
    change Navier.Endpoint.distance
      (RhsAudit.storedField (Adapter.words (alloc.vec.Vec.deref simulation.state.dissolved)) ring.cells)
      (RhsAudit.storedField (Adapter.words (alloc.vec.Vec.deref source.simulation.state.dissolved)) ring.cells +
        deposition ring words valid dimension) ≤ _
    have source_words : Adapter.words (alloc.vec.Vec.deref source.simulation.state.dissolved) = words.source := by
      rw [captured]
      rfl
    have candidate_words : Adapter.words (alloc.vec.Vec.deref simulation.state.dissolved) = words.candidate := by
      rw [captured]
      rfl
    rw [source_words, candidate_words]
    exact lifted.le
  | delay_cancelled time limit pending back rhs endpoint actual =>
    obtain ⟨_, _, frame⟩ := PublicEndpoint.cancellation _ _ _ _ _ _ _ _ _ actual
    refine ⟨by simp only [frame], ?_, ?_⟩
    · simpa only [Shaped, frame] using shape
    · simp only [field, CommittedHistory.field, frame, Navier.Endpoint.Action.apply,
        Navier.Endpoint.distance, sub_self, abs_zero, Finset.sum_const_zero, NNReal.coe_zero, le_refl]
  | release_cancelled pending back next actual =>
    obtain ⟨_, frame, _⟩ := PublicRelease.cancellation_returns_owner _ _ _ _ _ actual
    refine ⟨by simp only [frame], ?_, ?_⟩
    · simpa only [Shaped, frame] using shape
    · simp only [field, CommittedHistory.field, frame, Navier.Endpoint.Action.apply,
        Navier.Endpoint.distance, sub_self, abs_zero, Finset.sum_const_zero, NNReal.coe_zero, le_refl]
  | delay_refused simulation rhs endpoint time limit error actual =>
    obtain ⟨state, model⟩ := EndpointRefusal.committed_frame _ _ _ _ _ _ _ _ _ actual
    refine ⟨model, ?_, ?_⟩
    · simpa only [Shaped, state] using shape
    · simp only [field, CommittedHistory.field, state, Navier.Endpoint.Action.apply,
        Navier.Endpoint.distance, sub_self, abs_zero, Finset.sum_const_zero, NNReal.coe_zero, le_refl]
  | release_refused simulation next error actual =>
    obtain ⟨state, model⟩ := ReleaseRefusal.committed_frame _ _ _ _ _ actual
    refine ⟨model, ?_, ?_⟩
    · simpa only [Shaped, state] using shape
    · simp only [field, CommittedHistory.field, state, Navier.Endpoint.Action.apply,
        Navier.Endpoint.distance, sub_self, abs_zero, Finset.sum_const_zero, NNReal.coe_zero, le_refl]

inductive History (ring : Navier.Endpoint.Ring) : Owner → Owner → Type where
  | nil (source : Owner) : History ring source source
  | cons {source middle target : Owner} {action : Navier.Endpoint.Action ring} {radius : ℝ≥0}
      (first : Call ring source action radius middle) (rest : History ring middle target) : History ring source target

noncomputable def History.reference {ring : Navier.Endpoint.Ring} {source target : Owner} :
    History ring source target → Navier.Endpoint.State ring → Navier.Endpoint.State ring
  | .nil _, field => field
  | .cons (action := action) _ rest, field => rest.reference (action.apply field)

noncomputable def History.radius {ring : Navier.Endpoint.Ring} {source target : Owner} : History ring source target → ℝ≥0
  | .nil _ => 0
  | .cons (radius := radius) _ rest => radius + rest.radius

theorem History.evidence {ring : Navier.Endpoint.Ring} {source target : Owner} (history : History ring source target)
    (matched : Navier.Endpoint.Operator.Matches source.simulation.model ring) (shape : Shaped ring source) :
    target.simulation.model = source.simulation.model ∧ Shaped ring target ∧
      ∃ evolution : Navier.Endpoint.Evolution ring (field ring source) (field ring target),
        evolution.reference = history.reference ∧ evolution.radius = history.radius := by
  induction history with
  | nil => exact ⟨rfl, shape, .nil _, rfl, rfl⟩
  | @cons source middle target action radius first rest ih =>
    obtain ⟨model, shaped, error⟩ := first.evidence matched shape
    obtain ⟨rest_model, rest_shape, evolution, reference, bounds⟩ :=
      ih (by simpa only [model] using matched) shaped
    refine ⟨rest_model.trans model, rest_shape, .cons ⟨action, radius, error⟩ evolution, ?_, ?_⟩
    · funext field
      simp only [Navier.Endpoint.Evolution.reference, History.reference, reference]
    · simp only [Navier.Endpoint.Evolution.radius, History.radius, bounds]

theorem History.error {ring : Navier.Endpoint.Ring} {source target : Owner} (history : History ring source target)
    (matched : Navier.Endpoint.Operator.Matches source.simulation.model ring) (shape : Shaped ring source)
    (reference : Navier.Endpoint.State ring) (initial : ℝ≥0)
    (prior : Navier.Endpoint.distance (field ring source) reference ≤ initial) :
    Navier.Endpoint.distance (field ring target) (history.reference reference) ≤ initial + history.radius := by
  obtain ⟨_, _, evolution, same, bound⟩ := history.evidence matched shape
  simpa only [same, bound] using evolution.propagates reference initial prior

def History.append {ring : Navier.Endpoint.Ring} {source middle target : Owner}
    (first : History ring source middle) (rest : History ring middle target) : History ring source target :=
  match first with
  | .nil _ => rest
  | .cons call next => .cons call (next.append rest)

theorem History.append_reference {ring : Navier.Endpoint.Ring} {source middle target : Owner}
    (first : History ring source middle) (rest : History ring middle target) (field : Navier.Endpoint.State ring) :
    (first.append rest).reference field = rest.reference (first.reference field) := by
  induction first generalizing field with
  | nil => rfl
  | cons call next ih => exact ih rest _

theorem History.append_radius {ring : Navier.Endpoint.Ring} {source middle target : Owner}
    (first : History ring source middle) (rest : History ring middle target) :
    (first.append rest).radius = first.radius + rest.radius := by
  induction first with
  | nil => simp only [append, radius, zero_add]
  | cons call next ih => simp only [append, radius, ih, add_assoc]

end Navier.Verification.AuditedEvolution

/-- info: 'Navier.Verification.AuditedEvolution.released_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.AuditedEvolution.released_call

/-- info: 'Navier.Verification.AuditedEvolution.Call.evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.AuditedEvolution.Call.evidence

/-- info: 'Navier.Verification.AuditedEvolution.History.evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.AuditedEvolution.History.evidence

/-- info: 'Navier.Verification.AuditedEvolution.History.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.AuditedEvolution.History.error

/-- info: 'Navier.Verification.AuditedEvolution.History.append_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.AuditedEvolution.History.append_reference

/-- info: 'Navier.Verification.AuditedEvolution.History.append_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.AuditedEvolution.History.append_radius
