import Navier.Verification.EpisodeCancellation
import Navier.Verification.GuardedReadyRun

/-! Mixed accepted and uncommitted private stages consume their exact returned owners.
Only accepted edges add stored-rate duration and local endpoint charge.
Accepted cuts retain their own manifests; canceled stages create no guard evidence.
Native/public effects, absolute clocks and physical agreement remain outer obligations.
-/

namespace Navier.Verification.GuardedExecution

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open Navier.Verification.EpisodeProducer
open Navier.Verification.EpisodeCancellation
open Navier.Verification.GuardedReadyAbsence
open Navier.Verification.GuardedReadyRun
open scoped NNReal

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

noncomputable section

/-- The installed accepted owner retains the attempt spent by its actual successful stage. -/
theorem accepted_attempt_paid {owner : EpisodeDelayOwner} (edge : AcceptedEdge owner) :
    edge.next.physical.budget.attempts.val + 1 = owner.physical.budget.attempts.val := by
  obtain ⟨_, _, _, _, _, _, source_delays, snapshot_attempts, _, _, _, _⟩ :=
    stage_success_custody owner edge.path.target edge.path.limit edge.path.rhs edge.path.afterRhs
      edge.path.endpoint edge.path.afterEndpoint edge.path.staged edge.path.stageBack edge.path.produced
  have installed : edge.next.physical.budget = edge.path.staged.snapshot.delays := edge.installation.installed_budget
  rw [installed, snapshot_attempts, source_delays]

/-- Each constructor consumes precisely the computed owner of its actual preceding stage. -/
inductive Execution : EpisodeDelayOwner → EpisodeDelayOwner → Type where
  | nil (source : EpisodeDelayOwner) : Execution source source
  | accepted {source target : EpisodeDelayOwner} (edge : AcceptedEdge source)
      (rest : Execution edge.next target) : Execution source target
  | canceled {source target : EpisodeDelayOwner} (stage : CanceledStage source)
      (rest : Execution stage.next target) : Execution source target

def Execution.length {source target : EpisodeDelayOwner} : Execution source target → Nat
  | .nil _ => 0
  | .accepted _ rest => rest.length + 1
  | .canceled _ rest => rest.length + 1

def Execution.acceptedCount {source target : EpisodeDelayOwner} : Execution source target → Nat
  | .nil _ => 0
  | .accepted _ rest => rest.acceptedCount + 1
  | .canceled _ rest => rest.acceptedCount

def Execution.canceledCount {source target : EpisodeDelayOwner} : Execution source target → Nat
  | .nil _ => 0
  | .accepted _ rest => rest.canceledCount
  | .canceled _ rest => rest.canceledCount + 1

def Execution.elapsed {source target : EpisodeDelayOwner} : Execution source target → ℝ≥0
  | .nil _ => 0
  | .accepted edge rest => edge.duration + rest.elapsed
  | .canceled _ rest => rest.elapsed

def Execution.radius {source target : EpisodeDelayOwner} : Execution source target → ℝ≥0
  | .nil _ => 0
  | .accepted edge rest => edge.charge + rest.radius
  | .canceled _ rest => rest.radius

theorem Execution.counts {source target : EpisodeDelayOwner} (execution : Execution source target) :
    execution.length = execution.acceptedCount + execution.canceledCount := by
  induction execution with
  | nil => rfl
  | accepted edge rest ih => simp only [length, acceptedCount, canceledCount]; omega
  | canceled stage rest ih => simp only [length, acceptedCount, canceledCount]; omega

/-- Actual linked owners account for every spent attempt and only committed accepted credits. -/
theorem Execution.resources {source target : EpisodeDelayOwner} (execution : Execution source target) :
    target.physical.budget.attempts.val + execution.length = source.physical.budget.attempts.val ∧
      target.physical.budget.accepted.val + execution.acceptedCount = source.physical.budget.accepted.val := by
  induction execution with
  | nil => simp only [length, acceptedCount, Nat.add_zero, and_self]
  | accepted edge rest ih =>
    have attempt := accepted_attempt_paid edge
    have accepted := edge.accepted_paid
    simp only [length, acceptedCount]
    constructor <;> omega
  | canceled stage rest ih =>
    have attempt := stage.attempt_paid
    have accepted := congrArg (fun value : Std.U64 => value.val) stage.accepted_retained
    simp only [length, acceptedCount]
    constructor <;> omega

theorem Execution.attempt_bound {source target : EpisodeDelayOwner} (execution : Execution source target) :
    execution.length ≤ source.physical.budget.attempts.val := by
  have paid := execution.resources.1
  omega

theorem Execution.accepted_bound {source target : EpisodeDelayOwner} (execution : Execution source target) :
    execution.acceptedCount ≤ source.physical.budget.accepted.val := by
  have paid := execution.resources.2
  omega

theorem Execution.model_retained {source target : EpisodeDelayOwner} (execution : Execution source target) :
    target.physical.model = source.physical.model := by
  induction execution with
  | nil => rfl
  | accepted edge rest ih => exact ih.trans edge.model_retained
  | canceled stage rest ih => exact ih.trans stage.model_retained

theorem Execution.target_matches {source target : EpisodeDelayOwner} (execution : Execution source target)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches source.physical.model ring) :
    Navier.Endpoint.Operator.Matches target.physical.model ring := by
  rw [execution.model_retained]
  exact matched

def Execution.toTrace {source target : EpisodeDelayOwner} (execution : Execution source target)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches source.physical.model ring) :
    Navier.Endpoint.Trace ring (EpisodeEndpoint.field ring source.physical.state)
      (EpisodeEndpoint.field ring target.physical.state) :=
  match execution with
  | .nil _ => .nil _
  | .accepted edge rest => .cons (edge.toStep ring matched) (rest.toTrace ring (edge.next_matches ring matched))
  | .canceled stage rest => .cons (stage.toStep ring) (rest.toTrace ring (stage.next_matches ring matched))

theorem Execution.trace_elapsed {source target : EpisodeDelayOwner} (execution : Execution source target)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches source.physical.model ring) :
    (execution.toTrace ring matched).elapsed = execution.elapsed := by
  induction execution with
  | nil => rfl
  | accepted edge rest ih =>
    change edge.duration + (rest.toTrace ring (edge.next_matches ring matched)).elapsed = edge.duration + rest.elapsed
    rw [ih]
  | canceled stage rest ih =>
    change 0 + (rest.toTrace ring (stage.next_matches ring matched)).elapsed = rest.elapsed
    rw [zero_add, ih]

theorem Execution.trace_radius {source target : EpisodeDelayOwner} (execution : Execution source target)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches source.physical.model ring) :
    (execution.toTrace ring matched).radius = execution.radius := by
  induction execution with
  | nil => rfl
  | accepted edge rest ih =>
    change edge.charge + (rest.toTrace ring (edge.next_matches ring matched)).radius = edge.charge + rest.radius
    rw [ih]
  | canceled stage rest ih =>
    change 0 + (rest.toTrace ring (stage.next_matches ring matched)).radius = rest.radius
    rw [zero_add, ih]

theorem Execution.ledger {source target : EpisodeDelayOwner} (execution : Execution source target) :
    PolygonMeaning.amountRadius target.radius = PolygonMeaning.amountRadius source.radius + execution.radius ∧
      elapsedValue target.elapsed = elapsedValue source.elapsed + execution.elapsed := by
  induction execution with
  | nil => simp only [radius, elapsed, NNReal.coe_zero, add_zero, and_self]
  | accepted edge rest ih =>
    obtain ⟨radius, elapsed⟩ := edge.ledger
    constructor
    · rw [ih.1, radius]
      exact add_assoc _ _ _
    · rw [ih.2, elapsed]
      simp only [Execution.elapsed, NNReal.coe_add, add_assoc]
  | canceled stage rest ih =>
    constructor
    · simpa only [Execution.radius, stage.radius_retained] using ih.1
    · simpa only [Execution.elapsed, stage.elapsed_retained] using ih.2

theorem Execution.trace_ledger {source target : EpisodeDelayOwner} (execution : Execution source target)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches source.physical.model ring) :
    PolygonMeaning.amountRadius target.radius =
        PolygonMeaning.amountRadius source.radius + (execution.toTrace ring matched).radius ∧
      elapsedValue target.elapsed = elapsedValue source.elapsed + (execution.toTrace ring matched).elapsed := by
  rw [execution.trace_radius, execution.trace_elapsed]
  exact execution.ledger

/-- One compatible initial family follows the same trajectory through accepted and canceled stages. -/
theorem Execution.error {source target : EpisodeDelayOwner} (execution : Execution source target)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches source.physical.model ring)
    (initial : Navier.Endpoint.State ring)
    (compatible : Navier.Endpoint.distance (EpisodeEndpoint.field ring source.physical.state) initial ≤
      (PolygonMeaning.amountRadius source.radius : ℝ)) :
    Navier.Endpoint.distance (EpisodeEndpoint.field ring target.physical.state)
      (ring.endpoint execution.elapsed initial) ≤ (PolygonMeaning.amountRadius target.radius : ℝ) := by
  have bound := (execution.toTrace ring matched).propagates initial (PolygonMeaning.amountRadius source.radius) compatible
  rw [execution.trace_elapsed, execution.trace_radius] at bound
  rw [execution.ledger.1, NNReal.coe_add]
  exact bound

/-- The first actual stage supplies admission even when every stage is subsequently canceled. -/
theorem Execution.initial_ring {source target : EpisodeDelayOwner} (execution : Execution source target)
    (nonempty : 0 < execution.length) :
    ∃ ring : Navier.Endpoint.Ring, Navier.Endpoint.Operator.Matches source.physical.model ring := by
  cases execution with
  | nil => simp only [length, lt_self_iff_false] at nonempty
  | accepted edge rest => exact ⟨edge.ring, edge.ring_matches⟩
  | canceled stage rest => exact ⟨stage.ring, stage.ring_matches⟩

theorem Execution.canceled_only {source target : EpisodeDelayOwner} (execution : Execution source target)
    (none : execution.acceptedCount = 0) :
    execution.elapsed = 0 ∧ execution.radius = 0 ∧ target.physical.state = source.physical.state := by
  induction execution with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | accepted edge rest ih => simp only [acceptedCount] at none; omega
  | canceled stage rest ih =>
    obtain ⟨elapsed, radius, state⟩ := ih none
    exact ⟨elapsed, radius, state.trans stage.state_retained⟩

/-- An accepted edge is selected after any actual mixed prefix of this specific execution. -/
inductive AcceptedCut : {source target : EpisodeDelayOwner} →
    Execution source target → (middle : EpisodeDelayOwner) → AcceptedEdge middle → Type where
  | head {source target : EpisodeDelayOwner} (edge : AcceptedEdge source) (rest : Execution edge.next target) :
      AcceptedCut (.accepted edge rest) source edge
  | afterAccepted {source target middle : EpisodeDelayOwner} (first : AcceptedEdge source)
      (rest : Execution first.next target) (edge : AcceptedEdge middle) (cut : AcceptedCut rest middle edge) :
      AcceptedCut (.accepted first rest) middle edge
  | afterCanceled {source target middle : EpisodeDelayOwner} (first : CanceledStage source)
      (rest : Execution first.next target) (edge : AcceptedEdge middle) (cut : AcceptedCut rest middle edge) :
      AcceptedCut (.canceled first rest) middle edge

def AcceptedCut.prefix {source target middle : EpisodeDelayOwner} {execution : Execution source target}
    {edge : AcceptedEdge middle} (cut : AcceptedCut execution middle edge) : Execution source middle :=
  match cut with
  | .head _ _ => .nil _
  | .afterAccepted first _ _ prior => .accepted first prior.prefix
  | .afterCanceled first _ _ prior => .canceled first prior.prefix

def AcceptedCut.elapsed {source target middle : EpisodeDelayOwner} {execution : Execution source target}
    {edge : AcceptedEdge middle} (cut : AcceptedCut execution middle edge) : ℝ≥0 := cut.prefix.elapsed

theorem AcceptedCut.accepted_present {source target middle : EpisodeDelayOwner} {execution : Execution source target}
    {edge : AcceptedEdge middle} (cut : AcceptedCut execution middle edge) : 0 < execution.acceptedCount := by
  induction cut with
  | head edge rest => simp only [Execution.acceptedCount]; omega
  | afterAccepted first rest edge prior ih => simp only [Execution.acceptedCount]; omega
  | afterCanceled first rest edge prior ih => exact ih

theorem AcceptedCut.interval_within_execution {source target middle : EpisodeDelayOwner}
    {execution : Execution source target} {edge : AcceptedEdge middle} (cut : AcceptedCut execution middle edge) :
    cut.elapsed + edge.duration ≤ execution.elapsed := by
  induction cut with
  | head edge rest =>
    change 0 + edge.duration ≤ edge.duration + rest.elapsed
    simp only [zero_add, le_add_iff_nonneg_right, zero_le]
  | afterAccepted first rest edge prior ih =>
    change (first.duration + prior.elapsed) + edge.duration ≤ first.duration + rest.elapsed
    rw [add_assoc]
    exact add_le_add (le_refl first.duration) ih
  | afterCanceled first rest edge prior ih => exact ih

/-- Every selected accepted occurrence separates the original family on both closed prefix cuts. -/
theorem Execution.declared_at_cut {source target : EpisodeDelayOwner} (execution : Execution source target)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches source.physical.model ring)
    {middle : EpisodeDelayOwner} (edge : AcceptedEdge middle) (cut : AcceptedCut execution middle edge)
    (entry : Nat) (inside : entry < edge.path.manifest.count.val) :
    ∃ cell : Fin ring.cells, cell.val = (OwnedManifest.boundaryAt edge.path.manifest entry).cell.val ∧
      ∀ initial : Navier.Endpoint.State ring,
        Navier.Endpoint.distance (EpisodeEndpoint.field ring source.physical.state) initial ≤
          (PolygonMeaning.amountRadius source.radius : ℝ) →
        ∀ time ∈ Set.Icc (cut.elapsed : ℝ) ((cut.elapsed + edge.duration : ℝ≥0) : ℝ),
          ring.endpoint time initial cell < PolygonCellGuard.wordValue
            (OwnedManifest.boundaryAt edge.path.manifest entry).threshold.bits := by
  have current := cut.prefix.target_matches ring matched
  have same := edge.common_ring ring current
  subst ring
  obtain ⟨cell, original, below⟩ := edge.installation.declared entry inside
  refine ⟨cell, original, ?_⟩
  intro initial compatible time within
  have incoming : Navier.Endpoint.distance
      (sourceState edge.path.staged edge.path.manifest edge.path.prepared edge.path.ready)
      (edge.ring.endpoint cut.elapsed initial) ≤ (PolygonMeaning.amountRadius edge.path.staged.source.radius : ℝ) := by
    rw [← edge.source_field, edge.source_radius]
    exact cut.prefix.error edge.ring matched initial compatible
  have local_time : time - (cut.elapsed : ℝ) ∈ Set.Icc 0 (preparedDuration edge.path.prepared) := by
    change 0 ≤ time - (cut.elapsed : ℝ) ∧ time - (cut.elapsed : ℝ) ≤ (edge.duration : ℝ)
    have upper := within.2
    rw [NNReal.coe_add] at upper
    constructor <;> linarith [within.1]
  have separated := below (edge.ring.endpoint cut.elapsed initial) incoming
    (time - (cut.elapsed : ℝ)) local_time
  change edge.ring.endpoint (time - (cut.elapsed : ℝ))
    (edge.ring.endpoint cut.elapsed initial) cell < _ at separated
  rw [← edge.ring.endpoint_add] at separated
  have clock : (cut.elapsed : ℝ) + (time - (cut.elapsed : ℝ)) = time := by ring
  rw [clock] at separated
  exact separated

end
end Navier.Verification.GuardedExecution

/-- info: 'Navier.Verification.GuardedExecution.accepted_attempt_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.accepted_attempt_paid

/-- info: 'Navier.Verification.GuardedExecution.Execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution

/-- info: 'Navier.Verification.GuardedExecution.Execution.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.length

/-- info: 'Navier.Verification.GuardedExecution.Execution.acceptedCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.acceptedCount

/-- info: 'Navier.Verification.GuardedExecution.Execution.canceledCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.canceledCount

/-- info: 'Navier.Verification.GuardedExecution.Execution.elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.elapsed

/-- info: 'Navier.Verification.GuardedExecution.Execution.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.radius

/-- info: 'Navier.Verification.GuardedExecution.Execution.counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.counts

/-- info: 'Navier.Verification.GuardedExecution.Execution.resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.resources

/-- info: 'Navier.Verification.GuardedExecution.Execution.attempt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.attempt_bound

/-- info: 'Navier.Verification.GuardedExecution.Execution.accepted_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.accepted_bound

/-- info: 'Navier.Verification.GuardedExecution.Execution.model_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.model_retained

/-- info: 'Navier.Verification.GuardedExecution.Execution.target_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.target_matches

/-- info: 'Navier.Verification.GuardedExecution.Execution.toTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.toTrace

/-- info: 'Navier.Verification.GuardedExecution.Execution.trace_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.trace_elapsed

/-- info: 'Navier.Verification.GuardedExecution.Execution.trace_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.trace_radius

/-- info: 'Navier.Verification.GuardedExecution.Execution.ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.ledger

/-- info: 'Navier.Verification.GuardedExecution.Execution.trace_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.trace_ledger

/-- info: 'Navier.Verification.GuardedExecution.Execution.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.error

/-- info: 'Navier.Verification.GuardedExecution.Execution.initial_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.initial_ring

/-- info: 'Navier.Verification.GuardedExecution.Execution.canceled_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.canceled_only

/-- info: 'Navier.Verification.GuardedExecution.AcceptedCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.AcceptedCut

/-- info: 'Navier.Verification.GuardedExecution.AcceptedCut.prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.AcceptedCut.prefix

/-- info: 'Navier.Verification.GuardedExecution.AcceptedCut.elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.AcceptedCut.elapsed

/-- info: 'Navier.Verification.GuardedExecution.AcceptedCut.accepted_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.AcceptedCut.accepted_present

/-- info: 'Navier.Verification.GuardedExecution.AcceptedCut.interval_within_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.AcceptedCut.interval_within_execution

/-- info: 'Navier.Verification.GuardedExecution.Execution.declared_at_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecution.Execution.declared_at_cut
