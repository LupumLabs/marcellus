import Navier.Verification.GuardedReadyInstallation
import Navier.Endpoint.Trace

/-! Finite accepted private delays follow one stored-rate trajectory.
Paths retain the actual stage, consuming continuation history and final Ready call.
Edges require slab coherence for the derived Ready evidence; native/public effects,
absolute clock interpretation and physical-family agreement remain outer obligations.
-/

namespace Navier.Verification.GuardedReadyRun

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open reference.transport.periodic.audit.endpoint
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open reference.transport.periodic.audit.affine.time.guard
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open Navier.Verification.EpisodeProducer
open Navier.Verification.GuardedContinuationInvariant
open Navier.Verification.GuardedReadyAbsence
open Navier.Verification.GuardedReadyInstallation
open scoped NNReal

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

noncomputable section

/-- One actual successful private path, before its slab representation is supplied. -/
structure AcceptedPath (owner : EpisodeDelayOwner) where
  target : F64
  limitWord : Std.U64
  limit : EndpointLimit
  rhs : reference.rhs.AuditBudget
  afterRhs : reference.rhs.AuditBudget
  endpoint : EndpointBudget
  afterEndpoint : EndpointBudget
  staged : StagedEpisodeDelay
  stageBack : StageReturned → EpisodeDelayOwner
  manifest : Manifest
  request : DelayRequest
  pending : PendingGuardedDelay
  prepared : PreparedGuardedDelay
  budget : CellGuardBudget
  afterBudget : CellGuardBudget
  resumeBack : GuardedDelayProgress → PendingGuardedDelay
  bounded : manifest.count.val ≤ 64
  limit_origin : NavierArithmeticSource.reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit.from_bits
    limitWord = ok (.Ok limit)
  produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
    ok (.Ok staged, stageBack, afterRhs, afterEndpoint)
  history : History staged manifest request pending
  ready_returned : PendingGuardedDelay.resume pending budget = ok (.Ready prepared, resumeBack, afterBudget)

private theorem AcceptedPath.ready_installable {owner : EpisodeDelayOwner} (path : AcceptedPath owner) :
    ∃ ready : ReadyEvidence path.staged path.manifest path.prepared,
      PolygonConstruction.CoherentSlabs (analysisInput path.staged path.manifest path.prepared ready) →
        Nonempty (Installation owner path.staged path.manifest path.prepared ready path.limitWord
          path.rhs path.afterRhs path.endpoint path.afterEndpoint path.budget path.afterBudget
          path.stageBack path.resumeBack) :=
  history_ready_installation owner path.target path.limitWord path.limit path.rhs path.afterRhs
    path.endpoint path.afterEndpoint path.staged path.stageBack path.manifest path.request path.pending
    path.prepared path.budget path.afterBudget path.resumeBack path.bounded path.limit_origin
    path.produced path.history path.ready_returned

/-- Ready is derived from this path's finite actual continuation history. -/
def AcceptedPath.ready {owner : EpisodeDelayOwner} (path : AcceptedPath owner) :
    ReadyEvidence path.staged path.manifest path.prepared :=
  Classical.choose path.ready_installable

/-- Coherence concerns the derived Ready's copied slabs, not an independently supplied analysis. -/
structure AcceptedEdge (owner : EpisodeDelayOwner) where
  path : AcceptedPath owner
  coherent : PolygonConstruction.CoherentSlabs
    (analysisInput path.staged path.manifest path.prepared path.ready)

def AcceptedEdge.installation {owner : EpisodeDelayOwner} (edge : AcceptedEdge owner) :
    Installation owner edge.path.staged edge.path.manifest edge.path.prepared edge.path.ready edge.path.limitWord
      edge.path.rhs edge.path.afterRhs edge.path.endpoint edge.path.afterEndpoint edge.path.budget
      edge.path.afterBudget edge.path.stageBack edge.path.resumeBack :=
  Classical.choice ((Classical.choose_spec edge.path.ready_installable) edge.coherent)

/-- The next owner is the actual commit's two composed backward returns. -/
def AcceptedEdge.next {owner : EpisodeDelayOwner} (edge : AcceptedEdge owner) : EpisodeDelayOwner :=
  continuingOwner edge.path.stageBack edge.path.resumeBack edge.path.prepared edge.installation.remaining

def AcceptedEdge.ring {owner : EpisodeDelayOwner} (edge : AcceptedEdge owner) : Navier.Endpoint.Ring :=
  analysisRing edge.path.staged edge.path.manifest edge.path.prepared edge.path.ready

def AcceptedEdge.duration {owner : EpisodeDelayOwner} (edge : AcceptedEdge owner) : ℝ≥0 :=
  ⟨preparedDuration edge.path.prepared, by unfold preparedDuration; positivity⟩

def AcceptedEdge.charge {owner : EpisodeDelayOwner} (edge : AcceptedEdge owner) : ℝ≥0 :=
  OwnedEndpoint.radius edge.path.staged.prepared.assessment

def elapsedValue (elapsed : reference.history.ElapsedTime) : ℝ := (denote elapsed : ℝ) / 2 ^ 1074

theorem AcceptedEdge.ring_matches {owner : EpisodeDelayOwner} (edge : AcceptedEdge owner) :
    Navier.Endpoint.Operator.Matches owner.physical.model edge.ring :=
  analysis_ring_matches owner edge.path.staged edge.path.manifest edge.path.prepared edge.path.ready
    edge.path.limitWord edge.path.rhs edge.path.afterRhs edge.path.endpoint edge.path.afterEndpoint
    edge.installation.endpoint_evidence

theorem AcceptedEdge.common_ring {owner : EpisodeDelayOwner} (edge : AcceptedEdge owner)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches owner.physical.model ring) :
    edge.ring = ring :=
  Navier.Endpoint.Operator.matches_unique edge.ring_matches matched

theorem AcceptedEdge.source_field {owner : EpisodeDelayOwner} (edge : AcceptedEdge owner) :
    EpisodeEndpoint.field edge.ring owner.physical.state =
      sourceState edge.path.staged edge.path.manifest edge.path.prepared edge.path.ready :=
  same_source_field owner edge.path.staged edge.path.manifest edge.path.prepared edge.path.ready
    edge.path.limitWord edge.path.rhs edge.path.afterRhs edge.path.endpoint edge.path.afterEndpoint
    edge.installation.endpoint_evidence

theorem AcceptedEdge.source_radius {owner : EpisodeDelayOwner} (edge : AcceptedEdge owner) :
    edge.path.staged.source.radius = owner.radius :=
  (staged_source_capture owner edge.path.target edge.path.limit edge.path.rhs edge.path.afterRhs
    edge.path.endpoint edge.path.afterEndpoint edge.path.staged edge.path.stageBack edge.path.produced).radius

theorem AcceptedEdge.source_elapsed {owner : EpisodeDelayOwner} (edge : AcceptedEdge owner) :
    edge.path.staged.source.elapsed = owner.elapsed :=
  (staged_source_capture owner edge.path.target edge.path.limit edge.path.rhs edge.path.afterRhs
    edge.path.endpoint edge.path.afterEndpoint edge.path.staged edge.path.stageBack edge.path.produced).elapsed

theorem AcceptedEdge.installed_state {owner : EpisodeDelayOwner} (edge : AcceptedEdge owner) :
    edge.next.physical.state = edge.path.staged.prepared.prepared.candidate :=
  edge.installation.installed_state

theorem AcceptedEdge.model_retained {owner : EpisodeDelayOwner} (edge : AcceptedEdge owner) :
    edge.next.physical.model = owner.physical.model := edge.installation.immutable_model

theorem AcceptedEdge.next_matches {owner : EpisodeDelayOwner} (edge : AcceptedEdge owner)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches owner.physical.model ring) :
    Navier.Endpoint.Operator.Matches edge.next.physical.model ring := by
  rw [edge.model_retained]
  exact matched

/-- The ledger is inherited from the actual incoming owner and adds only this report. -/
theorem AcceptedEdge.ledger {owner : EpisodeDelayOwner} (edge : AcceptedEdge owner) :
    PolygonMeaning.amountRadius edge.next.radius = PolygonMeaning.amountRadius owner.radius + edge.charge ∧
      elapsedValue edge.next.elapsed = elapsedValue owner.elapsed + edge.duration := by
  constructor
  · change PolygonMeaning.amountRadius
      (continuingOwner edge.path.stageBack edge.path.resumeBack edge.path.prepared edge.installation.remaining).radius = _
    rw [edge.installation.installed_radius, edge.installation.persistent_radius, edge.source_radius]
    rfl
  · change elapsedValue
      (continuingOwner edge.path.stageBack edge.path.resumeBack edge.path.prepared edge.installation.remaining).elapsed = _
    rw [edge.installation.installed_elapsed]
    exact edge.installation.persistent_elapsed.trans (by rw [edge.source_elapsed]; rfl)

/-- The installed budget consumes one accepted credit from this actual incoming owner. -/
theorem AcceptedEdge.accepted_paid {owner : EpisodeDelayOwner} (edge : AcceptedEdge owner) :
    edge.next.physical.budget.accepted.val + 1 = owner.physical.budget.accepted.val := by
  obtain ⟨_, _, _, _, _, allowance, _, _, snapshot_accepted, _, _, _⟩ :=
    stage_success_custody owner edge.path.target edge.path.limit edge.path.rhs edge.path.afterRhs
      edge.path.endpoint edge.path.afterEndpoint edge.path.staged edge.path.stageBack edge.path.produced
  have installed : edge.next.physical.budget = edge.path.staged.snapshot.delays := edge.installation.installed_budget
  rw [installed]
  exact snapshot_accepted.trans (congrArg (fun value : Std.U64 => value.val) allowance)

/-- Trace steps use the local endpoint charge, never the cumulative installed radius. -/
theorem AcceptedEdge.local_error {owner : EpisodeDelayOwner} (edge : AcceptedEdge owner) :
    Navier.Endpoint.distance (EpisodeEndpoint.field edge.ring edge.next.physical.state)
      (edge.ring.endpoint edge.duration (EpisodeEndpoint.field edge.ring owner.physical.state)) ≤ edge.charge := by
  have bound := retained_candidate_error owner edge.path.staged edge.path.manifest edge.path.prepared
    edge.path.ready edge.path.limitWord edge.path.rhs edge.path.afterRhs edge.path.endpoint edge.path.afterEndpoint
    edge.installation.endpoint_evidence
  rw [← edge.source_field] at bound
  rw [edge.installed_state]
  exact bound

def AcceptedEdge.toStep {owner : EpisodeDelayOwner} (edge : AcceptedEdge owner)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches owner.physical.model ring) :
    Navier.Endpoint.Step (EpisodeEndpoint.field ring owner.physical.state)
      (EpisodeEndpoint.field ring edge.next.physical.state) :=
  ⟨edge.duration, edge.charge, by
    have same := edge.common_ring ring matched
    subst ring
    exact edge.local_error⟩

/-- Every cons consumes precisely the computed owner returned by its preceding edge. -/
inductive Run : EpisodeDelayOwner → EpisodeDelayOwner → Type where
  | nil (source : EpisodeDelayOwner) : Run source source
  | cons {source target : EpisodeDelayOwner} (edge : AcceptedEdge source)
      (rest : Run edge.next target) : Run source target

def Run.length {source target : EpisodeDelayOwner} : Run source target → Nat
  | .nil _ => 0
  | .cons _ rest => rest.length + 1

def Run.elapsed {source target : EpisodeDelayOwner} : Run source target → ℝ≥0
  | .nil _ => 0
  | .cons edge rest => edge.duration + rest.elapsed

def Run.radius {source target : EpisodeDelayOwner} : Run source target → ℝ≥0
  | .nil _ => 0
  | .cons edge rest => edge.charge + rest.radius

theorem Run.model_retained {source target : EpisodeDelayOwner} (run : Run source target) :
    target.physical.model = source.physical.model := by
  induction run with
  | nil => rfl
  | cons edge rest ih => exact ih.trans edge.model_retained

theorem Run.target_matches {source target : EpisodeDelayOwner} (run : Run source target)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches source.physical.model ring) :
    Navier.Endpoint.Operator.Matches target.physical.model ring := by
  rw [run.model_retained]
  exact matched

def Run.toTrace {source target : EpisodeDelayOwner} (run : Run source target)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches source.physical.model ring) :
    Navier.Endpoint.Trace ring (EpisodeEndpoint.field ring source.physical.state)
      (EpisodeEndpoint.field ring target.physical.state) :=
  match run with
  | .nil _ => .nil _
  | .cons edge rest => .cons (edge.toStep ring matched) (rest.toTrace ring (edge.next_matches ring matched))

theorem Run.trace_elapsed {source target : EpisodeDelayOwner} (run : Run source target)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches source.physical.model ring) :
    (run.toTrace ring matched).elapsed = run.elapsed := by
  induction run with
  | nil => rfl
  | cons edge rest ih =>
    change edge.duration + (rest.toTrace ring (edge.next_matches ring matched)).elapsed = edge.duration + rest.elapsed
    rw [ih]

theorem Run.trace_radius {source target : EpisodeDelayOwner} (run : Run source target)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches source.physical.model ring) :
    (run.toTrace ring matched).radius = run.radius := by
  induction run with
  | nil => rfl
  | cons edge rest ih =>
    change edge.charge + (rest.toTrace ring (edge.next_matches ring matched)).radius = edge.charge + rest.radius
    rw [ih]

theorem Run.ledger {source target : EpisodeDelayOwner} (run : Run source target) :
    PolygonMeaning.amountRadius target.radius = PolygonMeaning.amountRadius source.radius + run.radius ∧
      elapsedValue target.elapsed = elapsedValue source.elapsed + run.elapsed := by
  induction run with
  | nil => simp only [radius, elapsed, NNReal.coe_zero, add_zero, and_self]
  | cons edge rest ih =>
    obtain ⟨radius, elapsed⟩ := edge.ledger
    constructor
    · rw [ih.1, radius]
      exact add_assoc _ _ _
    · rw [ih.2, elapsed]
      simp only [Run.elapsed, NNReal.coe_add, add_assoc]

/-- Every actual accepted edge spends one credit carried by the structurally linked owners. -/
theorem Run.accepted_paid {source target : EpisodeDelayOwner} (run : Run source target) :
    target.physical.budget.accepted.val + run.length = source.physical.budget.accepted.val := by
  induction run with
  | nil => simp only [length, Nat.add_zero]
  | cons edge rest ih =>
    have debit := edge.accepted_paid
    simp only [length]
    omega

theorem Run.accepted_bound {source target : EpisodeDelayOwner} (run : Run source target) :
    run.length ≤ source.physical.budget.accepted.val := by
  have debit := run.accepted_paid
  omega

theorem Run.trace_ledger {source target : EpisodeDelayOwner} (run : Run source target)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches source.physical.model ring) :
    PolygonMeaning.amountRadius target.radius =
        PolygonMeaning.amountRadius source.radius + (run.toTrace ring matched).radius ∧
      elapsedValue target.elapsed = elapsedValue source.elapsed + (run.toTrace ring matched).elapsed := by
  rw [run.trace_radius, run.trace_elapsed]
  exact run.ledger

/-- One initial compatible family evolves through all installed fields at exact accumulated time. -/
theorem Run.error {source target : EpisodeDelayOwner} (run : Run source target)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches source.physical.model ring)
    (initial : Navier.Endpoint.State ring)
    (compatible : Navier.Endpoint.distance (EpisodeEndpoint.field ring source.physical.state) initial ≤
      (PolygonMeaning.amountRadius source.radius : ℝ)) :
    Navier.Endpoint.distance (EpisodeEndpoint.field ring target.physical.state)
      (ring.endpoint run.elapsed initial) ≤ (PolygonMeaning.amountRadius target.radius : ℝ) := by
  have bound := (run.toTrace ring matched).propagates initial (PolygonMeaning.amountRadius source.radius) compatible
  rw [run.trace_elapsed, run.trace_radius] at bound
  rw [run.ledger.1, NNReal.coe_add]
  exact bound

/-- A nonempty run derives its initial ring from its first actual endpoint acquisition. -/
theorem Run.initial_ring {source target : EpisodeDelayOwner} (run : Run source target)
    (nonempty : 0 < run.length) :
    ∃ ring : Navier.Endpoint.Ring, Navier.Endpoint.Operator.Matches source.physical.model ring := by
  cases run with
  | nil => simp only [length, lt_self_iff_false] at nonempty
  | cons edge rest => exact ⟨edge.ring, edge.ring_matches⟩

/-- A cut selects an edge of this specific run after an arbitrary finite prefix. -/
inductive PrefixCut : {source target : EpisodeDelayOwner} →
    Run source target → (middle : EpisodeDelayOwner) → AcceptedEdge middle → Type where
  | head {source target : EpisodeDelayOwner} (edge : AcceptedEdge source) (rest : Run edge.next target) :
      PrefixCut (.cons edge rest) source edge
  | tail {source target middle : EpisodeDelayOwner} (first : AcceptedEdge source)
      (rest : Run first.next target) (edge : AcceptedEdge middle) (cut : PrefixCut rest middle edge) :
      PrefixCut (.cons first rest) middle edge

def PrefixCut.prefix {source target middle : EpisodeDelayOwner} {run : Run source target}
    {edge : AcceptedEdge middle} (cut : PrefixCut run middle edge) : Run source middle :=
  match cut with
  | .head _ _ => .nil _
  | .tail first _ _ prior => .cons first prior.prefix

def PrefixCut.elapsed {source target middle : EpisodeDelayOwner} {run : Run source target}
    {edge : AcceptedEdge middle} (cut : PrefixCut run middle edge) : ℝ≥0 := cut.prefix.elapsed

theorem PrefixCut.interval_within_run {source target middle : EpisodeDelayOwner} {run : Run source target}
    {edge : AcceptedEdge middle} (cut : PrefixCut run middle edge) :
    cut.elapsed + edge.duration ≤ run.elapsed := by
  induction cut with
  | head edge rest =>
    change 0 + edge.duration ≤ edge.duration + rest.elapsed
    simp only [zero_add, le_add_iff_nonneg_right, zero_le]
  | tail first rest edge prior ih =>
    change (first.duration + prior.elapsed) + edge.duration ≤ first.duration + rest.elapsed
    rw [add_assoc]
    exact add_le_add (le_refl first.duration) ih

/-- Each original occurrence separates the same family throughout its closed prefix-offset interval. -/
theorem Run.declared_at_cut {source target : EpisodeDelayOwner} (run : Run source target)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches source.physical.model ring)
    {middle : EpisodeDelayOwner} (edge : AcceptedEdge middle) (cut : PrefixCut run middle edge)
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
end Navier.Verification.GuardedReadyRun

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedPath

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedPath.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedPath.ready

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedEdge

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedEdge.installation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedEdge.installation

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedEdge.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedEdge.next

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedEdge.ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedEdge.ring

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedEdge.duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedEdge.duration

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedEdge.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedEdge.charge

/-- info: 'Navier.Verification.GuardedReadyRun.elapsedValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.elapsedValue

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedEdge.ring_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedEdge.ring_matches

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedEdge.common_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedEdge.common_ring

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedEdge.source_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedEdge.source_field

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedEdge.source_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedEdge.source_radius

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedEdge.source_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedEdge.source_elapsed

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedEdge.installed_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedEdge.installed_state

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedEdge.model_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedEdge.model_retained

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedEdge.next_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedEdge.next_matches

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedEdge.ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedEdge.ledger

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedEdge.local_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedEdge.local_error

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedEdge.toStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedEdge.toStep

/-- info: 'Navier.Verification.GuardedReadyRun.Run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.Run

/-- info: 'Navier.Verification.GuardedReadyRun.Run.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.Run.length

/-- info: 'Navier.Verification.GuardedReadyRun.Run.elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.Run.elapsed

/-- info: 'Navier.Verification.GuardedReadyRun.Run.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.Run.radius

/-- info: 'Navier.Verification.GuardedReadyRun.Run.model_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.Run.model_retained

/-- info: 'Navier.Verification.GuardedReadyRun.Run.target_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.Run.target_matches

/-- info: 'Navier.Verification.GuardedReadyRun.Run.toTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.Run.toTrace

/-- info: 'Navier.Verification.GuardedReadyRun.Run.trace_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.Run.trace_elapsed

/-- info: 'Navier.Verification.GuardedReadyRun.Run.trace_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.Run.trace_radius

/-- info: 'Navier.Verification.GuardedReadyRun.Run.ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.Run.ledger

/-- info: 'Navier.Verification.GuardedReadyRun.Run.trace_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.Run.trace_ledger

/-- info: 'Navier.Verification.GuardedReadyRun.Run.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.Run.error

/-- info: 'Navier.Verification.GuardedReadyRun.Run.initial_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.Run.initial_ring

/-- info: 'Navier.Verification.GuardedReadyRun.PrefixCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.PrefixCut

/-- info: 'Navier.Verification.GuardedReadyRun.PrefixCut.prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.PrefixCut.prefix

/-- info: 'Navier.Verification.GuardedReadyRun.PrefixCut.elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.PrefixCut.elapsed

/-- info: 'Navier.Verification.GuardedReadyRun.PrefixCut.interval_within_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.PrefixCut.interval_within_run

/-- info: 'Navier.Verification.GuardedReadyRun.Run.declared_at_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.Run.declared_at_cut

/-- info: 'Navier.Verification.GuardedReadyRun.AcceptedEdge.accepted_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.AcceptedEdge.accepted_paid

/-- info: 'Navier.Verification.GuardedReadyRun.Run.accepted_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.Run.accepted_paid

/-- info: 'Navier.Verification.GuardedReadyRun.Run.accepted_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRun.Run.accepted_bound
