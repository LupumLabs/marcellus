import Navier.Verification.GuardedReadyRun
import Navier.Endpoint.RemeshContact

/-! Export the old closed absence prefix from an actual accepted guarded delay. -/

namespace Navier.Verification.GuardedReadyRemesh

open Set NavierEpisodeProducerSource
open hybrid.reference_episode
open Navier.SourceProofs.Arithmetic
open Navier.Verification.GuardedReadyRun (AcceptedEdge elapsedValue)
open Navier.Verification.GuardedReadyAbsence (ready_original_cell)
open Navier.Verification.OwnedManifest (boundaryAt)
open Navier.Endpoint.RemeshContact (BelowBefore Bracket EpisodeHistory Family IsFirstSet Joint PrefixTransfer)

noncomputable section

variable [NavierSource.PublicTypes] {Physical : Type*}

/-- Read the owner's episode-clock history at a time relative to this edge. -/
def edgeState (owner : EpisodeDelayOwner) (history : EpisodeHistory Physical) (offset : ℝ) : Physical :=
  history.atOffset (elapsedValue owner.elapsed) offset

theorem edgeState_at_elapsed (owner : EpisodeDelayOwner) (history : EpisodeHistory Physical) (time : ℝ) :
    edgeState owner history (time - elapsedValue owner.elapsed) = history.state time :=
  history.atOffset_sub (elapsedValue owner.elapsed) time

variable [NavierSource.PublicOperations] {owner : EpisodeDelayOwner}

abbrev Label (edge : AcceptedEdge owner) := Fin edge.path.manifest.count.val

def cell (edge : AcceptedEdge owner) (label : Label edge) : Fin edge.ring.cells :=
  ⟨(boundaryAt edge.path.manifest label.val).cell.val,
    ready_original_cell edge.path.staged edge.path.manifest edge.path.prepared edge.path.ready label.val label.isLt⟩

def readGuard (edge : AcceptedEdge owner) (state : Navier.Endpoint.State edge.ring) (label : Label edge) : ℝ :=
  state (cell edge label) -
    PolygonCellGuard.wordValue (boundaryAt edge.path.manifest label.val).threshold.bits

/-- Preserve the original paid occurrence, exact threshold and physical duration. -/
def guard (edge : AcceptedEdge owner) (initial : Navier.Endpoint.State edge.ring)
    (label : Label edge) (time : ℝ) : ℝ :=
  readGuard edge (edge.ring.endpoint time initial) label

def Compatible (edge : AcceptedEdge owner) (initial : Navier.Endpoint.State edge.ring) : Prop :=
  Navier.Endpoint.distance (EpisodeEndpoint.field edge.ring owner.physical.state) initial ≤
    (PolygonMeaning.amountRadius owner.radius : ℝ)

theorem guard_continuous (edge : AcceptedEdge owner) (initial : Navier.Endpoint.State edge.ring)
    (label : Label edge) : Continuous (guard edge initial label) := by
  exact ((continuous_apply _).comp (continuous_iff_continuousAt.mpr fun t =>
    (edge.ring.endpoint_ode t initial).continuousAt)).sub continuous_const

theorem guard_below (edge : AcceptedEdge owner) {initial : Navier.Endpoint.State edge.ring}
    (compatible : Compatible edge initial) (label : Label edge) {time : ℝ}
    (within : time ∈ Icc 0 (edge.duration : ℝ)) : guard edge initial label time < 0 := by
  obtain ⟨c, same, below⟩ := edge.installation.declared label.val label.isLt
  have hcell : c = cell edge label := Fin.ext same
  subst c
  rw [Compatible, edge.source_field, ← edge.source_radius] at compatible
  exact sub_neg.mpr (below initial compatible time within)

/-- The local guard clock is translated by the actual owner's stored elapsed time. -/
theorem guard_below_at_elapsed (edge : AcceptedEdge owner) {initial : Navier.Endpoint.State edge.ring}
    (compatible : Compatible edge initial) (label : Label edge) {time : ℝ}
    (within : time ∈ Icc (elapsedValue owner.elapsed) (elapsedValue owner.elapsed + (edge.duration : ℝ))) :
    guard edge initial label (time - elapsedValue owner.elapsed) < 0 :=
  guard_below edge compatible label ⟨sub_nonneg.mpr within.1, (sub_le_iff_le_add').mpr within.2⟩

/-- The old state is a projection of the full trajectory. Its prescribed evolution
and inherited radius restrict only the closed interval at the owner's elapsed time. -/
def AdmittedHistory (edge : AcceptedEdge owner) (project : Physical → Navier.Endpoint.State edge.ring)
    (history : EpisodeHistory Physical) : Prop :=
  let initial := project (edgeState owner history 0)
  Compatible edge initial ∧
    ∀ offset ∈ Icc 0 (edge.duration : ℝ),
      project (edgeState owner history offset) = edge.ring.endpoint offset initial

theorem history_guard_eq (edge : AcceptedEdge owner) (project : Physical → Navier.Endpoint.State edge.ring)
    {history : EpisodeHistory Physical} (admitted : AdmittedHistory edge project history)
    (label : Label edge) {offset : ℝ} (within : offset ∈ Icc 0 (edge.duration : ℝ)) :
    readGuard edge (project (edgeState owner history offset)) label =
      guard edge (project (edgeState owner history 0)) label offset :=
  congrArg (fun state => readGuard edge state label) (admitted.2 offset within)

theorem history_guard_below (edge : AcceptedEdge owner) (project : Physical → Navier.Endpoint.State edge.ring)
    {history : EpisodeHistory Physical} (admitted : AdmittedHistory edge project history)
    (label : Label edge) {offset : ℝ} (within : offset ∈ Icc 0 (edge.duration : ℝ)) :
    readGuard edge (project (edgeState owner history offset)) label < 0 := by
  rw [history_guard_eq edge project admitted label within]
  exact guard_below edge admitted.1 label within

theorem history_guard_below_at_elapsed (edge : AcceptedEdge owner)
    (project : Physical → Navier.Endpoint.State edge.ring)
    {history : EpisodeHistory Physical} (admitted : AdmittedHistory edge project history)
    (label : Label edge) {time : ℝ}
    (within : time ∈ Icc (elapsedValue owner.elapsed) (elapsedValue owner.elapsed + (edge.duration : ℝ))) :
    readGuard edge (project (history.state time)) label < 0 := by
  rw [← edgeState_at_elapsed owner history time]
  exact history_guard_below edge project admitted label
    ⟨sub_nonneg.mpr within.1, (sub_le_iff_le_add').mpr within.2⟩

/-- Relative guard times begin at the owner's stored elapsed time. Family members
retain the entire episode trajectory and distinguish different continuations. -/
def edgeFamily (edge : AcceptedEdge owner) (project : Physical → Navier.Endpoint.State edge.ring)
    (reference : EpisodeHistory Physical) (admitted : AdmittedHistory edge project reference) :
    Family (EpisodeHistory Physical) (Label edge) edge.duration where
  members := {history | AdmittedHistory edge project history}
  reference := reference
  reference_mem := admitted
  guard := fun history label offset => readGuard edge (project (edgeState owner history offset)) label
  continuous := fun history member label =>
    (guard_continuous edge (project (edgeState owner history 0)) label).continuousOn.congr
      (fun _ within => history_guard_eq edge project member label within)
  initial := fun _ member label => history_guard_below edge project member label ⟨le_rfl, edge.duration.property⟩

theorem closed_edge_interval (edge : AcceptedEdge owner) (project : Physical → Navier.Endpoint.State edge.ring)
    (reference : EpisodeHistory Physical) (admitted : AdmittedHistory edge project reference) :
    let F := edgeFamily edge project reference admitted
    ∀ history ∈ F.members, ∀ label, ∀ offset ∈ Icc 0 (edge.duration : ℝ), F.guard history label offset < 0 :=
  fun _ member label _ within => history_guard_below edge project member label within

theorem closed_edge_interval_of_transfer (edge : AcceptedEdge owner)
    (project : Physical → Navier.Endpoint.State edge.ring)
    (reference : EpisodeHistory Physical) (admitted : AdmittedHistory edge project reference)
    {horizon : ℝ} {next : Family (EpisodeHistory Physical) (Label edge) horizon}
    (transfer : PrefixTransfer (edgeFamily edge project reference admitted) next) :
    ∀ x ∈ next.members, ∀ label, ∀ offset ∈ Icc 0 (edge.duration : ℝ), next.guard x label offset < 0 :=
  transfer.closed_prefix (closed_edge_interval edge project reference admitted)

/-- The registered episode family through the actual returned owner's cut. -/
structure EpisodePrefix (edge : AcceptedEdge owner) (project : Physical → Navier.Endpoint.State edge.ring)
    (prior : Family (EpisodeHistory Physical) (Label edge) (elapsedValue edge.next.elapsed)) : Prop where
  earlier : BelowBefore prior (elapsedValue owner.elapsed)
  admitted : ∀ history ∈ prior.members, AdmittedHistory edge project history
  readback : ∀ history ∈ prior.members, ∀ label,
    ∀ time ∈ Icc (elapsedValue owner.elapsed) (elapsedValue edge.next.elapsed),
      prior.guard history label time = readGuard edge (project (history.state time)) label

variable {edge : AcceptedEdge owner} {project : Physical → Navier.Endpoint.State edge.ring}
variable {prior : Family (EpisodeHistory Physical) (Label edge) (elapsedValue edge.next.elapsed)}

theorem EpisodePrefix.closed (registered : EpisodePrefix edge project prior) :
    ∀ history ∈ prior.members, ∀ label, ∀ time ∈ Icc 0 (elapsedValue edge.next.elapsed),
      prior.guard history label time < 0 := by
  intro history member label time within
  by_cases before : time < elapsedValue owner.elapsed
  · exact registered.earlier history member label time ⟨within.1, before⟩
  · have onEdge : time ∈ Icc (elapsedValue owner.elapsed)
        (elapsedValue edge.next.elapsed) := ⟨le_of_not_gt before, within.2⟩
    rw [registered.readback history member label time onEdge]
    apply history_guard_below_at_elapsed edge project (registered.admitted history member)
    simpa only [edge.ledger.2] using onEdge

/-- Isolate first contact on the very family that retained the registered episode
prefix. The closed accepted edge rules out contact at the returned owner's cut. -/
theorem EpisodePrefix.firstSet_after (registered : EpisodePrefix edge project prior)
    {horizon lower upper : ℝ} {next : Family (EpisodeHistory Physical) (Label edge) horizon}
    (transfer : PrefixTransfer prior next) {k : Label edge} {labels : Set (Label edge)}
    (lower_after_cut : elapsedValue edge.next.elapsed ≤ lower) (ordered : lower ≤ upper)
    (within_horizon : upper ≤ horizon)
    (left : ∀ history ∈ next.members, ∀ time ∈ Ico (elapsedValue edge.next.elapsed) lower,
      next.guard history k time < 0)
    (witness : ∀ history ∈ next.members, 0 ≤ next.guard history k upper)
    (joint : Joint next k labels (elapsedValue edge.next.elapsed) upper) :
    next.reference = prior.reference ∧
    ∀ history ∈ next.members, ∃ time ∈ Icc lower upper, elapsedValue edge.next.elapsed < time ∧
      IsFirstSet (next.guard history) labels time := by
  have closed := transfer.closed_prefix registered.closed
  have bracket : Bracket next k (elapsedValue edge.next.elapsed) lower upper :=
    ⟨transfer.cut_in.1, lower_after_cut, ordered, within_horizon,
      fun x member i time within => closed x member i time ⟨within.1, within.2.le⟩, left, witness⟩
  refine ⟨transfer.reference_eq, ?_⟩
  intro history member
  obtain ⟨time, within, hit⟩ := bracket.firstSet joint history member
  refine ⟨time, within, ?_, hit⟩
  by_contra! before
  exact (closed history member k time ⟨hit.after_origin, before⟩).ne (hit.contact k joint.includes)

end

end Navier.Verification.GuardedReadyRemesh
