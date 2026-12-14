import Navier.Endpoint.GuardedEpisode
import Navier.Endpoint.RemeshContact

/-! Seed a first-contact record with an admitted guarded episode prefix. -/

namespace Navier.Endpoint.GuardedRemeshPrefix

open Set
open scoped NNReal
open RemeshContact (EpisodeHistory)

noncomputable section

variable {ring : Ring} {domain : Spatial.Domain} {Physical : Type*}

abbrev Label (policy : GuardedEpisode.Policy ring) := Fin policy.entries.length

def readGuard (policy : GuardedEpisode.Policy ring) (state : State ring) (label : Label policy) : ℝ :=
  let entry := policy.entries.get label
  state entry.cell - entry.threshold

/-- The registered cell observation on the analytic reference path, in physical time. -/
def guard (policy : GuardedEpisode.Policy ring) (reference : Hybrid.Cut ring domain)
    (label : Label policy) (time : ℝ) : ℝ :=
  readGuard policy (ring.endpoint time (GuardedEpisode.field reference)) label

theorem guard_continuous (policy : GuardedEpisode.Policy ring) (reference : Hybrid.Cut ring domain)
    (label : Label policy) : Continuous (guard policy reference label) :=
  ((continuous_apply _).comp (GuardedEpisode.field_extension reference).1).sub continuous_const

theorem guard_below_of_interval {policy : GuardedEpisode.Policy ring} {source : Hybrid.Cut ring domain}
    {grade : Hybrid.Grade} {family : GuardedEpisode.SourceFamily source grade} {duration : ℝ≥0}
    (evidence : GuardedEpisode.IntervalEvidence policy family duration) {reference : Hybrid.Cut ring domain}
    (member : reference ∈ family.members) (label : Label policy) {time : ℝ}
    (within : time ∈ Icc 0 (duration : ℝ)) : guard policy reference label time < 0 :=
  sub_neg.mpr (evidence.fields_below reference member time within _ (List.get_mem ..))

def AdmittedHistory {source : Hybrid.Cut ring domain} {grade : Hybrid.Grade}
    (family : GuardedEpisode.SourceFamily source grade) (duration : ℝ≥0)
    (origin : ℝ) (project : Physical → Hybrid.Cut ring domain)
    (history : EpisodeHistory Physical) : Prop :=
  let initial := project (history.atOffset origin 0)
  initial ∈ family.members ∧
    ∀ offset ∈ Icc 0 (duration : ℝ),
      GuardedEpisode.field (project (history.atOffset origin offset)) =
        ring.endpoint offset (GuardedEpisode.field initial)

theorem history_guard_eq {policy : GuardedEpisode.Policy ring} {source : Hybrid.Cut ring domain}
    {grade : Hybrid.Grade} {family : GuardedEpisode.SourceFamily source grade} {duration : ℝ≥0}
    {origin : ℝ} (project : Physical → Hybrid.Cut ring domain) {history : EpisodeHistory Physical}
    (admitted : AdmittedHistory family duration origin project history)
    (label : Label policy) {offset : ℝ} (within : offset ∈ Icc 0 (duration : ℝ)) :
    readGuard policy (GuardedEpisode.field (project (history.atOffset origin offset))) label =
      guard policy (project (history.atOffset origin 0)) label offset :=
  congrArg (fun state => readGuard policy state label) (admitted.2 offset within)

theorem history_guard_below {policy : GuardedEpisode.Policy ring} {source : Hybrid.Cut ring domain}
    {grade : Hybrid.Grade} {family : GuardedEpisode.SourceFamily source grade} {duration : ℝ≥0}
    (evidence : GuardedEpisode.IntervalEvidence policy family duration)
    {origin : ℝ} (project : Physical → Hybrid.Cut ring domain) {history : EpisodeHistory Physical}
    (admitted : AdmittedHistory family duration origin project history)
    (label : Label policy) {offset : ℝ} (within : offset ∈ Icc 0 (duration : ℝ)) :
    readGuard policy (GuardedEpisode.field (project (history.atOffset origin offset))) label < 0 := by
  rw [history_guard_eq project admitted label within]
  exact guard_below_of_interval evidence admitted.1 label within

/-- The old cut restricts the closed interval of a full trajectory at the declared
origin. Its relative guard uses the labels and thresholds of the admitted policy. -/
def edgeFamily {policy : GuardedEpisode.Policy ring} {source : Hybrid.Cut ring domain}
    {grade : Hybrid.Grade} {family : GuardedEpisode.SourceFamily source grade} {duration : ℝ≥0}
    (evidence : GuardedEpisode.IntervalEvidence policy family duration)
    (origin : ℝ) (project : Physical → Hybrid.Cut ring domain) (reference : EpisodeHistory Physical)
    (admitted : AdmittedHistory family duration origin project reference) :
    RemeshContact.Family (EpisodeHistory Physical) (Label policy) duration where
  members := {history | AdmittedHistory family duration origin project history}
  reference := reference
  reference_mem := admitted
  guard := fun history label offset =>
    readGuard policy (GuardedEpisode.field (project (history.atOffset origin offset))) label
  continuous := fun history member label =>
    (guard_continuous policy (project (history.atOffset origin 0)) label).continuousOn.congr
      (fun _ within => history_guard_eq project member label within)
  initial := fun _ member label => history_guard_below evidence project member label ⟨le_rfl, duration.property⟩

/-- The old checked evidence preserves absence even at the admitted join time. -/
theorem closed_edge_interval {policy : GuardedEpisode.Policy ring} {source : Hybrid.Cut ring domain}
    {grade : Hybrid.Grade} {family : GuardedEpisode.SourceFamily source grade} {duration : ℝ≥0}
    (evidence : GuardedEpisode.IntervalEvidence policy family duration)
    (origin : ℝ) (project : Physical → Hybrid.Cut ring domain) (reference : EpisodeHistory Physical)
    (admitted : AdmittedHistory family duration origin project reference) :
    let F := edgeFamily evidence origin project reference admitted
    ∀ x ∈ F.members, ∀ i, ∀ time ∈ Icc 0 (duration : ℝ), F.guard x i time < 0 :=
  fun _ member i _ within => history_guard_below evidence project member i within

theorem edge_below_before {policy : GuardedEpisode.Policy ring} {source : Hybrid.Cut ring domain}
    {grade : Hybrid.Grade} {family : GuardedEpisode.SourceFamily source grade} {duration : ℝ≥0}
    (evidence : GuardedEpisode.IntervalEvidence policy family duration)
    (origin : ℝ) (project : Physical → Hybrid.Cut ring domain) (reference : EpisodeHistory Physical)
    (admitted : AdmittedHistory family duration origin project reference) :
    RemeshContact.BelowBefore (edgeFamily evidence origin project reference admitted) duration :=
  fun x hx i time ht => closed_edge_interval evidence origin project reference admitted x hx i time ⟨ht.1, ht.2.le⟩

theorem closed_edge_interval_of_transfer {policy : GuardedEpisode.Policy ring} {source : Hybrid.Cut ring domain}
    {grade : Hybrid.Grade} {family : GuardedEpisode.SourceFamily source grade} {duration : ℝ≥0}
    (evidence : GuardedEpisode.IntervalEvidence policy family duration)
    (origin : ℝ) (project : Physical → Hybrid.Cut ring domain) (reference : EpisodeHistory Physical)
    (admitted : AdmittedHistory family duration origin project reference)
    {horizon : ℝ} {next : RemeshContact.Family (EpisodeHistory Physical) (Label policy) horizon}
    (transfer : RemeshContact.PrefixTransfer (edgeFamily evidence origin project reference admitted) next) :
    ∀ x ∈ next.members, ∀ i, ∀ t ∈ Icc 0 (duration : ℝ), next.guard x i t < 0 :=
  transfer.closed_prefix (closed_edge_interval evidence origin project reference admitted)

end

end Navier.Endpoint.GuardedRemeshPrefix
