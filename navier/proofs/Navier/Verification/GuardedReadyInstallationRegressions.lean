import Navier.Verification.GuardedReadyInstallation

/-! Association and inherited-error controls for the actual installation contract. -/

namespace Navier.Verification.GuardedReadyInstallationRegressions

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.reference_episode hybrid.reference_episode.guarded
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

variable [NavierSource.PublicTypes]
variable (owner : EpisodeDelayOwner) (staged : StagedEpisodeDelay)
variable (manifest : Manifest) (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared)
variable (limitWord : Std.U64) (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
variable (evidence : EpisodeEndpoint.Evidence owner staged limitWord rhs afterRhs endpoint afterEndpoint)

include evidence in
theorem wrong_source_excludes_same_report (other : NavierArithmeticSource.reference.rhs.Words)
    (different : other.source ≠ Adapter.words (alloc.vec.Vec.deref owner.physical.state.dissolved))
    (called : NavierArithmeticSource.reference.transport.periodic.audit.Audit.words
      staged.prepared.assessment.audit = ok other) : False := by
  have same : other = evidence.words := Result.ok.inj (called.symm.trans evidence.report_words)
  apply different
  rw [same]
  exact evidence.source_bits

include evidence in
theorem wrong_candidate_excludes_same_report (other : Slice Std.U64)
    (different : other ≠ Adapter.words (alloc.vec.Vec.deref staged.prepared.prepared.candidate.dissolved))
    (called : NavierArithmeticSource.reference.transport.periodic.audit.endpoint.EndpointReport.impl.candidate
      staged.prepared.assessment = ok other) : False := by
  exact different (Result.ok.inj (called.symm.trans evidence.candidate_bits))

include evidence in
theorem wrong_rates_exclude_same_guard_operator (other : periodic.PeriodicTransport)
    (different : other.right_rate.bits ≠ owner.physical.model.right_rate.bits ∨
      other.left_rate.bits ≠ owner.physical.model.left_rate.bits) :
    ¬Navier.Endpoint.Operator.Matches other (analysisRing staged manifest prepared ready) := by
  have original := analysis_ring_matches owner staged manifest prepared ready limitWord rhs afterRhs endpoint afterEndpoint evidence
  intro replaced
  rcases different with right | left
  · exact right (replaced.2.1.symm.trans original.2.1)
  · exact left (replaced.2.2.symm.trans original.2.2)

variable (budget afterBudget : CellGuardBudget) (stageBack : StageReturned → EpisodeDelayOwner)
variable (resumeBack : GuardedDelayProgress → PendingGuardedDelay)
variable (installation : Installation owner staged manifest prepared ready limitWord rhs afterRhs endpoint afterEndpoint
  budget afterBudget stageBack resumeBack)

/-- A different terminal analysis node remains different after committing the retained candidate. -/
theorem analysis_terminal_is_not_installed
    (different : EpisodeEndpoint.field (analysisRing staged manifest prepared ready) staged.prepared.prepared.candidate ≠
      PolygonMeaning.node (analysisInput staged manifest prepared ready) (analysisRing staged manifest prepared ready)
        ready.saved.slabs.val.length) :
    EpisodeEndpoint.field (analysisRing staged manifest prepared ready)
      (continuingOwner stageBack resumeBack prepared installation.remaining).physical.state ≠
      PolygonMeaning.node (analysisInput staged manifest prepared ready) (analysisRing staged manifest prepared ready)
        ready.saved.slabs.val.length := by
  rw [installation.installed_state]
  exact different

theorem positive_inherited_radius_cannot_reset_to_local
    (positive : 0 < (PolygonMeaning.amountRadius staged.source.radius : ℝ)) :
    (OwnedEndpoint.radius staged.prepared.assessment : ℝ) <
      (PolygonMeaning.amountRadius (continuingOwner stageBack resumeBack prepared installation.remaining).radius : ℝ) := by
  rw [installation.installed_radius, installation.persistent_radius, NNReal.coe_add]
  exact lt_add_of_pos_left _ positive

/-- A subsequent actual private producer call captures the already installed uncertainty. -/
theorem next_stage_inherits_installed_radius [NavierSource.PublicOperations]
    (target : F64) (limit : EndpointLimit)
    (nextRhs afterNextRhs : reference.rhs.AuditBudget) (nextEndpoint afterNextEndpoint : EndpointBudget)
    (nextStaged : StagedEpisodeDelay) (nextBack : StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage (continuingOwner stageBack resumeBack prepared installation.remaining)
      target limit nextRhs nextEndpoint = ok (.Ok nextStaged, nextBack, afterNextRhs, afterNextEndpoint)) :
    nextStaged.source.radius = staged.snapshot.radius := by
  obtain ⟨returned, captured⟩ := Navier.Verification.OwnedAnalysis.stage_source_radius
    (continuingOwner stageBack resumeBack prepared installation.remaining) target limit nextRhs afterNextRhs
      nextEndpoint afterNextEndpoint nextStaged nextBack actual
  exact captured.symm.trans (returned.trans installation.installed_radius)

end Navier.Verification.GuardedReadyInstallationRegressions

/-- info: 'Navier.Verification.GuardedReadyInstallationRegressions.wrong_source_excludes_same_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyInstallationRegressions.wrong_source_excludes_same_report
/-- info: 'Navier.Verification.GuardedReadyInstallationRegressions.wrong_candidate_excludes_same_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyInstallationRegressions.wrong_candidate_excludes_same_report
/-- info: 'Navier.Verification.GuardedReadyInstallationRegressions.wrong_rates_exclude_same_guard_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyInstallationRegressions.wrong_rates_exclude_same_guard_operator
/-- info: 'Navier.Verification.GuardedReadyInstallationRegressions.analysis_terminal_is_not_installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyInstallationRegressions.analysis_terminal_is_not_installed
/-- info: 'Navier.Verification.GuardedReadyInstallationRegressions.positive_inherited_radius_cannot_reset_to_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyInstallationRegressions.positive_inherited_radius_cannot_reset_to_local
/-- info: 'Navier.Verification.GuardedReadyInstallationRegressions.next_stage_inherits_installed_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyInstallationRegressions.next_stage_inherits_installed_radius
