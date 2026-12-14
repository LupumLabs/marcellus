import Navier.Verification.GuardedReadyRun

/-! Cut association and persistent-ledger controls for actual accepted private runs. -/

namespace Navier.Verification.GuardedReadyRunRegressions

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.reference_episode hybrid.reference_episode.guarded
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open Navier.Verification.GuardedReadyAbsence
open Navier.Verification.GuardedReadyRun
open scoped NNReal

set_option autoImplicit false

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

/-- A handoff with another native field cannot be the owner consumed by the next cons. -/
theorem wrong_middle_owner_excludes_composition {source : EpisodeDelayOwner}
    (first : AcceptedEdge source) (wrong : EpisodeDelayOwner)
    (different : wrong.physical.state ≠ first.path.staged.prepared.prepared.candidate) :
    wrong ≠ first.next := by
  intro replaced
  exact different ((congrArg (fun owner : EpisodeDelayOwner => owner.physical.state) replaced).trans
    first.installed_state)

/-- A replacement with different ordered rates cannot be this run's common ring. -/
theorem changed_ordered_rates_exclude_common_ring {source target : EpisodeDelayOwner}
    (run : Run source target) (ring : Navier.Endpoint.Ring)
    (matched : Navier.Endpoint.Operator.Matches source.physical.model ring)
    (replacement : periodic.PeriodicTransport)
    (different : replacement.right_rate.bits ≠ target.physical.model.right_rate.bits ∨
      replacement.left_rate.bits ≠ target.physical.model.left_rate.bits) :
    ¬Navier.Endpoint.Operator.Matches replacement ring := by
  have original := run.target_matches ring matched
  intro replaced
  rcases different with right | left
  · exact right (replaced.2.1.symm.trans original.2.1)
  · exact left (replaced.2.2.symm.trans original.2.2)

/-- The outgoing cut field remains the retained candidate even when the analysis terminates elsewhere. -/
theorem analysis_terminal_cannot_replace_cut_field {source : EpisodeDelayOwner} (edge : AcceptedEdge source)
    (different : EpisodeEndpoint.field edge.ring edge.path.staged.prepared.prepared.candidate ≠
      PolygonMeaning.node (analysisInput edge.path.staged edge.path.manifest edge.path.prepared edge.path.ready)
        edge.ring edge.path.ready.saved.slabs.val.length) :
    EpisodeEndpoint.field edge.ring edge.next.physical.state ≠
      PolygonMeaning.node (analysisInput edge.path.staged edge.path.manifest edge.path.prepared edge.path.ready)
        edge.ring edge.path.ready.saved.slabs.val.length := by
  rw [edge.installed_state]
  exact different

theorem positive_initial_radius_cannot_reset_to_local_sum {source target : EpisodeDelayOwner}
    (run : Run source target) (positive : 0 < (PolygonMeaning.amountRadius source.radius : ℝ)) :
    (run.radius : ℝ) < (PolygonMeaning.amountRadius target.radius : ℝ) := by
  rw [run.ledger.1, NNReal.coe_add]
  exact lt_add_of_pos_left _ positive

theorem positive_initial_elapsed_cannot_restart_at_zero {source target : EpisodeDelayOwner}
    (run : Run source target) (positive : 0 < elapsedValue source.elapsed) :
    (run.elapsed : ℝ) < elapsedValue target.elapsed := by
  rw [run.ledger.2]
  exact lt_add_of_pos_left _ positive

/-- Two actual accepted edges count inherited uncertainty once and add only their local reports. -/
theorem two_edge_ledger_uses_local_charges {source : EpisodeDelayOwner}
    (first : AcceptedEdge source) (second : AcceptedEdge first.next) :
    PolygonMeaning.amountRadius second.next.radius =
        PolygonMeaning.amountRadius source.radius + first.charge + second.charge ∧
      (Run.cons first (Run.cons second (.nil second.next))).radius = first.charge + second.charge := by
  constructor
  · rw [second.ledger.1, first.ledger.1]
  · simp only [Run.radius, add_zero]

theorem exhausted_initial_credit_excludes_nonempty_run {source target : EpisodeDelayOwner}
    (run : Run source target) (exhausted : source.physical.budget.accepted.val = 0)
    (nonempty : 0 < run.length) : False := by
  have bounded := run.accepted_bound
  omega

end Navier.Verification.GuardedReadyRunRegressions

/-- info: 'Navier.Verification.GuardedReadyRunRegressions.wrong_middle_owner_excludes_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRunRegressions.wrong_middle_owner_excludes_composition

/-- info: 'Navier.Verification.GuardedReadyRunRegressions.changed_ordered_rates_exclude_common_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRunRegressions.changed_ordered_rates_exclude_common_ring

/-- info: 'Navier.Verification.GuardedReadyRunRegressions.analysis_terminal_cannot_replace_cut_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRunRegressions.analysis_terminal_cannot_replace_cut_field

/-- info: 'Navier.Verification.GuardedReadyRunRegressions.positive_initial_radius_cannot_reset_to_local_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRunRegressions.positive_initial_radius_cannot_reset_to_local_sum

/-- info: 'Navier.Verification.GuardedReadyRunRegressions.positive_initial_elapsed_cannot_restart_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRunRegressions.positive_initial_elapsed_cannot_restart_at_zero

/-- info: 'Navier.Verification.GuardedReadyRunRegressions.two_edge_ledger_uses_local_charges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRunRegressions.two_edge_ledger_uses_local_charges

/-- info: 'Navier.Verification.GuardedReadyRunRegressions.exhausted_initial_credit_excludes_nonempty_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyRunRegressions.exhausted_initial_credit_excludes_nonempty_run
