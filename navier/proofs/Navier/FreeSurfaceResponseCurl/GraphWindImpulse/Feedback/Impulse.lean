import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Install
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Samples

/-! Both second covectors act on the same carried endpoint. Only their
common lid covector cancels from the weak momentum jump. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback

open Continuation Projection Wake
open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (Receipt)
open scoped Interval

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

abbrev Path.Solved (path : Path) (kick : Kick) : Prop :=
  let p := path.trajectory.parametersQ
  FitsNativeSolve p.density p.depth p.fundamental path.trajectory.order
    path.exactImpulse kick.rational kick.inverseRootTwo

theorem NativeSamples.solved_exact {path : Path} (native : NativeSamples path)
    (checked : native.Matches) (kick : Kick)
    (rows : FitsNativeSolve path.trajectory.parametersQ.density path.trajectory.parametersQ.depth
      path.trajectory.parametersQ.fundamental path.trajectory.order native.impulse
      kick.rational kick.inverseRootTwo) : path.Solved kick := by
  have loads : native.impulse = path.exactImpulse := funext (native.impulse_eq_exact checked)
  rw [loads] at rows
  exact rows

theorem Path.Solved.fitsImpulse {path : Path} {kick : Kick} (solved : path.Solved kick) :
    FitsImpulse path.trajectory.parametersQ.density path.trajectory.parametersQ.depth
      path.trajectory.parametersQ.fundamental path.trajectory.order path.sourceImpulse kick.rate := by
  let p := path.trajectory.parametersQ
  have exactRows := (FitsNativeSolve.fitsMassRows solved (mul_ne_zero p.density_pos.ne' p.depth_pos.ne')).fitsImpulse
  intro k active
  exact (exactRows k active).trans (path.exactImpulse_denotes k active)

variable {first : Receipt} {next : Trajectory} {a b : Rate}

def JoinedCell.loadDifference (joined : JoinedCell first next a b) : BasisIndex → ℝ :=
  joined.carried.sourceImpulse - joined.reference.sourceImpulse

theorem JoinedCell.loadDifference_graph_moments (joined : JoinedCell first next a b) (k : BasisIndex) :
    joined.loadDifference k = joined.carried.graphMoment k - joined.reference.graphMoment k := by
  change (joined.carried.graphMoment k - lidMoment next k 0) -
    (joined.reference.graphMoment k - lidMoment next k 0) = _
  ring

theorem JoinedCell.loadDifference_seconds (joined : JoinedCell first next a b) (k : BasisIndex) :
    joined.loadDifference k =
      ∫ t in startSeconds next..(startSeconds next + wordValue next.receipt.duration.bits.val),
        joined.carried.graphMean k ((t - startSeconds next) / next.duration) -
          joined.reference.graphMean k ((t - startSeconds next) / next.duration) := by
  rw [joined.loadDifference_graph_moments k]
  change (next.duration : ℝ) * (∫ θ in (0 : ℝ)..1, joined.carried.graphMean k θ) -
    (next.duration : ℝ) * (∫ θ in (0 : ℝ)..1, joined.reference.graphMean k θ) = _
  rw [← mul_sub, ← intervalIntegral.integral_sub ((joined.carried.graphMean_continuous k).intervalIntegrable _ _)
    ((joined.reference.graphMean_continuous k).intervalIntegrable _ _)]
  exact physicalSeconds next _

/-- Each kick is checked against the covector of its own dense path. Both
installs take the same carried second endpoint as input. -/
structure SecondKicks (joined : JoinedCell first next a b) where
  reference : Kick
  feedback : Kick
  referenceSolved : joined.reference.Solved reference
  feedbackSolved : joined.carried.Solved feedback

def SecondKicks.referenceEndpoint {joined : JoinedCell first next a b} (kicks : SecondKicks joined) :
    ImpulseEndpoint :=
  joined.beforeSecond.install kicks.reference

def SecondKicks.feedbackEndpoint {joined : JoinedCell first next a b} (kicks : SecondKicks joined) :
    ImpulseEndpoint :=
  joined.beforeSecond.install kicks.feedback

def SecondKicks.difference {joined : JoinedCell first next a b} (kicks : SecondKicks joined) : Kick :=
  kicks.feedback.sub kicks.reference

theorem SecondKicks.feedback_coefficients {joined : JoinedCell first next a b} (kicks : SecondKicks joined) :
    kicks.feedbackEndpoint.state.coefficients =
      kicks.referenceEndpoint.state.coefficients + kicks.difference.state.coefficients := by
  rw [SecondKicks.difference, ← joined.beforeSecond.install_difference kicks.feedback kicks.reference]
  change kicks.feedbackEndpoint.state.coefficients =
    kicks.referenceEndpoint.state.coefficients +
      (kicks.feedbackEndpoint.state.coefficients - kicks.referenceEndpoint.state.coefficients)
  abel

theorem SecondKicks.difference_fits {joined : JoinedCell first next a b} (kicks : SecondKicks joined) :
    FitsImpulse next.parametersQ.density next.parametersQ.depth next.parametersQ.fundamental
      next.order joined.loadDifference kicks.difference.rate := by
  simpa only [SecondKicks.difference, Kick.rate_sub, JoinedCell.loadDifference] using
    TrueArea.fitsImpulse_sub next.parametersQ next.order _ _ _ _
      kicks.feedbackSolved.fitsImpulse kicks.referenceSolved.fitsImpulse

/-- The physical rows hold against each retained test, on the original
reference slab, for the installed feedback-minus-reference velocity. -/
theorem SecondKicks.weak_difference {joined : JoinedCell first next a b} (kicks : SecondKicks joined)
    (k : BasisIndex) (active : next.active k) :
    massPair next.parameters (indexedBasis next.parameters k)
        (kicks.feedbackEndpoint.velocity next.parameters next.order) -
      massPair next.parameters (indexedBasis next.parameters k)
        (kicks.referenceEndpoint.velocity next.parameters next.order) = joined.loadDifference k := by
  have feedback := joined.beforeSecond.install_weak_jump kicks.feedback next.parametersQ next.order
    joined.carried.sourceImpulse kicks.feedbackSolved.fitsImpulse k active
  have reference := joined.beforeSecond.install_weak_jump kicks.reference next.parametersQ next.order
    joined.reference.sourceImpulse kicks.referenceSolved.fitsImpulse k active
  change _ - _ = joined.carried.sourceImpulse k - joined.reference.sourceImpulse k
  change massPair next.parameters (indexedBasis next.parameters k)
      (kicks.feedbackEndpoint.velocity next.parameters next.order) - _ = _ at feedback
  change massPair next.parameters (indexedBasis next.parameters k)
      (kicks.referenceEndpoint.velocity next.parameters next.order) - _ = _ at reference
  linarith only [feedback, reference]

theorem SecondKicks.source_energy {joined : JoinedCell first next a b} (kicks : SecondKicks joined) :
    (responseSlab next.parametersQ next.order).energy kicks.difference.state =
      impulseAction next.order joined.loadDifference kicks.difference.rate / 2 :=
  kicks.difference.energy_eq next.parametersQ next.order joined.loadDifference kicks.difference_fits

theorem SecondKicks.source_energy_pos {joined : JoinedCell first next a b} (kicks : SecondKicks joined)
    (nonzero : ∃ k, next.active k ∧ joined.loadDifference k ≠ 0) :
    0 < (responseSlab next.parametersQ next.order).energy kicks.difference.state := by
  rw [kicks.source_energy]
  exact impulse_self_energy_pos next.parameters _ _ _ rfl rfl rfl next.order _ _
    kicks.difference_fits nonzero

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback
