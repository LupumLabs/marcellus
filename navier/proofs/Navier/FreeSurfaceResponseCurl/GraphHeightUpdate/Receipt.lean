import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.EnergyWake
import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.WakeBand

/-! Receipt-bound height installation and one joined forced successor. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

open Aeneas Aeneas.Std
open Continuation GraphWindImpulse
open Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponseDetailSource
open Navier.FreeSurfaceResponseSource Capture
open NavierFreeSurfaceResponseDetailSource.free_surface.response (Prepared)
open Navier.Semantics FreeSurfaceHorizontalRealization
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

structure Run (first second : Prepared) where
  firstBelow : first.state.steps.val < U64.max
  secondBelow : second.state.steps.val < U64.max
  firstDomain : Meaning.Domain first.receipt
  secondDomain : Meaning.Domain second.receipt
  joined : JoinedStep (Feedback.admittedTrajectory firstDomain) (Feedback.admittedTrajectory secondDomain)

namespace Run

variable {first second : Prepared}

def firstTrajectory (run : Run first second) : Trajectory := Feedback.admittedTrajectory run.firstDomain
def secondTrajectory (run : Run first second) : Trajectory := Feedback.admittedTrajectory run.secondDomain

def firstEndpoint (run : Run first second) : Feedback.ImpulseEndpoint :=
  installedFirst run.firstTrajectory

def referenceEndpoint (run : Run first second) : Feedback.ImpulseEndpoint :=
  ⟨run.joined.retained.reference.endpoint, (Commit.endpointTime second.receipt).bits⟩

def carriedEndpoint (run : Run first second) : Feedback.ImpulseEndpoint :=
  ⟨run.joined.retained.carried.endpoint, (Commit.endpointTime second.receipt).bits⟩

def followingHeightDifference (run : Run first second) (x : Horizontal) : ℝ :=
  (Wake.surface run.secondTrajectory.parameters run.carriedEndpoint.state x -
    Wake.surface run.secondTrajectory.parameters run.referenceEndpoint.state x) +
      run.joined.generatedSurface x

def installEnergy (run : Run first second) : ℝ :=
  JoinedStep.retainedInstallEnergy run.firstTrajectory run.secondTrajectory +
    JoinedStep.generatedInstallEnergy run.firstTrajectory run.secondTrajectory

def followingEnergy (run : Run first second) : ℝ :=
  run.joined.retainedEndpointEnergy + run.joined.generatedEndpointEnergy

structure Valid (run : Run first second) : Prop where
  firstCommit : first.commit = Result.ok (first.receipt, Commit.committed first run.firstBelow)
  secondCommit : second.commit = Result.ok (second.receipt, Commit.committed second run.secondBelow)
  joinClock : (Commit.committed first run.firstBelow).state.time.bits = second.receipt.start.bits
  firstTime : run.firstEndpoint.timeWord = (Commit.committed first run.firstBelow).state.time.bits
  followingTime : run.referenceEndpoint.timeWord = (Commit.committed second run.secondBelow).state.time.bits ∧
    run.carriedEndpoint.timeWord = (Commit.committed second run.secondBelow).state.time.bits
  sameSlab : Wake.slab (sourceCell run.firstTrajectory) = Wake.slab (sourceCell run.secondTrajectory)
  sameLoadAtJoin : ∀ m, run.firstTrajectory.endLoad m = run.secondTrajectory.startLoad m
  committedReference : run.joined.retained.reference.old =
    Feedback.rationalState (wordState (Commit.committed first run.firstBelow).state.values)
  installedInitial : run.joined.retained.carried.old = run.firstEndpoint.state
  firstVelocity : run.firstEndpoint.velocity run.firstTrajectory.parameters run.firstTrajectory.order =
    run.firstTrajectory.velocity 1
  firstHeight : ∀ x, Wake.surface run.firstTrajectory.parameters run.firstEndpoint.state x -
    run.firstTrajectory.graph 1 x = retainedField run.firstTrajectory x
  fullSourceHeight : ∀ x, (Wake.surface run.firstTrajectory.parameters run.firstEndpoint.state x -
    run.firstTrajectory.graph 1 x) + generatedField run.firstTrajectory x = impulse run.firstTrajectory x
  forcedRows : ∀ (j : Fin 2) (m : Fin 3) (r : Fin 17) (ph : Fin 2),
    j.val < stageCount second.receipt.method → (sourceCell run.secondTrajectory).ActiveRow r →
    originalStageRow second.receipt run.secondDomain (Meaning.old second.receipt)
      (fun k => (run.joined.retained.reference.stages k).coefficients) m j r ph = 0 ∧
    originalStageRow second.receipt run.secondDomain
      (Meaning.old second.receipt +
        (Modal.bandInitial (retainedRational run.firstTrajectory) (retainedInverseRootTwo run.firstTrajectory)).coefficients)
      (fun k => (run.joined.retained.carried.stages k).coefficients) m j r ph = 0
  followingHeight : ∀ x, run.followingHeightDifference x =
    physicalHeight run.secondTrajectory.parameters run.joined.retainedHeightPhases x + run.joined.generatedSurface x
  energyNonincrease : run.followingEnergy ≤ run.installEnergy

/-- The accepted receipt contact identifies the first installed state and
the next original wind and operator. The height report denotes the exact
forced difference on the retained band plus the source-supported extension. -/
theorem successful_commit_height (run : Run first second) : run.Valid := by
  obtain ⟨firstCommit, firstBase, firstTime⟩ := sourceBase_of_commit first run.firstBelow
  obtain ⟨secondCommit, _, secondTime⟩ := sourceBase_of_commit second run.secondBelow
  let contact := run.joined.retained.contact
  refine {
    firstCommit := firstCommit
    secondCommit := secondCommit
    joinClock := firstTime.symm.trans contact.clock
    firstTime := firstTime
    followingTime := ⟨secondTime, secondTime⟩
    sameSlab := Wake.sourceSlab_contact contact run.firstTrajectory.admitted run.secondTrajectory.admitted
    sameLoadAtJoin := contact.joinLoad_eq
    committedReference := congrArg Feedback.rationalState firstBase
    installedInitial := rfl
    firstVelocity := installedFirst_velocity run.firstTrajectory
    firstHeight := installedFirst_height run.firstTrajectory
    fullSourceHeight := ?_
    forcedRows := run.joined.retained.original_rows run.secondDomain
    followingHeight := ?_
    energyNonincrease := add_le_add run.joined.retained_energy_nonincrease run.joined.generated_energy_nonincrease }
  · intro x
    rw [firstEndpoint, installedFirst_height, retainedField_add_generatedField]
  · intro x
    change run.joined.retainedSurface x + run.joined.generatedSurface x = _
    exact congrArg (fun y : ℝ => y + run.joined.generatedSurface x) (run.joined.retainedSurface_eq_phase x)

end Run
end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate
