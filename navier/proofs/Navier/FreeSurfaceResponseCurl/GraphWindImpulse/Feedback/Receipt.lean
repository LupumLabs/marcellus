import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Bounds
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Impulse
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Suffix

/-! Receipt-bound verification of two cubic kicks. Exact stage residuals
check the original wind solves and the homogeneous suffix. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback

open Continuation Projection Wake
open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (Receipt Sector)
open Navier.FreeSurfaceResponseDetailSource
open NavierFreeSurfaceResponseDetailSource.free_surface.response (Prepared)
open Navier.FreeSurfaceResponseSource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def admittedTrajectory {receipt : Receipt} (domain : Meaning.Domain receipt) : Trajectory :=
  ⟨receipt, Meaning.Domain.parameters (self := receipt) domain, Meaning.Domain.duration (self := receipt) domain⟩

def beforeFirst (c : Trajectory) : ImpulseEndpoint :=
  ⟨rationalState (sourceBase c.receipt), (Commit.endpointTime c.receipt).bits⟩

theorem beforeFirst_velocity (c : Trajectory) :
    (beforeFirst c).velocity c.parameters c.order = c.velocity 1 := by
  rw [ImpulseEndpoint.velocity, beforeFirst, ← coefficientRate_split, rationalState_coefficients,
    TrueArea.sourceBase_coefficientRate, realRate_rationalRate, c.velocity_endpoint]
  rfl

theorem beforeFirst_surface (c : Trajectory) :
    surface c.parameters (beforeFirst c).state = c.graph 1 := by
  change surface c.parameters (rationalState (sourceBase c.receipt)) = c.graph 1
  rw [show rationalState (sourceBase c.receipt) = (Path.stored c).endpoint from (Path.stored_endpoint c).symm]
  exact (Path.stored c).graph_endpoint.symm.trans (Path.stored_graph c 1)

/-- Inputs to the two-kick experiment. The three mass solves use exact
covectors, the stage solves use row residuals, and the receipt chain checks
clock, load and source contact. -/
structure Run (first second : Prepared) where
  firstBelow : first.state.steps.val < U64.max
  secondBelow : second.state.steps.val < U64.max
  firstDomain : Meaning.Domain first.receipt
  secondDomain : Meaning.Domain second.receipt
  firstKick : Kick
  firstSolved : (Path.stored (admittedTrajectory firstDomain)).Solved firstKick
  joined : JoinedCell first.receipt (admittedTrajectory secondDomain) firstKick.rational firstKick.inverseRootTwo
  secondKicks : SecondKicks joined
  recordedClearance : (Path.stored (admittedTrajectory firstDomain)).ClearanceChecked
  referenceClearance : joined.reference.ClearanceChecked
  carriedClearance : joined.carried.ClearanceChecked
  cells : List CheckedCell
  suffix : CheckedForcedSuffix secondKicks.referenceEndpoint.state cells
  differenceWake : CheckedWake second.receipt secondKicks.difference.state cells

variable {first second : Prepared}

def Run.firstTrajectory (run : Run first second) : Trajectory := admittedTrajectory run.firstDomain

def Run.secondTrajectory (run : Run first second) : Trajectory := admittedTrajectory run.secondDomain

def Run.firstEndpoint (run : Run first second) : ImpulseEndpoint :=
  (beforeFirst run.firstTrajectory).install run.firstKick

def Run.suffixDifference (run : Run first second) (elapsed : ℕ) : TrueArea.RealState :=
  run.suffix.difference run.secondKicks.difference.state elapsed

theorem Run.suffixDifference_eq (run : Run first second) (elapsed : ℕ) :
    run.suffixDifference elapsed =
      TrueArea.realFinalState run.secondKicks.feedbackEndpoint.state.coefficients
        (run.suffix.feedback.take elapsed) -
      TrueArea.realFinalState run.secondKicks.referenceEndpoint.state.coefficients
        (run.suffix.reference.take elapsed) := by
  unfold Run.suffixDifference CheckedForcedSuffix.difference
  rw [run.secondKicks.feedback_coefficients]

def Run.firstHeightReport (run : Run first second) : Wake.EndpointReport :=
  Wake.endpointReport run.secondTrajectory.parametersQ run.secondTrajectory.order run.joined.increment.endpoint

def Run.firstEnergyReport (run : Run first second) : Wake.EndpointReport :=
  Wake.endpointReport run.firstTrajectory.parametersQ run.firstTrajectory.order run.firstKick.state

def Run.readout (run : Run first second) (elapsed : ℕ) : Wake.EndpointReport :=
  suffixReport run.secondTrajectory run.secondKicks.difference.state run.cells elapsed

def Run.energy (run : Run first second) (elapsed : ℕ) : ℝ :=
  TrueArea.realEnergy (responseSlab run.secondTrajectory.parametersQ run.secondTrajectory.order)
    (run.suffixDifference elapsed)

/-- The signed reports refer to the physical cubic comparison on three
admitted wet source paths, with full original-wind continuation after kick two. -/
structure Run.Valid (run : Run first second) : Prop where
  firstCommit : first.commit = Result.ok (first.receipt, Commit.committed first run.firstBelow)
  secondCommit : second.commit = Result.ok (second.receipt, Commit.committed second run.secondBelow)
  joinClock : (Commit.committed first run.firstBelow).state.time.bits = second.receipt.start.bits
  committedReference :
    run.joined.reference.old = rationalState (wordState (Commit.committed first run.firstBelow).state.values)
  initialCarry : run.joined.carried.old = run.firstEndpoint.state
  firstTime : run.firstEndpoint.timeWord = (Commit.committed first run.firstBelow).state.time.bits
  firstHeight : surface run.firstTrajectory.parameters run.firstEndpoint.state = run.firstTrajectory.graph 1
  wet : (Path.stored run.firstTrajectory).Wet ∧ run.joined.reference.Wet ∧ run.joined.carried.Wet
  firstRows : ∀ k, run.firstTrajectory.active k →
    massPair run.firstTrajectory.parameters (indexedBasis run.firstTrajectory.parameters k)
        (run.firstEndpoint.velocity run.firstTrajectory.parameters run.firstTrajectory.order) -
      massPair run.firstTrajectory.parameters (indexedBasis run.firstTrajectory.parameters k)
        (run.firstTrajectory.velocity 1) = GraphWindImpulse.sourceImpulse run.firstTrajectory k
  firstEnergy :
    run.firstEnergyReport.energyWords.Encloses
      (impulseAction run.firstTrajectory.order (GraphWindImpulse.sourceImpulse run.firstTrajectory) run.firstKick.rate / 2)
  firstOrigin : run.firstEnergyReport.originWords = ⟨0, 0⟩ ∧ run.firstEnergyReport.originSign = .eq
  joinedForced : run.joined.reference.Forced ∧ run.joined.carried.Forced
  firstHeightAtSecond :
    let height := surface run.secondTrajectory.parameters run.joined.carried.endpoint 0 -
      surface run.secondTrajectory.parameters run.joined.reference.endpoint 0
    run.firstHeightReport.originWords.Encloses height ∧ run.firstHeightReport.originSign = compare height 0
  secondTimes :
    run.secondKicks.referenceEndpoint.timeWord = (Commit.committed second run.secondBelow).state.time.bits ∧
    run.secondKicks.feedbackEndpoint.timeWord = (Commit.committed second run.secondBelow).state.time.bits
  secondHeights :
    surface run.secondTrajectory.parameters run.secondKicks.referenceEndpoint.state = run.joined.carried.graph 1 ∧
    surface run.secondTrajectory.parameters run.secondKicks.feedbackEndpoint.state = run.joined.carried.graph 1
  secondHeightLimbs :
    run.secondKicks.referenceEndpoint.state.rational.height = run.secondKicks.feedbackEndpoint.state.rational.height ∧
    run.secondKicks.referenceEndpoint.state.inverseRootTwo.height = run.secondKicks.feedbackEndpoint.state.inverseRootTwo.height
  secondRows : ∀ k, run.secondTrajectory.active k →
    massPair run.secondTrajectory.parameters (indexedBasis run.secondTrajectory.parameters k)
        (run.secondKicks.feedbackEndpoint.velocity run.secondTrajectory.parameters run.secondTrajectory.order) -
      massPair run.secondTrajectory.parameters (indexedBasis run.secondTrajectory.parameters k)
        (run.secondKicks.referenceEndpoint.velocity run.secondTrajectory.parameters run.secondTrajectory.order) =
      run.joined.loadDifference k
  velocityWords : ∀ (s : Sector) (m : Fin 3) (ph : Fin 2) (i : Fin 8), i.val < run.secondTrajectory.order s →
    let difference := physicalRate run.secondKicks.feedbackEndpoint.state s m ph i -
      physicalRate run.secondKicks.referenceEndpoint.state s m ph i
    let report := run.secondKicks.difference.velocityReport s m ph i
    report.1.Encloses difference ∧ report.2 = compare difference 0
  secondOrigin : (run.readout 0).originWords = ⟨0, 0⟩ ∧ (run.readout 0).originSign = .eq
  secondEnergy : run.energy 0 =
    impulseAction run.secondTrajectory.order run.joined.loadDifference run.secondKicks.difference.rate / 2
  fullSuffix :
    TrueArea.RealForcedWake run.secondKicks.referenceEndpoint.state.coefficients run.suffix.reference ∧
      TrueArea.RealForcedWake run.secondKicks.feedbackEndpoint.state.coefficients run.suffix.feedback
  samples : ∀ elapsed,
    let elevation := coefficientSurface run.secondTrajectory.parameters (run.suffixDifference elapsed) 0
    (run.readout elapsed).originWords.Encloses elevation ∧ (run.readout elapsed).originSign = compare elevation 0 ∧
      (run.readout elapsed).energyWords.Encloses (run.energy elapsed) ∧
      run.energy elapsed + totalTemporalLoss run.secondKicks.difference.state (run.cells.take elapsed) +
        totalDissipation (run.cells.take elapsed) = run.energy 0 ∧
      0 ≤ run.energy elapsed
  nextEnergy : ∀ elapsed, run.energy (elapsed + 1) ≤ run.energy elapsed

/-- The actual source commits and row certificates suffice for the signed
cubic comparison. The second solve starts from the exact first endpoint,
and the two second kicks enter the same carried velocity and height. -/
theorem successful_commit_feedback (run : Run first second) : run.Valid := by
  obtain ⟨firstCommit, firstBase, firstTime⟩ := sourceBase_of_commit first run.firstBelow
  obtain ⟨secondCommit, _, secondTime⟩ := sourceBase_of_commit second run.secondBelow
  let c := run.firstTrajectory
  let d := run.secondTrajectory
  have firstFit : FitsImpulse c.parametersQ.density c.parametersQ.depth c.parametersQ.fundamental
      c.order (GraphWindImpulse.sourceImpulse c) run.firstKick.rate := by
    intro k active
    exact (run.firstSolved.fitsImpulse k active).trans (Path.stored_impulse c k)
  have initialEnergy :
      run.energy 0 = (responseSlab d.parametersQ d.order).energy run.secondKicks.difference.state := by
    unfold Run.energy Run.suffixDifference
    rw [run.suffix.difference_eq, List.take_zero, finalState, TrueArea.realEnergy_split]
  refine {
    firstCommit := firstCommit
    secondCommit := secondCommit
    joinClock := firstTime.symm.trans run.joined.contact.clock
    committedReference := congrArg rationalState firstBase
    initialCarry := rfl
    firstTime := firstTime
    firstHeight := ?_
    wet := ⟨(Path.stored c).wet_of_clearanceChecked run.recordedClearance,
      run.joined.reference.wet_of_clearanceChecked run.referenceClearance,
      run.joined.carried.wet_of_clearanceChecked run.carriedClearance⟩
    firstRows := ?_
    firstEnergy := ?_
    firstOrigin := run.firstKick.source_report c.parametersQ c.order
    joinedForced := ⟨run.joined.reference_forced, run.joined.carried_forced⟩
    firstHeightAtSecond := ?_
    secondTimes := ⟨secondTime, secondTime⟩
    secondHeights := ?_
    secondHeightLimbs := ?_
    secondRows := run.secondKicks.weak_difference
    velocityWords := fun s m ph i _ =>
      run.joined.beforeSecond.velocityReport_correct run.secondKicks.feedback run.secondKicks.reference s m ph i
    secondOrigin := run.secondKicks.difference.source_report d.parametersQ d.order
    secondEnergy := initialEnergy.trans run.secondKicks.source_energy
    fullSuffix := ⟨run.suffix.reference_fitted, ?_⟩
    samples := ?_
    nextEnergy := ?_ }
  · funext x
    exact ((beforeFirst c).install_surface run.firstKick c.parameters x).trans
      (congrFun (beforeFirst_surface c) x)
  · intro k active
    have rows := (beforeFirst c).install_weak_jump run.firstKick c.parametersQ c.order
      (GraphWindImpulse.sourceImpulse c) firstFit k active
    have base : (beforeFirst c).velocity c.parametersQ.parameters c.order = c.velocity 1 :=
      beforeFirst_velocity c
    rw [base] at rows
    exact rows
  · rw [← run.firstKick.energy_eq c.parametersQ c.order _ firstFit]
    exact (endpointReport_denotes c.parametersQ c.order run.firstKick.state).2.2
  · have report := endpointReport_signed_difference d.parametersQ d.order
      run.joined.reference.endpoint run.joined.increment.endpoint
    dsimp only at report
    rw [← run.joined.carried_endpoint] at report
    exact report
  · constructor <;> funext x
    · exact (run.joined.beforeSecond.install_surface run.secondKicks.reference d.parameters x).trans
        (congrFun run.joined.carried.graph_endpoint.symm x)
    · exact (run.joined.beforeSecond.install_surface run.secondKicks.feedback d.parameters x).trans
        (congrFun run.joined.carried.graph_endpoint.symm x)
  · have reference := run.joined.beforeSecond.install_height run.secondKicks.reference
    have feedback := run.joined.beforeSecond.install_height run.secondKicks.feedback
    exact ⟨reference.1.trans feedback.1.symm, reference.2.trans feedback.2.symm⟩
  · rw [run.secondKicks.feedback_coefficients]
    exact run.suffix.feedback_fitted run.differenceWake
  · intro elapsed
    have report := run.suffix.report_correct (c := d) run.differenceWake elapsed
    dsimp only at report
    rw [← coefficientSurface_sub] at report
    rw [initialEnergy]
    exact ⟨report.1, report.2.1, report.2.2.1, report.2.2.2.1, report.2.2.2.2.1⟩
  · exact run.suffix.energy_at_successor_le (c := d) run.differenceWake

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback
