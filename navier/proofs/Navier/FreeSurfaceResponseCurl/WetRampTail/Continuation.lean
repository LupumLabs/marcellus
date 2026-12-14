import Navier.FreeSurfaceResponseCurl.WetRampTail.Projection
import Navier.FreeSurfaceResponseCurl.WetSourceFamily.Endpoint

/-! A common B5 root feeds two receipt-linked B6 and B7 paths. -/

namespace Navier.FreeSurfaceResponseCurl.WetRampTail

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization BinaryEncoding
open MovingWetStage NonlinearWetStage ReciprocalGraph WetSourceFamily
open GraphWindImpulse (Trajectory)
open WetChartHandoff (Following SuccessorBranch)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.FreeSurfaceResponseDetailSource.Commit (endpointTime)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 1200

noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι]

local notation "V" => Coordinates (Fin n)
local notation "H" => HeightEnergy ι
local notation "Z" => EnergyState V H
local notation "X" => WeightedStages Z
local notation "Words" => StateWords (Fin n) (PhaseIndex ι)

/-- The original receipts retain their clock, order, flat source join and
traction continuity. The wet stage states are carried separately. -/
structure Schedule {c : FrozenCell n ι} (b5 : Following c) where
  sixth : Trajectory
  seventh : Trajectory
  sixthJoin : Continuation.ReceiptContact b5.receipt.receipt sixth.receipt
  seventhJoin : Continuation.ReceiptContact sixth.receipt seventh.receipt
  sixthMethod : sixth.receipt.method = .RadauIIA
  seventhMethod : seventh.receipt.method = .RadauIIA
  sixthStartWord : sixth.receipt.start.bits.val = 0x3fd8000000000000
  seventhStartWord : seventh.receipt.start.bits.val = 0x3fdc000000000000
  sixthDurationWord : sixth.receipt.duration.bits.val = 0x3fb0000000000000
  seventhDurationWord : seventh.receipt.duration.bits.val = 0x3fb0000000000000
  sixthEarlyWord : (entry sixth.receipt.stage_times (0 : Fin 2)).bits.val = 0x3fd9555555555555
  seventhEarlyWord : (entry seventh.receipt.stage_times (0 : Fin 2)).bits.val = 0x3fdd555555555555
  seventhEndWord : (endpointTime seventh.receipt).bits.val = 0x3fe0000000000000

private theorem clock_word (bits mantissa exponent : ℕ) (positive : bits < 2 ^ 63)
    (decoded : decode .binary64 bits = some (mantissa * 2 ^ exponent)) :
    wordValue bits = (mantissa : ℝ) * 2 ^ exponent / 2 ^ 1074 := by
  rw [wordValue, Nat.mod_eq_of_lt positive, decoded]
  simp only [if_pos (Nat.div_eq_of_lt positive), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

namespace Schedule

variable {c : FrozenCell n ι} {b5 : Following c} (schedule : Schedule b5)

omit [Fintype ι] in
theorem starts_and_durations :
    wordValue schedule.sixth.receipt.start.bits.val = 3 / 8 ∧
      wordValue schedule.seventh.receipt.start.bits.val = 7 / 16 ∧
      (schedule.sixth.duration : ℝ) = 1 / 16 ∧ (schedule.seventh.duration : ℝ) = 1 / 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [schedule.sixthStartWord, clock_word _ 6755399441055744 1020 (by decide) (by decide)]
    norm_num
  · rw [schedule.seventhStartWord, clock_word _ 7881299347898368 1020 (by decide) (by decide)]
    norm_num
  · rw [schedule.sixth.duration_word, schedule.sixthDurationWord,
      clock_word _ 4503599627370496 1018 (by decide) (by decide)]
    norm_num
  · rw [schedule.seventh.duration_word, schedule.seventhDurationWord,
      clock_word _ 4503599627370496 1018 (by decide) (by decide)]
    norm_num

omit [Fintype ι] in
/-- The local Radau nodes used to assemble the two prescribed wind rows
give these exact physical times. -/
theorem radau_seconds :
    TimeQuadratic.cellSeconds schedule.sixth.receipt (FrozenCell.timeNode 0) = 19 / 48 ∧
      TimeQuadratic.cellSeconds schedule.sixth.receipt (FrozenCell.timeNode 1) = 7 / 16 ∧
      TimeQuadratic.cellSeconds schedule.seventh.receipt (FrozenCell.timeNode 0) = 11 / 24 ∧
      TimeQuadratic.cellSeconds schedule.seventh.receipt (FrozenCell.timeNode 1) = 1 / 2 := by
  obtain ⟨start6, start7, length6, length7⟩ := schedule.starts_and_durations
  have duration6 := schedule.sixth.duration_word.symm.trans length6
  have duration7 := schedule.seventh.duration_word.symm.trans length7
  norm_num [TimeQuadratic.cellSeconds, FrozenCell.timeNode, start6, start7, duration6, duration7]

omit [Fintype ι] in
theorem terminalTime : wordValue (endpointTime schedule.seventh.receipt).bits.val = 1 / 2 := by
  rw [schedule.seventhEndWord, clock_word _ 4503599627370496 1021 (by decide) (by decide)]
  norm_num

omit [Fintype ι] in
/-- The endpoints are exact dyadics. Each first-stage receipt word
decodes to the corresponding exact node minus its rounding error. -/
theorem stored_radau_seconds :
    wordValue (entry schedule.sixth.receipt.stage_times (0 : Fin 2)).bits.val = 19 / 48 - 1 / (3 * 2 ^ 54) ∧
      wordValue (endpointTime schedule.sixth.receipt).bits.val = 7 / 16 ∧
      wordValue (entry schedule.seventh.receipt.stage_times (0 : Fin 2)).bits.val =
        11 / 24 - 1 / (3 * 2 ^ 54) ∧
      wordValue (endpointTime schedule.seventh.receipt).bits.val = 1 / 2 := by
  refine ⟨?_, ?_, ?_, schedule.terminalTime⟩
  · rw [schedule.sixthEarlyWord, clock_word _ 7130699410003285 1020 (by decide) (by decide)]
    norm_num
  · rw [schedule.seventhJoin.clock]
    exact schedule.starts_and_durations.2.1
  · rw [schedule.seventhEarlyWord, clock_word _ 8256599316845909 1020 (by decide) (by decide)]
    norm_num

end Schedule

/-- Evaluate the original affine traction at the Radau nodes on the common
Cartesian test basis. The graph choice only affects the spatial water rows. -/
def stageWind (c : FrozenCell n ι) (receipt : Trajectory) (j : Fin 2) : V :=
  WithLp.toLp 2 (fun i =>
    normalizedMean c.receipt.parameters (fun x => ∑ a,
      c.basis.field c.receipt.parameters i 0 x a * receipt.applied (FrozenCell.timeNode j) x a))

/-- The fixed outgoing reference uses the nominal incoming wet mass and
the exact restoring law. One joint stage posterior pays the transfer. -/
structure CellReplay (c : FrozenCell n ι) (receipt : Trajectory)
    (chart : Chart) (storedSource : Words) (priorMetric : Metric V H) (priorRadius : ℝ) where
  system : System V H
  assembly : Physical.Assembly c.receipt.parameters c.rows.band c.velocity system
  source : system.source = storedSource.decode
  duration : system.duration = receipt.duration
  wind : system.wind = stageWind c receipt
  stageMetric : StageMetric V H
  stageWords : Fin 2 → Words
  replay : Replay chart system stageMetric
    (System.stageCoordinates stageMetric (fun j => (stageWords j).decode)) priorMetric priorRadius
  metric : Metric V H
  metricMass : metric.mass = system.mass system.source.snd
  metricStiffness : metric.stiffness = system.stiffness
  transfer : MetricTransfer stageMetric.metric metric
  radius : ℝ
  rounded : max transfer.velocity transfer.height * (replay.centerError / stageMetric.stageFactor 1) ≤ radius
  wetSource : ∀ d, ‖priorMetric.state d‖ ≤ priorRadius → ∀ x,
    c.receipt.parameters.physical.1.depth / 2 < c.receipt.parameters.physical.1.depth +
      Physical.graph c.receipt.parameters c.rows.band (system.shiftSource d).source.snd x
  wetStages : ∀ z ∈ Metric.closedBall
    (System.stageCoordinates stageMetric (fun j => (stageWords j).decode)) replay.radius,
    ∀ j x, c.receipt.parameters.physical.1.depth / 2 < c.receipt.parameters.physical.1.depth +
      Physical.graph c.receipt.parameters c.rows.band (System.rawStages stageMetric z j).snd x

namespace CellReplay

variable {c : FrozenCell n ι} {receipt : Trajectory} {chart : Chart}
  {storedSource : StateWords (Fin n) (PhaseIndex ι)}
  {priorMetric : Metric (Coordinates (Fin n)) (HeightEnergy ι)} {priorRadius : ℝ}
  (cell : CellReplay c receipt chart storedSource priorMetric priorRadius)

def endpoint (root : X) : Z := System.rawStages cell.stageMetric root 1

def perturbation (_cell : CellReplay c receipt chart storedSource priorMetric priorRadius) (actual : Z) : Z :=
  actual - storedSource.decode

structure Solution (actualSource : Z) (root : X) : Prop where
  enclosed : cell.replay.Root (cell.perturbation actualSource) root
  source : (chart.cell (cell.system.shiftSource (cell.perturbation actualSource))).source = actualSource
  duration : (chart.cell (cell.system.shiftSource (cell.perturbation actualSource))).duration = receipt.duration
  wind : (chart.cell (cell.system.shiftSource (cell.perturbation actualSource))).wind = stageWind c receipt
  endpointError : ‖cell.metric.state (cell.endpoint root - (cell.stageWords 1).decode)‖ ≤ cell.radius
  sourceWet : ∀ x, c.receipt.parameters.physical.1.depth / 2 < c.receipt.parameters.physical.1.depth +
    Physical.graph c.receipt.parameters c.rows.band actualSource.snd x
  stageWet : ∀ j x, c.receipt.parameters.physical.1.depth / 2 < c.receipt.parameters.physical.1.depth +
    Physical.graph c.receipt.parameters c.rows.band (System.rawStages cell.stageMetric root j).snd x

/-- Pass the actual previous endpoint into the admitted local replay. -/
theorem solve (actual : Z) (small : ‖priorMetric.state (actual - storedSource.decode)‖ ≤ priorRadius) :
    ∃ root, cell.Solution actual root := by
  let d := cell.perturbation actual
  obtain ⟨root, checked⟩ := cell.replay.root d small
  have source : (cell.system.shiftSource d).source = actual := by
    change cell.system.source + (actual - storedSource.decode) = actual
    rw [cell.source]
    abel
  have exactSource : (chart.cell (cell.system.shiftSource d)).source = actual := by
    cases chart <;> exact source
  have duration : (chart.cell (cell.system.shiftSource d)).duration = receipt.duration := by
    cases chart <;> exact cell.duration
  have wind : (chart.cell (cell.system.shiftSource d)).wind = stageWind c receipt := by
    cases chart <;> exact cell.wind
  have error := (cell.transfer.endpoint cell.stageMetric checked.centerError).trans cell.rounded
  have wet := cell.wetSource d small
  rw [source] at wet
  refine ⟨root, ⟨checked, exactSource, duration, wind, ?_, wet, cell.wetStages root checked.inside⟩⟩
  simpa only [endpoint, System.rawStages_stageCoordinates] using error

end CellReplay

variable {c : FrozenCell n ι} {b : c.Branch} {ball : c.Ball b} {candidate : c.StoredCandidate b ball}
  {b5 : Following c} {s : System (Coordinates (Fin n)) (HeightEnergy ι)}
  {reference : SuccessorBranch c b candidate true}

/-- The reset is the original flat receipt source represented on the
same enlarged velocity and height spaces as the carried path. -/
structure ResetContact (receipt : Trajectory) (words : Words) : Prop where
  velocity : c.velocity words.decode.fst = receipt.velocity 0
  height : Physical.graph c.receipt.parameters c.rows.band words.decode.snd = receipt.graph 0

structure TailReplay (b5Replay : PairReplay candidate b5 s reference) (schedule : Schedule b5) where
  b5Transfer : MetricTransfer b5Replay.movingMetric.metric reference.metric
  b5Radius : ℝ
  b5Rounded : max b5Transfer.velocity b5Transfer.height *
    (b5Replay.moving.centerError / b5Replay.movingMetric.stageFactor 1) ≤ b5Radius
  moving6 : CellReplay c schedule.sixth .moving (b5Replay.movingWords 1) reference.metric b5Radius
  frozen6 : CellReplay c schedule.sixth .incoming (b5Replay.movingWords 1) reference.metric b5Radius
  moving7 : CellReplay c schedule.seventh .moving (moving6.stageWords 1) moving6.metric moving6.radius
  frozen7 : CellReplay c schedule.seventh .incoming (frozen6.stageWords 1) frozen6.metric frozen6.radius
  resetWords : Words
  resetMetric : Metric V H
  reset : CellReplay c schedule.seventh .moving resetWords resetMetric 0
  resetContact : ResetContact (c := c) schedule.seventh resetWords

namespace TailReplay

variable {b5Replay : PairReplay candidate b5 s reference} {schedule : Schedule b5}
  (tail : TailReplay b5Replay schedule)

structure Roots (d : Z) (x5 xm6 xf6 xm7 xf7 xr : X) : Prop where
  fifth : b5Replay.moving.Root d x5
  sixthMoving : tail.moving6.Solution (b5Replay.movingEnd x5) xm6
  sixthFrozen : tail.frozen6.Solution (b5Replay.movingEnd x5) xf6
  seventhMoving : tail.moving7.Solution (tail.moving6.endpoint xm6) xm7
  seventhFrozen : tail.frozen7.Solution (tail.frozen6.endpoint xf6) xf7
  seventhReset : tail.reset.Solution tail.resetWords.decode xr

/-- Solve B5 once from the actual B4 posterior. Both B6 roots use that
endpoint. Each B7 path uses its own B6 posterior and reference metric. -/
theorem roots_from_prior {b4Root : Fin 2 → Z} (checked : c.LocalRoot b ball b4Root) :
    ∃ x5 xm6 xf6 xm7 xf7 xr, tail.Roots (priorChange candidate b4Root) x5 xm6 xf6 xm7 xf7 xr := by
  let d := priorChange candidate b4Root
  obtain ⟨x5, fifth⟩ := b5Replay.moving.root d
    ((prior_change_bound candidate checked).trans b5Replay.posteriorUpper)
  have raw := (tail.b5Transfer.endpoint b5Replay.movingMetric fifth.centerError).trans tail.b5Rounded
  have b5Error :
      ‖reference.metric.state (b5Replay.movingEnd x5 - (b5Replay.movingWords 1).decode)‖ ≤ tail.b5Radius := by
    simpa only [PairReplay.movingEnd, System.rawStages_stageCoordinates] using raw
  obtain ⟨xm6, moving6⟩ := tail.moving6.solve _ b5Error
  obtain ⟨xf6, frozen6⟩ := tail.frozen6.solve _ b5Error
  obtain ⟨xm7, moving7⟩ := tail.moving7.solve _ moving6.endpointError
  obtain ⟨xf7, frozen7⟩ := tail.frozen7.solve _ frozen6.endpointError
  obtain ⟨xr, reset⟩ := tail.reset.solve tail.resetWords.decode (by simp [Metric.state])
  exact ⟨x5, xm6, xf6, xm7, xf7, xr, ⟨fifth, moving6, frozen6, moving7, frozen7, reset⟩⟩

end TailReplay

end
end Navier.FreeSurfaceResponseCurl.WetRampTail
