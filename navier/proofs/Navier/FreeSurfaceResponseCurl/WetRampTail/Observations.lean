import Navier.FreeSurfaceResponseCurl.WetRampTail.Continuation
import Navier.FreeSurfaceResponseCurl.WetSourceFamily.Observations

/-! Compare the certified terminal fields in common observation norms. -/

namespace Navier.FreeSurfaceResponseCurl.WetRampTail

open Aeneas.Std (I64)
open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open NavierReciprocalGraphDecisionSource (metres)
open MovingWetStage NonlinearWetStage ReciprocalGraph WetSourceFamily
open GraphWindImpulse (Trajectory)
open scoped RealInnerProductSpace BigOperators Interval

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {c : FrozenCell n ι} {receipt : Trajectory}

local notation "V" => Coordinates (Fin n)
local notation "H" => HeightEnergy ι
local notation "Z" => EnergyState V H
local notation "X" => WeightedStages Z

section EndpointRadii

variable {chart : Chart} {stored : StateWords (Fin n) (PhaseIndex ι)}
  {prior : Metric (Coordinates (Fin n)) (HeightEnergy ι)} {r : ℝ}
  (cell : CellReplay c receipt chart stored prior r)

/-- Observations use the two component projections from the same stage
ball. The next cell uses the separately rounded joint projection. -/
def CellReplay.heightRadius : ℝ :=
  cell.transfer.height * (cell.replay.centerError / cell.stageMetric.stageFactor 1)

def CellReplay.velocityRadius : ℝ :=
  cell.transfer.velocity * (cell.replay.centerError / cell.stageMetric.stageFactor 1)

end EndpointRadii

theorem CellReplay.height_norm_sq {chart : Chart}
    {stored : StateWords (Fin n) (PhaseIndex ι)} {prior : Metric V H} {r : ℝ}
    (cell : CellReplay c receipt chart stored prior r) (h : H) :
    ‖cell.metric.height h‖ ^ 2 = ∑ i, phaseStiffness c.receipt.parameters c.rows.band i * h i ^ 2 := by
  have metricSquare : ‖cell.metric.height h‖ ^ 2 = inner ℝ h (cell.metric.stiffness h) := by
    simp only [Metric.stiffness, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearEquiv.coe_coe, real_inner_self_eq_norm_sq]
  rw [metricSquare, cell.metricStiffness, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cell.assembly.stiffness]
  simp only [phaseStiffness, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

private theorem CellReplay.height_norm {chart : Chart}
    {stored : StateWords (Fin n) (PhaseIndex ι)} {prior : Metric V H} {r : ℝ}
    (cell : CellReplay c receipt chart stored prior r) (h : H) :
    ‖heightCoordinates c.receipt.parameters c.rows.band (heightPhases h)‖ = ‖cell.metric.height h‖ := by
  have square : ‖heightCoordinates c.receipt.parameters c.rows.band (heightPhases h)‖ ^ 2 =
      ∑ i, phaseStiffness c.receipt.parameters c.rows.band i * h i ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖Real.sqrt (phaseStiffness c.receipt.parameters c.rows.band i) * h i‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (phaseStiffness_pos _ _ i).le]
  have metricSquare := cell.height_norm_sq h
  apply le_antisymm
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (square.trans metricSquare.symm).le
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (metricSquare.trans square.symm).le

private theorem CellReplay.Solution.endpoint_bounds {chart : Chart}
    {stored : StateWords (Fin n) (PhaseIndex ι)} {prior : Metric V H} {r : ℝ}
    {cell : CellReplay c receipt chart stored prior r} {source : Z} {root : X}
    (sol : cell.Solution source root) :
    EndpointWithin cell.metric (cell.stageWords 1).decode (cell.endpoint root) cell.heightRadius cell.velocityRadius := by
  have error : ‖System.stageCoordinates cell.stageMetric (fun j => (cell.stageWords j).decode) - root‖ ≤
      cell.replay.centerError := by simpa only [norm_sub_rev] using sol.enclosed.centerError
  exact ⟨endpoint_height_transfer cell.stageMetric cell.metric _ _ error
      cell.transfer.height_le cell.transfer.height_nonnegative,
    endpoint_velocity_transfer cell.stageMetric cell.metric _ _ error
      cell.transfer.velocity_le cell.transfer.velocity_nonnegative⟩

/-- A strict squared height gap certifies a different reset source.
The continuation and both readouts also apply when this check fails. -/
theorem CellReplay.Solution.reset_ne_of_height_gap {chart : Chart}
    {stored : StateWords (Fin n) (PhaseIndex ι)} {prior : Metric V H} {r : ℝ}
    {cell : CellReplay c receipt chart stored prior r} {source : Z} {root : X}
    (sol : cell.Solution source root) (reset : Z)
    (gap : cell.radius ^ 2 < ∑ i, phaseStiffness c.receipt.parameters c.rows.band i *
      ((reset.snd - (cell.stageWords 1).decode.snd) i) ^ 2) :
    reset ≠ cell.endpoint root := by
  intro same
  rw [same, ← cell.height_norm_sq] at gap
  have heightError : ‖cell.metric.height ((cell.endpoint root).snd - (cell.stageWords 1).decode.snd)‖ ≤
      cell.radius :=
    (WithLp.norm_snd_le (p := 2) V
      (cell.metric.state (cell.endpoint root - (cell.stageWords 1).decode))).trans sol.endpointError
  have squared := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans heightError)).2 heightError
  exact (not_lt_of_ge squared) gap

variable {leftChart rightChart : Chart} {leftStored rightStored : StateWords (Fin n) (PhaseIndex ι)}
  {leftPrior rightPrior : Metric (Coordinates (Fin n)) (HeightEnergy ι)} {leftRadius rightRadius : ℝ}
  {left : CellReplay c receipt leftChart leftStored leftPrior leftRadius}
  {right : CellReplay c receipt rightChart rightStored rightPrior rightRadius}
  {leftSource rightSource : EnergyState (Coordinates (Fin n)) (HeightEnergy ι)}
  {leftRoot rightRoot : WeightedStages (EnergyState (Coordinates (Fin n)) (HeightEnergy ι))}

/-- Both branch radii are paid in the common restoring norm before the
origin or quarter-square difference is converted to femtometres. -/
theorem paired_height (leftSol : left.Solution leftSource leftRoot)
    (rightSol : right.Solution rightSource rightRoot)
    (reference : Metric V H)
    (scale : ∀ h, reference.height h = heightCoordinates c.receipt.parameters c.rows.band (heightPhases h))
    (obs : HeightObserver) (rootTwo : Bounds) (sqrtTwo : rootTwo.Contains (Real.sqrt 2))
    (waves : WaveWords ι) (waveMatch : ∀ i j, (waves i j).val = (c.rows.band.frequency i).wavevector j)
    {observerRadius : ℝ}
    (paid : ‖observerDual c.receipt.parameters c.rows.band (obs.weights c.rows.band)‖ *
      (left.heightRadius + right.heightRadius) ≤ observerRadius)
    (lower upper : I64) :
    let stored := (left.stageWords 1).decode.snd - (right.stageWords 1).decode.snd
    let interval := (observerCenter (obs.weightBounds rootTwo waves) stored).inflate observerRadius
    lower.val = ⌊interval.lower * 1000000000000000⌋ →
    upper.val = ⌈interval.upper * 1000000000000000⌉ →
    let read := fun h : H => obs.measure c.receipt.parameters c.rows.band (heightPhases h)
    (Bounds.mk (metres lower) (metres upper)).Contains
      (read (left.endpoint leftRoot).snd - read (right.endpoint rightRoot).snd) := by
  intro stored interval floor ceil read
  let u := (left.endpoint leftRoot).snd
  let v := (right.endpoint rightRoot).snd
  have measure (h : H) : read h =
      inner ℝ (observerDual c.receipt.parameters c.rows.band (obs.weights c.rows.band)) (reference.height h) := by
    rw [scale, obs.observe]
  have shift : stored - (u - v) =
      ((left.stageWords 1).decode.snd - u) - ((right.stageWords 1).decode.snd - v) := by
    dsimp only [stored]
    abel
  have heightError : ‖reference.height (stored - (u - v))‖ ≤ left.heightRadius + right.heightRadius := by
    rw [shift, map_sub]
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · rw [scale, left.height_norm]
      exact leftSol.endpoint_bounds.heightError
    · rw [scale, right.height_norm]
      exact rightSol.endpoint_bounds.heightError
  have delta : read (u - v) = read u - read v := by simp only [measure, map_sub, inner_sub_right]
  change (Bounds.mk (metres lower) (metres upper)).Contains (read u - read v)
  rw [← delta]
  exact Bounds.femtometres_contains
    (height_interval c.receipt.parameters c.rows.band obs reference scale _
      (obs.weights_enclosed c.rows.band rootTwo sqrtTwo waves waveMatch) stored (u - v) heightError paid)
    lower upper floor ceil

/-- The curl RMS is taken after subtraction at the common physical
mid-depth. Each velocity radius uses its own mass's dual curl bound. -/
theorem paired_curl (leftSol : left.Solution leftSource leftRoot)
    (rightSol : right.Solution rightSource rightRoot)
    {κ : Type} [Fintype κ] (curlBand : Band κ) (rows : WetVolume.CurlIndex κ → V)
    (rowMatch : ∀ a x i,
      cartesianCurl (c.velocity a) (-c.receipt.parameters.physical.1.depth / 2) x i =
        surface c.receipt.parameters curlBand (fun m ph => rowMap (fun j k => rows j k) a (i, m, ph)) x)
    (stored : Bounds)
    (center : stored.Contains (WetVolume.curlRms c.receipt.parameters
      (cartesianCurl (c.velocity ((left.stageWords 1).decode.fst - (right.stageWords 1).decode.fst))
        (-c.receipt.parameters.physical.1.depth / 2))))
    {observerRadius : ℝ}
    (paid : left.velocityRadius * WetVolume.rowDualL2 left.metric rows +
      right.velocityRadius * WetVolume.rowDualL2 right.metric rows ≤ observerRadius) :
    (nonnegativeInflate stored observerRadius).Contains (WetVolume.curlRms c.receipt.parameters
      (cartesianCurl (c.velocity ((left.endpoint leftRoot).fst - (right.endpoint rightRoot).fst))
        (-c.receipt.parameters.physical.1.depth / 2))) := by
  let p := c.receipt.parameters
  let mid := -p.physical.1.depth / 2
  let exactValue := WetVolume.curlRms p
    (cartesianCurl (c.velocity ((left.endpoint leftRoot).fst - (right.endpoint rightRoot).fst)) mid)
  let storedValue := WetVolume.curlRms p
    (cartesianCurl (c.velocity ((left.stageWords 1).decode.fst - (right.stageWords 1).decode.fst)) mid)
  change stored.Contains storedValue at center
  have comparison := WetVolume.midDepthCurl_error p curlBand (c.basis.field p)
    left.metric right.metric rows rowMatch _ _ _ _ _ _
    leftSol.endpoint_bounds.velocityError rightSol.endpoint_bounds.velocityError
  have error : |storedValue - exactValue| ≤ observerRadius := comparison.trans paid
  obtain ⟨lo, hi⟩ := abs_le.mp error
  have nonnegative : 0 ≤ exactValue := Real.sqrt_nonneg _
  refine ⟨max_le nonnegative ?_, ?_⟩
  · change stored.lower - observerRadius ≤ exactValue
    linarith only [center.1, hi]
  · change exactValue ≤ stored.upper + observerRadius
    linarith only [center.2, lo]

end
end Navier.FreeSurfaceResponseCurl.WetRampTail
