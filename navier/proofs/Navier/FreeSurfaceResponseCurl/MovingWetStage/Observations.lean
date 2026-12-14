import Navier.FreeSurfaceResponseCurl.MovingWetStage.Enclosure
import Navier.FreeSurfaceResponseCurl.MovingWetStage.Physical
import Navier.FreeSurfaceResponseCurl.WetChartHandoff.SuccessorAdmission

/-! Endpoint observables for the moving solve against the full incoming-chart freeze. -/

namespace Navier.FreeSurfaceResponseCurl.MovingWetStage

open Aeneas.Std
open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open NavierReciprocalGraphDecisionSource (metres)
open NonlinearWetStage (FrozenCell WeightedStages)
open ReciprocalGraph
open WetChartHandoff (Following SuccessorBranch carried)
open Physical (FollowingContact)
open scoped RealInnerProductSpace BigOperators Interval

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι]

local notation "V" => Coordinates (Fin n)
local notation "H" => HeightEnergy ι
local notation "Z" => EnergyState V H
local notation "X" => WeightedStages Z
local notation "Words" => StateWords (Fin n) (PhaseIndex ι)

private theorem height_error (metric : Metric V H) (stored exactEnd : Z) {radius : ℝ}
    (bound : ‖metric.state stored - metric.state exactEnd‖ ≤ radius) :
    ‖metric.height (stored.snd - exactEnd.snd)‖ ≤ radius := by
  rw [map_sub]
  exact (WithLp.norm_snd_le (p := 2) V (metric.state stored - metric.state exactEnd)).trans bound

/-- The endpoint enclosure applies directly to a decoded second-stage word.
The other stage still contributes to the certified joint error. -/
theorem stored_endpoint_error (σ : StageMetric V H) (words : Fin 2 → Words) (root : X) {error : ℝ}
    (bound : ‖System.stageCoordinates σ (fun j => (words j).decode) - root‖ ≤ error) :
    ‖σ.metric.state (words 1).decode - σ.metric.state (System.rawStages σ root 1)‖ ≤
      error / σ.stageFactor 1 := by
  simpa using System.endpoint_error σ bound

/-- Apply the checked comparison from the dyadic height scale to physical
stiffness at the last stage. -/
theorem endpoint_height_transfer (σ : StageMetric V H) (incoming : Metric V H)
    (words : Fin 2 → Words) (root : X) {error factor : ℝ}
    (bound : ‖System.stageCoordinates σ (fun j => (words j).decode) - root‖ ≤ error)
    (transfer : ∀ h, ‖incoming.height h‖ ≤ factor * ‖σ.metric.height h‖) (factorNonnegative : 0 ≤ factor) :
    ‖incoming.height ((words 1).decode.snd - (System.rawStages σ root 1).snd)‖ ≤
      factor * (error / σ.stageFactor 1) :=
  (transfer _).trans (mul_le_mul_of_nonneg_left
    (height_error σ.metric _ _ (stored_endpoint_error σ words root bound)) factorNonnegative)

private theorem height_measure (p : Parameters) (band : Band ι) (obs : HeightObserver) (metric : Metric V H)
    (scale : ∀ h, metric.height h = heightCoordinates p band (heightPhases h)) (h : H) :
    obs.measure p band (heightPhases h) = inner ℝ (observerDual p band (obs.weights band)) (metric.height h) := by
  rw [scale, obs.observe]

/-- The live observer evaluates the exact signed difference of the
decoded height words once, then uses the sum of the two physical radii. -/
theorem height_interval (p : Parameters) (band : Band ι) (obs : HeightObserver) (metric : Metric V H)
    (scale : ∀ h, metric.height h = heightCoordinates p band (heightPhases h))
    (centerBounds : PhaseIndex ι → Bounds) (weights : ∀ i, (centerBounds i).Contains (obs.weights band i))
    (stored exactHeight : H) {radius readoutRadius : ℝ}
    (bound : ‖metric.height (stored - exactHeight)‖ ≤ radius)
    (paid : ‖observerDual p band (obs.weights band)‖ * radius ≤ readoutRadius) :
    ((observerCenter centerBounds stored).inflate readoutRadius).Contains
      (obs.measure p band (heightPhases exactHeight)) := by
  have center : (observerCenter centerBounds stored).Contains (obs.measure p band (heightPhases stored)) := by
    rw [← obs.observe p band]
    exact observer_center_encloses p band _ _ weights _
  have error : |obs.measure p band (heightPhases stored) - obs.measure p band (heightPhases exactHeight)| ≤
      readoutRadius := by
    simp only [height_measure p band obs metric scale, ← inner_sub_right, ← map_sub]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left bound (norm_nonneg _)).trans paid)
  exact Bounds.inflate_contains center (by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans error)).2 error) ((abs_nonneg _).trans error)

variable {c : FrozenCell n ι} {b : c.Branch} {ball : c.Ball b} {candidate : c.StoredCandidate b ball}

/-- The two exact endpoints share the same B4 terminal words, B5
duration, wind and physical observer. The printed signed interval
pays both endpoint errors before conversion to femtometres. -/
theorem paired_height_enclosure (next : Following c) (frozen : SuccessorBranch c b candidate true)
    (s : System V H) (contact : FollowingContact candidate next s)
    (σ : StageMetric V H) (movingStored frozenStored : Fin 2 → Words) (movingRoot : X) (frozenRoot : Fin 2 → Z)
    (movingSolves : ∀ j, s.rawRow (System.rawStages σ movingRoot) j = 0)
    (frozenSolves : frozen.Solves next frozenRoot)
    {movingRadius frozenRadius readoutRadius : ℝ}
    (movingBound : ‖frozen.metric.height ((movingStored 1).decode.snd -
      (System.rawStages σ movingRoot 1).snd)‖ ≤ movingRadius)
    (frozenBound : ‖frozen.metric.state (frozenStored 1).decode - frozenRoot 1‖ ≤ frozenRadius)
    (obs : HeightObserver) (rootTwo : Bounds) (root : rootTwo.Contains (Real.sqrt 2))
    (waves : WaveWords ι) (waveMatch : ∀ i j, (waves i j).val = (c.rows.band.frequency i).wavevector j)
    (paid : ‖observerDual c.receipt.parameters c.rows.band (obs.weights c.rows.band)‖ *
      (movingRadius + frozenRadius) ≤ readoutRadius)
    (lower upper : I64) :
    let stored := (movingStored 1).decode.snd - (frozenStored 1).decode.snd
    let interval := (observerCenter (obs.weightBounds rootTwo waves) stored).inflate readoutRadius
    lower.val = ⌊interval.lower * 1000000000000000⌋ →
    upper.val = ⌈interval.upper * 1000000000000000⌉ →
    let read := fun h : H => obs.measure c.receipt.parameters c.rows.band (heightPhases h)
    let delta := read (System.rawStages σ movingRoot 1).snd - read (frozen.metric.unscale (frozenRoot 1)).snd
    (∀ j, s.rawRow (System.rawStages σ movingRoot) j = 0) ∧ frozen.Solves next frozenRoot ∧
    s.source = (carried c b candidate).decode ∧ s.duration = next.duration ∧ s.wind = next.wind ∧
    WetChartHandoff.followingGraph c b candidate true =
      Physical.graph c.receipt.parameters c.rows.band s.source.snd ∧
    (Bounds.mk (metres lower) (metres upper)).Contains delta := by
  intro stored interval floor ceil read delta
  let metric := frozen.metric
  let movingEnd := System.rawStages σ movingRoot 1
  let frozenEnd := metric.unscale (frozenRoot 1)
  let actual := movingEnd.snd - frozenEnd.snd
  have scale (h : H) : metric.height h = heightCoordinates c.receipt.parameters c.rows.band (heightPhases h) := by
    apply heightCoordinates_phase _ metric
    exact finiteMetric_height frozen.massFactor.upper frozen.massFactor.pivot _ frozen.massFactor.pivot_pos
      (phaseStiffness_pos c.receipt.parameters c.rows.band)
  have frozenHeight : ‖metric.height ((frozenStored 1).decode.snd - frozenEnd.snd)‖ ≤ frozenRadius :=
    height_error metric (frozenStored 1).decode frozenEnd
      (by simpa only [frozenEnd, Metric.state_unscale] using frozenBound)
  have shift : stored - actual =
      ((movingStored 1).decode.snd - movingEnd.snd) - ((frozenStored 1).decode.snd - frozenEnd.snd) := by
    dsimp only [stored, actual]
    abel_nf
  have combined : ‖metric.height (stored - actual)‖ ≤ movingRadius + frozenRadius := by
    rw [shift, map_sub]
    exact (norm_sub_le _ _).trans (add_le_add movingBound frozenHeight)
  have physicalDelta : read actual = delta := by
    simp only [read, actual, delta, height_measure c.receipt.parameters c.rows.band obs metric scale,
      map_sub, inner_sub_right, movingEnd, frozenEnd, metric]
  have sound : interval.Contains delta := by
    rw [← physicalDelta]
    exact height_interval c.receipt.parameters c.rows.band obs metric scale _
      (obs.weights_enclosed c.rows.band rootTwo root waves waveMatch) stored actual combined paid
  exact ⟨movingSolves, frozenSolves, contact.source, contact.duration, contact.wind, contact.incoming_graph,
    Bounds.femtometres_contains sound lower upper floor ceil⟩

private theorem velocity_error (metric : Metric V H) (stored exactEnd : Z) {radius : ℝ}
    (bound : ‖metric.state stored - metric.state exactEnd‖ ≤ radius) :
    ‖metric.velocity (stored.fst - exactEnd.fst)‖ ≤ radius := by
  rw [map_sub]
  exact (WithLp.norm_fst_le (p := 2) V (metric.state stored - metric.state exactEnd)).trans bound

/-- Apply the checked mass comparison from the dyadic factor to the
exact incoming wet mass. -/
theorem endpoint_velocity_transfer (σ : StageMetric V H) (incoming : Metric V H)
    (words : Fin 2 → Words) (root : X) {error factor : ℝ}
    (bound : ‖System.stageCoordinates σ (fun j => (words j).decode) - root‖ ≤ error)
    (transfer : ∀ v, ‖incoming.velocity v‖ ≤ factor * ‖σ.metric.velocity v‖) (factorNonnegative : 0 ≤ factor) :
    ‖incoming.velocity ((words 1).decode.fst - (System.rawStages σ root 1).fst)‖ ≤
      factor * (error / σ.stageFactor 1) :=
  (transfer _).trans (mul_le_mul_of_nonneg_left
    (velocity_error σ.metric _ _ (stored_endpoint_error σ words root bound)) factorNonnegative)

/-- The incoming mass norm divided by the square root of mass per area
is the Cartesian velocity RMS on that same zero-mean wet column. -/
theorem incoming_speed_rms (next : Following c) (frozen : SuccessorBranch c b candidate true)
    (s : System V H) (contact : FollowingContact candidate next s) (v : V) :
    let p := c.receipt.parameters
    let top := Physical.graph p c.rows.band s.source.snd
    Real.sqrt (GraphKinetic.columnMean p top (fun z x => ∑ i : Fin 3, c.velocity v z x i ^ 2) /
      GraphKinetic.columnMean p top (fun _ _ => 1)) =
      ‖frozen.metric.velocity v‖ / Real.sqrt (p.physical.1.density * p.physical.1.depth) := by
  intro p top
  let rho := p.physical.1.density
  let depth := p.physical.1.depth
  let profile (z : ℝ) (x : Horizontal) := ∑ i : Fin 3, c.velocity v z x i ^ 2
  have volume : GraphKinetic.columnMean p top (fun _ _ => 1) = depth := by
    rw [WetVolume.volume_per_area p (Physical.graph_smooth p c.rows.band s.source.snd).continuous,
      Physical.graph_mean_zero, add_zero]
  have square : ‖frozen.metric.velocity v‖ ^ 2 = inner ℝ v (rowMap frozen.mass v) := by
    rw [← frozen.massFactor.mass_eq (phaseStiffness p c.rows.band) (phaseStiffness_pos p c.rows.band)]
    simp only [SuccessorBranch.metric, Metric.mass, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearEquiv.coe_coe, real_inner_self_eq_norm_sq]
    rfl
  have mass : ‖frozen.metric.velocity v‖ ^ 2 = rho * GraphKinetic.columnMean p top profile := by
    rw [square, frozen.physicalMass, contact.incoming_graph]
    simp only [WetVolume.massPair, ← pow_two]
    change normalizedMean p (fun x => ∫ z in -depth..top x, rho * profile z x) =
      rho * normalizedMean p (GraphKinetic.columnIntegral p top profile)
    simp_rw [intervalIntegral.integral_const_mul]
    exact GraphKinetic.normalizedMean_const_mul p rho _
  have ratio : GraphKinetic.columnMean p top profile / depth =
      ‖frozen.metric.velocity v‖ ^ 2 / (rho * depth) := by
    rw [mass, mul_div_mul_left _ _ p.physical.2.density.ne']
  change Real.sqrt (GraphKinetic.columnMean p top profile / _) = _
  rw [volume, ratio, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Compare velocity differences in the common incoming wet metric. The
fixed positive normalization is the square root of mass per area. -/
theorem paired_velocity_rms (moving incoming : Metric V H)
    (movingStored frozenStored movingExact frozenExact : Z) {movingRadius frozenRadius factor normalization : ℝ}
    (movingBound : ‖moving.state movingStored - moving.state movingExact‖ ≤ movingRadius)
    (frozenBound : ‖incoming.state frozenStored - incoming.state frozenExact‖ ≤ frozenRadius)
    (transfer : ∀ v, ‖incoming.velocity v‖ ≤ factor * ‖moving.velocity v‖)
    (factorNonnegative : 0 ≤ factor) (normalizationPositive : 0 < normalization) :
    let speed := fun v : V => ‖incoming.velocity v‖ / normalization
    |speed (movingStored.fst - frozenStored.fst) - speed (movingExact.fst - frozenExact.fst)| ≤
      (factor * movingRadius + frozenRadius) / normalization := by
  intro speed
  dsimp only [speed]
  rw [← sub_div, abs_div, abs_of_pos normalizationPositive]
  apply div_le_div_of_nonneg_right _ normalizationPositive.le
  let a := movingStored.fst - frozenStored.fst
  let b := movingExact.fst - frozenExact.fst
  let S := incoming.velocity
  change |‖S a‖ - ‖S b‖| ≤ _
  calc
    _ ≤ ‖S a - S b‖ := abs_norm_sub_norm_le _ _
    _ = ‖S (movingStored.fst - movingExact.fst) - S (frozenStored.fst - frozenExact.fst)‖ := by
      rw [← map_sub, ← map_sub]
      congr 1
      dsimp only [a, b]
      abel_nf
    _ ≤ ‖S (movingStored.fst - movingExact.fst)‖ + ‖S (frozenStored.fst - frozenExact.fst)‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add
      ((transfer _).trans (mul_le_mul_of_nonneg_left (velocity_error moving _ _ movingBound) factorNonnegative))
      (velocity_error incoming _ _ frozenBound)

end
end Navier.FreeSurfaceResponseCurl.MovingWetStage
