import Navier.FreeSurfaceResponseCurl.WetSourceFamily.Endpoint
import Navier.FreeSurfaceResponseCurl.WetVolume.Readout

/-! Read the difference between the two exact endpoints for the same
source. Height is signed, and speed and curl are RMS differences. -/

namespace Navier.FreeSurfaceResponseCurl.WetSourceFamily

open Aeneas.Std (I64)
open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open NavierReciprocalGraphDecisionSource (metres)
open MovingWetStage NonlinearWetStage ReciprocalGraph
open WetChartHandoff (Following SuccessorBranch)
open scoped RealInnerProductSpace BigOperators Interval

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000

noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι]
  {c : FrozenCell n ι} {b : c.Branch} {ball : c.Ball b} {candidate : c.StoredCandidate b ball}
  {next : Following c} {s : System (Coordinates (Fin n)) (HeightEnergy ι)}
  {reference : SuccessorBranch c b candidate true} {pair : PairReplay candidate next s reference}

local notation "V" => Coordinates (Fin n)
local notation "H" => HeightEnergy ι
local notation "Z" => EnergyState V H
local notation "X" => WeightedStages Z

variable {d : EnergyState (Coordinates (Fin n)) (HeightEnergy ι)}
  {moving frozen : WeightedStages (EnergyState (Coordinates (Fin n)) (HeightEnergy ι))}
  {movingHeight movingVelocity frozenRadius : ℝ}

/-- The signed difference is centered at the two stored height words and
inflated once by the sum of the branch error bounds. The same theorem
applies to the origin and the centered quarter-square observer. -/
theorem PairReplay.Endpoints.height
    (ends : pair.Endpoints d moving frozen movingHeight movingVelocity frozenRadius) (obs : HeightObserver)
    (rootTwo : Bounds) (sqrtTwo : rootTwo.Contains (Real.sqrt 2))
    (waves : WaveWords ι) (waveMatch : ∀ i j, (waves i j).val = (c.rows.band.frequency i).wavevector j)
    {readoutRadius : ℝ}
    (paid : ‖observerDual c.receipt.parameters c.rows.band (obs.weights c.rows.band)‖ *
      (movingHeight + frozenRadius) ≤ readoutRadius)
    (lower upper : I64) :
    let stored := (pair.movingWords 1).decode.snd - (pair.frozenWords 1).decode.snd
    let interval := (observerCenter (obs.weightBounds rootTwo waves) stored).inflate readoutRadius
    lower.val = ⌊interval.lower * 1000000000000000⌋ →
    upper.val = ⌈interval.upper * 1000000000000000⌉ →
    let read := fun h : H => obs.measure c.receipt.parameters c.rows.band (heightPhases h)
    (Bounds.mk (metres lower) (metres upper)).Contains
      (read (pair.movingEnd moving).snd - read (pair.frozenEnd frozen).snd) := by
  intro stored interval floor ceil read
  let actual := (pair.movingEnd moving).snd - (pair.frozenEnd frozen).snd
  let metric := reference.metric
  have scale (h : H) : metric.height h = heightCoordinates c.receipt.parameters c.rows.band (heightPhases h) := by
    apply heightCoordinates_phase _ metric
    exact finiteMetric_height reference.massFactor.upper reference.massFactor.pivot _
      reference.massFactor.pivot_pos (phaseStiffness_pos c.receipt.parameters c.rows.band)
  have measure (h : H) : read h =
      inner ℝ (observerDual c.receipt.parameters c.rows.band (obs.weights c.rows.band)) (metric.height h) := by
    rw [scale, obs.observe]
  have shift : stored - actual =
      ((pair.movingWords 1).decode.snd - (pair.movingEnd moving).snd) -
        ((pair.frozenWords 1).decode.snd - (pair.frozenEnd frozen).snd) := by
    dsimp only [stored, actual]
    abel
  have heightError : ‖metric.height (stored - actual)‖ ≤ movingHeight + frozenRadius := by
    rw [shift, map_sub]
    exact (norm_sub_le _ _).trans (add_le_add ends.movingBound.heightError ends.frozenBound.heightError)
  have delta : read actual = read (pair.movingEnd moving).snd - read (pair.frozenEnd frozen).snd := by
    simp only [measure, actual, map_sub, inner_sub_right]
  rw [← delta]
  exact Bounds.femtometres_contains
    (height_interval c.receipt.parameters c.rows.band obs metric scale _
      (obs.weights_enclosed c.rows.band rootTwo sqrtTwo waves waveMatch) stored actual heightError paid)
    lower upper floor ceil

def nonnegativeInflate (interval : Bounds) (radius : ℝ) : Bounds :=
  ⟨max 0 (interval.lower - radius), interval.upper + radius⟩

private theorem nonnegativeInflate_contains {interval : Bounds} {stored exactValue radius : ℝ}
    (center : interval.Contains stored) (nonnegative : 0 ≤ exactValue)
    (error : |stored - exactValue| ≤ radius) :
    (nonnegativeInflate interval radius).Contains exactValue := by
  obtain ⟨lower, upper⟩ := abs_le.mp error
  refine ⟨max_le nonnegative ?_, ?_⟩
  · linarith only [center.1, upper]
  · change exactValue ≤ interval.upper + radius
    linarith only [center.2, lower]

def referenceSpeed (reference : SuccessorBranch c b candidate true) (v : V) : ℝ :=
  ‖reference.metric.velocity v‖ /
    Real.sqrt (c.receipt.parameters.physical.1.density * c.receipt.parameters.physical.1.depth)

def wetSpeed (p : Parameters) (band : Band ι) (velocity : V → Transport.SlabVelocity) (h : H) (v : V) : ℝ :=
  let top := Physical.graph p band h
  Real.sqrt (GraphKinetic.columnMean p top (fun z x => ∑ i : Fin 3, velocity v z x i ^ 2) /
    GraphKinetic.columnMean p top (fun _ _ => 1))

theorem wetSpeed_mass (physical : Physical.Assembly c.receipt.parameters c.rows.band c.velocity s)
    (h : H) (v : V) :
    wetSpeed c.receipt.parameters c.rows.band c.velocity h v =
      Real.sqrt (inner ℝ v (s.mass h v) /
        (c.receipt.parameters.physical.1.density * c.receipt.parameters.physical.1.depth)) := by
  let p := c.receipt.parameters
  let top := Physical.graph p c.rows.band h
  let rho := p.physical.1.density
  let depth := p.physical.1.depth
  let profile (z : ℝ) (x : Horizontal) := ∑ i : Fin 3, c.velocity v z x i ^ 2
  have volume : GraphKinetic.columnMean p top (fun _ _ => 1) = depth := by
    rw [WetVolume.volume_per_area p (Physical.graph_smooth p c.rows.band h).continuous,
      Physical.graph_mean_zero, add_zero]
  have mass : inner ℝ v (s.mass h v) = rho * GraphKinetic.columnMean p top profile := by
    rw [physical.mass]
    simp only [WetVolume.massPair, ← pow_two]
    change normalizedMean p (fun x => ∫ z in -depth..top x, rho * profile z x) =
      rho * normalizedMean p (GraphKinetic.columnIntegral p top profile)
    simp_rw [intervalIntegral.integral_const_mul]
    exact GraphKinetic.normalizedMean_const_mul p rho _
  change Real.sqrt (GraphKinetic.columnMean p top profile / _) =
    Real.sqrt (inner ℝ v (s.mass h v) / (rho * depth))
  rw [volume, mass, mul_div_mul_left _ _ p.physical.2.density.ne']

/-- First widen the paired speed in the nominal incoming chart. Its mass
normalization stays positive and is the same for every zero-mean chart. -/
theorem PairReplay.Endpoints.reference_speed
    (ends : pair.Endpoints d moving frozen movingHeight movingVelocity frozenRadius) (stored : Bounds)
    (center : stored.Contains
      (referenceSpeed reference ((pair.movingWords 1).decode.fst - (pair.frozenWords 1).decode.fst)))
    {radius : ℝ}
    (paid : (movingVelocity + frozenRadius) /
      Real.sqrt (c.receipt.parameters.physical.1.density * c.receipt.parameters.physical.1.depth) ≤ radius) :
    (nonnegativeInflate stored radius).Contains
      (referenceSpeed reference ((pair.movingEnd moving).fst - (pair.frozenEnd frozen).fst)) := by
  let p := c.receipt.parameters
  let scale := Real.sqrt (p.physical.1.density * p.physical.1.depth)
  have pos : 0 < scale := Real.sqrt_pos.mpr (mul_pos p.physical.2.density p.physical.2.depth)
  apply nonnegativeInflate_contains center (div_nonneg (norm_nonneg _) pos.le)
  unfold referenceSpeed
  rw [← sub_div, abs_div, abs_of_pos pos]
  apply le_trans _ paid
  apply div_le_div_of_nonneg_right _ pos.le
  apply (abs_norm_sub_norm_le _ _).trans
  rw [← map_sub, show
    ((pair.movingWords 1).decode.fst - (pair.frozenWords 1).decode.fst) -
        ((pair.movingEnd moving).fst - (pair.frozenEnd frozen).fst) =
      ((pair.movingWords 1).decode.fst - (pair.movingEnd moving).fst) -
        ((pair.frozenWords 1).decode.fst - (pair.frozenEnd frozen).fst) by abel, map_sub]
  exact (norm_sub_le _ _).trans (add_le_add ends.movingBound.velocityError ends.frozenBound.velocityError)

/-- A quadratic mass comparison changes the RMS factors by square roots.
The exact denominator is constant through the allowed graph changes. -/
theorem speed_on_perturbed_graph
    (physical : Physical.Assembly c.receipt.parameters c.rows.band c.velocity s)
    (h : H) (v : V) (fixed : Bounds) (contains : fixed.Contains (referenceSpeed reference v))
    {gamma : ℝ} (nonnegative : 0 ≤ gamma) (strict : gamma < 1)
    (below : (1 - gamma) * ‖reference.metric.velocity v‖ ^ 2 ≤ inner ℝ v (s.mass h v))
    (above : inner ℝ v (s.mass h v) ≤ (1 + gamma) * ‖reference.metric.velocity v‖ ^ 2) :
    (Bounds.mk (Real.sqrt (1 - gamma) * fixed.lower) (Real.sqrt (1 + gamma) * fixed.upper)).Contains
      (wetSpeed c.receipt.parameters c.rows.band c.velocity h v) := by
  let p := c.receipt.parameters
  let normalization := p.physical.1.density * p.physical.1.depth
  have pos : 0 < normalization := mul_pos p.physical.2.density p.physical.2.depth
  have lo := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right below pos.le)
  have hi := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right above pos.le)
  rw [mul_div_assoc, Real.sqrt_mul (sub_nonneg.mpr strict.le),
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at lo
  rw [mul_div_assoc, Real.sqrt_mul (by positivity : 0 ≤ 1 + gamma),
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hi
  rw [wetSpeed_mass physical]
  exact ⟨(mul_le_mul_of_nonneg_left contains.1 (Real.sqrt_nonneg _)).trans lo,
    hi.trans (mul_le_mul_of_nonneg_left contains.2 (Real.sqrt_nonneg _))⟩

/-- Refine the nominal-reference interval to an interval for the exact
paired speed on the common perturbed incoming graph. -/
theorem PairReplay.Endpoints.speed
    (ends : pair.Endpoints d moving frozen movingHeight movingVelocity frozenRadius) (stored : Bounds)
    (center : stored.Contains
      (referenceSpeed reference ((pair.movingWords 1).decode.fst - (pair.frozenWords 1).decode.fst)))
    {radius gamma : ℝ}
    (paid : (movingVelocity + frozenRadius) /
      Real.sqrt (c.receipt.parameters.physical.1.density * c.receipt.parameters.physical.1.depth) ≤ radius)
    (nonnegative : 0 ≤ gamma) (strict : gamma < 1)
    (massClose : ∀ v,
      let m := inner ℝ v (s.mass (s.shiftSource d).source.snd v)
      (1 - gamma) * ‖reference.metric.velocity v‖ ^ 2 ≤ m ∧
        m ≤ (1 + gamma) * ‖reference.metric.velocity v‖ ^ 2) :
    let fixed := nonnegativeInflate stored radius
    (Bounds.mk (Real.sqrt (1 - gamma) * fixed.lower) (Real.sqrt (1 + gamma) * fixed.upper)).Contains
      (wetSpeed c.receipt.parameters c.rows.band c.velocity (s.shiftSource d).source.snd
        ((pair.movingEnd moving).fst - (pair.frozenEnd frozen).fst)) := by
  intro fixed
  exact speed_on_perturbed_graph pair.contact.assembly _ _ fixed
    (ends.reference_speed stored center paid) nonnegative strict (massClose _).1 (massClose _).2

/-- Both solves use the same Cartesian mid-depth curl rows. Their
mass-dual bound acts on the sum of the two incoming velocity errors. -/
theorem PairReplay.Endpoints.curl
    (ends : pair.Endpoints d moving frozen movingHeight movingVelocity frozenRadius)
    (curlBand : Band ι) (rows : WetVolume.CurlIndex ι → V)
    (rowMatch : ∀ a x i,
      cartesianCurl (c.velocity a) (-c.receipt.parameters.physical.1.depth / 2) x i =
        surface c.receipt.parameters curlBand (fun m ph =>
          rowMap (fun j k => rows j k) a (i, m, ph)) x)
    (stored : Bounds)
    (center : stored.Contains (WetVolume.curlRms c.receipt.parameters
      (cartesianCurl (c.velocity ((pair.movingWords 1).decode.fst - (pair.frozenWords 1).decode.fst))
        (-c.receipt.parameters.physical.1.depth / 2))))
    {radius : ℝ}
    (paid : (movingVelocity + frozenRadius) * WetVolume.rowDualL2 reference.metric rows ≤ radius) :
    (nonnegativeInflate stored radius).Contains (WetVolume.curlRms c.receipt.parameters
      (cartesianCurl (c.velocity ((pair.movingEnd moving).fst - (pair.frozenEnd frozen).fst))
        (-c.receipt.parameters.physical.1.depth / 2))) := by
  apply nonnegativeInflate_contains center (Real.sqrt_nonneg _)
  apply le_trans _ paid
  rw [add_mul]
  exact WetVolume.midDepthCurl_error c.receipt.parameters curlBand (c.basis.field c.receipt.parameters)
    reference.metric reference.metric rows rowMatch _ _ _ _ _ _
    ends.movingBound.velocityError ends.frozenBound.velocityError

end
end Navier.FreeSurfaceResponseCurl.WetSourceFamily
