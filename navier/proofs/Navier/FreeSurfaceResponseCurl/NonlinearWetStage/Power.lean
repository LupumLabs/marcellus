import Navier.FreeSurfaceResponseCurl.NonlinearWetStage.Certificate
import Navier.FreeSurfaceResponseCurl.NonlinearWetStage.Sensitivity
import Navier.FreeSurfaceResponseCurl.ProjectedKineticPower.Native

/-! Signed kinetic power at the local root. The native candidate's exact
signed accumulators are widened before the classifier is called. -/

namespace Navier.FreeSurfaceResponseCurl.NonlinearWetStage

open Aeneas.Std
open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open NavierKineticPowerSource
open ReciprocalGraph WetVolume ProjectedKineticPower
open GraphFlux (ExactSpectrum IntegerSpectrum graphFlux)
open GraphFlux.ExactSpectrum (value realRadical rational value_rational)
open GraphKinetic (kineticDensity value_continuous graphFlux_continuous value_eval)
open scoped BigOperators ContDiff RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

/-- Integer picowatt words emitted for the signed root interval, the
root RMS bound, and its inflation over the stored stage. -/
structure PowerWords (watts : Bounds) (cap inflation : ℝ) where
  lower : I64
  upper : I64
  rmsCap : I64
  perturbation : I64
  answer : PowerDecision
  lowerWord : lower.val = ⌊watts.lower * 1000000000000⌋
  upperWord : upper.val = ⌈watts.upper * 1000000000000⌉
  capWord : rmsCap.val = ⌈cap * 1000000000000⌉
  perturbationWord : perturbation.val = ⌈inflation * 1000000000000⌉
  called : classify lower upper rmsCap POWER_TOLERANCE_PW_M2 = Aeneas.Std.Result.ok (some answer)

namespace PowerWords

theorem ceiling_bound (word : I64) {v : ℝ} (rounded : word.val = ⌈v * 1000000000000⌉) :
    v ≤ wattsPerSquareMetre word.val := by
  rw [wattsPerSquareMetre, le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000), rounded]
  exact Int.le_ceil _

private theorem floor_bound (word : I64) {v : ℝ} (rounded : word.val = ⌊v * 1000000000000⌋) :
    wattsPerSquareMetre word.val ≤ v := by
  rw [wattsPerSquareMetre, div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000), rounded]
  exact Int.floor_le _

/-- The compiled decision applies to the root and its independent RMS cap. -/
theorem sound {watts : Bounds} {cap inflation root : ℝ} (words : PowerWords watts cap inflation)
    (enclosed : watts.Contains root) (rms : |root| ≤ cap) :
    (Bounds.mk (wattsPerSquareMetre words.lower.val) (wattsPerSquareMetre words.upper.val)).Contains root ∧
    inflation ≤ wattsPerSquareMetre words.perturbation.val ∧
    DecisionSound words.answer (wattsPerSquareMetre words.lower.val) (wattsPerSquareMetre words.upper.val)
      (wattsPerSquareMetre words.rmsCap.val) (15 / 100000000) root := by
  have lower := (floor_bound _ words.lowerWord).trans enclosed.1
  have upper := enclosed.2.trans (ceiling_bound _ words.upperWord)
  have capBound := rms.trans (ceiling_bound _ words.capWord)
  obtain ⟨answer, called, sound⟩ := classify_sound words.lower words.upper words.rmsCap
    POWER_TOLERANCE_PW_M2 lower upper capBound (by norm_num [POWER_TOLERANCE_PW_M2])
  rw [words.called] at called
  simp only [Aeneas.Std.Result.ok.injEq, Option.some.injEq] at called
  rw [← called, tolerance_wattsPerSquareMetre] at sound
  exact ⟨⟨lower, upper⟩, ceiling_bound _ words.perturbationWord, sound⟩


/-- The signed report and the actual product of the two root RMS omissions. -/
def Classifies {watts : Bounds} {cap inflation : ℝ} (words : PowerWords watts cap inflation)
    (power rmsProduct : ℝ) : Prop :=
  (Bounds.mk (wattsPerSquareMetre words.lower.val) (wattsPerSquareMetre words.upper.val)).Contains power ∧
  rmsProduct ≤ wattsPerSquareMetre words.rmsCap.val ∧
  DecisionSound words.answer (wattsPerSquareMetre words.lower.val) (wattsPerSquareMetre words.upper.val)
    (wattsPerSquareMetre words.rmsCap.val) (15 / 100000000) power

end PowerWords

namespace FrozenCell

variable {n : ℕ} {ι μ : Type} [Fintype ι]

local notation "V" => Coordinates (Fin n)
local notation "H" => HeightEnergy ι
local notation "Z" => EnergyState V H

variable (c : FrozenCell n ι)

def topVelocity (a : V) (x : Horizontal) : Coordinates (Fin 3) :=
  WithLp.toLp 2 (c.velocity a (c.rows.frozenGraph x) x)

def normal (a : V) : Horizontal → ℝ := graphFlux (c.velocity a) c.rows.frozenGraph

def kinetic (a : V) : Horizontal → ℝ :=
  fun x => kineticDensity c.rows.parameters.physical.1.density (c.velocity a) (c.rows.frozenGraph x) x

def defect [Fintype μ] (mask : Band μ) (a : V) : ℝ :=
  sensitivityDefect c.rows.parameters mask (c.kinetic a) (c.normal a)

def omissionProduct [Fintype μ] (mask : Band μ) (a : V) : ℝ :=
  rms c.rows.parameters (omitted c.rows.parameters mask (c.kinetic a)) *
    rms c.rows.parameters (omitted c.rows.parameters mask (c.normal a))

theorem topVelocity_continuous (a : V) : Continuous (c.topVelocity a) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i => value_continuous (c.velocity_smooth a i).continuous c.frozen_smooth.continuous

theorem topVelocity_sub (a b : V) : c.topVelocity (a - b) = c.topVelocity a - c.topVelocity b := by
  funext x
  apply PiLp.ext
  intro i
  simp only [topVelocity, PiLp.toLp_apply, Pi.sub_apply, PiLp.sub_apply, velocity, WetVolume.velocity,
    sub_mul, Finset.sum_sub_distrib]

theorem normal_continuous (a : V) : Continuous (c.normal a) :=
  graphFlux_continuous c.frozen_smooth fun i => (c.velocity_smooth a i).continuous

theorem normal_sub (a b : V) : c.normal (a - b) = c.normal a - c.normal b := by
  funext x
  have sub (i : Fin 3) : c.velocity (a - b) (c.rows.frozenGraph x) x i =
      c.velocity a (c.rows.frozenGraph x) x i - c.velocity b (c.rows.frozenGraph x) x i :=
    congrArg (fun y : Horizontal → Coordinates (Fin 3) => y x i) (c.topVelocity_sub a b)
  simp only [normal, graphFlux, Pi.sub_apply, sub, sub_mul, Finset.sum_sub_distrib]
  ring

theorem kinetic_eq_length (a : V) (x : Horizontal) : c.kinetic a x =
    c.rows.parameters.physical.1.density / 2 * ‖c.topVelocity a x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [kinetic, kineticDensity, topVelocity, Real.norm_eq_abs, sq_abs]

theorem kinetic_continuous (a : V) : Continuous (c.kinetic a) := by
  rw [show c.kinetic a = _ from funext (c.kinetic_eq_length a)]
  exact ((c.topVelocity_continuous a).norm.pow 2).const_mul _

/-- The full-band support check applies to every velocity trial column. -/
def CompleteNormal : Prop := ∀ a : V,
  c.normal a = surface c.rows.parameters c.rows.band (heightPhases (rowMap c.rows.trace.matrix a))

theorem defect_le_omissionProduct [Fintype μ] (mask : Band μ) (a : V) :
    |c.defect mask a| ≤ c.omissionProduct mask a := by
  rw [defect, sensitivityDefect, abs_neg]
  exact abs_meanProduct_le c.rows.parameters
    (omitted_continuous _ _ (c.kinetic_continuous a)) (omitted_continuous _ _ (c.normal_continuous a))

theorem admitted_omission_zero (complete : c.CompleteNormal) (a : V) :
    c.omissionProduct c.rows.band a = 0 := by
  unfold omissionProduct
  rw [complete a]
  simp [omitted, projectField, project_surface, rms, normalizedMean, patchMean_const]

theorem admitted_defect_zero (complete : c.CompleteNormal) (a : V) : c.defect c.rows.band a = 0 := by
  unfold defect sensitivityDefect
  rw [complete a]
  simp [omitted, projectField, project_surface, meanProduct, normalizedMean, patchMean_const]

/-- At the full mask the native zero interval and zero cap are sound at
every velocity in the trial space. -/
theorem admitted_root_decision (complete : c.CompleteNormal) (a : V)
    (words : PowerWords (Bounds.exact 0) 0 0) :
    (Bounds.mk (wattsPerSquareMetre words.lower.val) (wattsPerSquareMetre words.upper.val)).Contains
      (c.defect c.rows.band a) ∧
    DecisionSound words.answer (wattsPerSquareMetre words.lower.val) (wattsPerSquareMetre words.upper.val)
      (wattsPerSquareMetre words.rmsCap.val) (15 / 100000000) (c.defect c.rows.band a) := by
  have zero := c.admitted_defect_zero complete a
  have sound := words.sound (root := c.defect c.rows.band a) (by simp [zero, Bounds.contains_exact]) (by simp [zero])
  exact ⟨sound.1, sound.2.2⟩

/-- Exact Fourier arrays matched to the physical fields at these stored
stage coefficients. -/
structure PowerSample (a : V) where
  kineticSpectrum : ExactSpectrum
  normalSpectrum : ExactSpectrum
  kineticRows : IntegerSpectrum
  normalRows : IntegerSpectrum
  kineticField : ∀ x, value (c.rows.parameters.fundamental • x) kineticSpectrum = (c.kinetic a x : ℂ)
  normalField : ∀ x, value (c.rows.parameters.fundamental • x) normalSpectrum = (c.normal a x : ℂ)
  kineticMatches : kineticRows.Matches kineticSpectrum
  normalMatches : normalRows.Matches normalSpectrum


/-- Substitute the matched frozen graph into each exact Cartesian
profile reconstructed from the stage velocity words. -/
def storedTopSpectrum (words : StateWords (Fin n) (PhaseIndex ι)) (i : Fin 3) : ExactSpectrum :=
  (velocitySpectrum c.basis (storedVelocity words) i).eval c.chart

def storedKineticSpectrum (words : StateWords (Fin n) (PhaseIndex ι)) : ExactSpectrum :=
  rational (c.receipt.parametersQ.density / 2) * ∑ i, c.storedTopSpectrum words i ^ 2

def storedNormalSpectrum (words : StateWords (Fin n) (PhaseIndex ι)) (slope : Fin 2 → ExactSpectrum) : ExactSpectrum :=
  c.storedTopSpectrum words 2 - ∑ j, c.storedTopSpectrum words j.castSucc * slope j

private theorem storedTopSpectrum_value (matched : c.Matches) (words : StateWords (Fin n) (PhaseIndex ι))
    (i : Fin 3) (x : Horizontal) :
    value (c.rows.parameters.fundamental • x) (c.storedTopSpectrum words i) =
      (c.velocity words.decode.fst (c.rows.frozenGraph x) x i : ℂ) := by
  rw [matched.parameters, storedTopSpectrum, value_eval _ _ _ _ _ (chart_matches matched x)]
  rw [velocitySpectrum_match c.receipt.parameters c.basis, storedVelocity_decode]
  rfl

/-- Connect the integer signed Fourier arrays to the same decoded words
as the nonlinear residual. The slope array is from the frozen graph. -/
def sample_of_stored_words (matched : c.Matches) (words : StateWords (Fin n) (PhaseIndex ι))
    (slope : Fin 2 → ExactSpectrum)
    (slopeMatch : ∀ j x, value (c.rows.parameters.fundamental • x) (slope j) =
      (horizontalPartial c.rows.frozenGraph x j : ℂ))
    (kineticRows normalRows : IntegerSpectrum)
    (kineticMatch : kineticRows.Matches (c.storedKineticSpectrum words))
    (normalMatch : normalRows.Matches (c.storedNormalSpectrum words slope)) : c.PowerSample words.decode.fst where
  kineticSpectrum := c.storedKineticSpectrum words
  normalSpectrum := c.storedNormalSpectrum words slope
  kineticRows := kineticRows
  normalRows := normalRows
  kineticMatches := kineticMatch
  normalMatches := normalMatch
  kineticField := by
    intro x
    simp only [storedKineticSpectrum, map_mul, map_sum, map_pow, value_rational, c.storedTopSpectrum_value matched,
      Rat.cast_div, Rat.cast_ofNat]
    rw [kinetic, kineticDensity, matched.parameters]
    push_cast
    rfl
  normalField := by
    intro x
    simp only [storedNormalSpectrum, map_sub, map_sum, map_mul, c.storedTopSpectrum_value matched, slopeMatch]
    rw [normal, graphFlux]
    push_cast
    rfl

variable [Fintype μ]

namespace PowerSample

variable {c : FrozenCell n ι}

def rootTwo : Bounds := Interval.sqrt (Interval.exact 2)

def kineticOmitted {a : V} (sample : c.PowerSample a) (mask : Band μ) : ℝ :=
  sqrtUpper (Interval.embed rootTwo (nativeMeanSquare mask sample.kineticRows))

def normalOmitted {a : V} (sample : c.PowerSample a) (mask : Band μ) : ℝ :=
  sqrtUpper (Interval.embed rootTwo (nativeMeanSquare mask sample.normalRows))

def centerWork {a : V} (sample : c.PowerSample a) (mask : Band μ) : Bounds :=
  let work := Interval.embed rootTwo (-nativeSignedWork mask sample.kineticRows sample.normalRows)
  ⟨-work.upper, -work.lower⟩

theorem operands_sound {a : V} (sample : c.PowerSample a) (mask : Band μ) :
    (sample.centerWork mask).Contains (c.defect mask a) ∧
    rms c.rows.parameters (omitted c.rows.parameters mask (c.kinetic a)) ≤ sample.kineticOmitted mask ∧
    rms c.rows.parameters (omitted c.rows.parameters mask (c.normal a)) ≤ sample.normalOmitted mask := by
  obtain ⟨power, kineticSq, normalSq⟩ := native_accumulators_eq c.rows.parameters mask sample.kineticField
    sample.normalField sample.kineticRows sample.normalRows sample.kineticMatches sample.normalMatches
  have sqrtTwo : rootTwo.Contains (Real.sqrt 2) := Interval.sqrt_contains (Interval.exact_contains 2)
  have squareBound (rows : IntegerSpectrum) {x : ℝ} (pos : 0 ≤ x)
      (identity : realRadical (nativeMeanSquare mask rows) = x ^ 2) :
      x ≤ sqrtUpper (Interval.embed rootTwo (nativeMeanSquare mask rows)) := by
    have enclosed := Interval.embed_contains rootTwo sqrtTwo (nativeMeanSquare mask rows)
    rw [identity] at enclosed
    obtain ⟨positive, bound⟩ := sqrtUpper_sound enclosed
    exact (sq_le_sq₀ pos positive).mp bound
  refine ⟨?_, squareBound _ (Real.sqrt_nonneg _) kineticSq, squareBound _ (Real.sqrt_nonneg _) normalSq⟩
  have signed := Interval.embed_contains rootTwo sqrtTwo (-nativeSignedWork mask sample.kineticRows sample.normalRows)
  rw [map_neg, power] at signed
  simp only [centerWork, Bounds.Contains, defect, sensitivityDefect]
  exact ⟨by simpa only [neg_neg] using neg_le_neg signed.2,
    by simpa only [neg_neg] using neg_le_neg signed.1⟩

/-- Widen the signed center before applying the final integer rounding. -/
def widened {a : V} (sample : c.PowerSample a) (mask : Band μ) (deltaEnergy deltaNormal : ℝ) : Bounds :=
  Interval.grid ((sample.centerWork mask).inflate
    (deltaEnergy * (sample.normalOmitted mask + deltaNormal) + sample.kineticOmitted mask * deltaNormal))


abbrev ReportWords {a : V} (sample : c.PowerSample a) (mask : Band μ) (E F : ℝ) :=
  let K := sample.kineticOmitted mask
  let Q := sample.normalOmitted mask
  PowerWords (sample.widened mask E F) ((K + E) * (Q + F)) (E * (Q + F) + K * F)

end PowerSample

variable [DecidableEq ι] (b : c.Branch)

/-- The point-evaluation gain controls the Cartesian surface velocity.
The normal gain controls the omitted part of the same frozen trace. -/
structure TraceCaps (mask : Band μ) (theta tail : ℝ) (speed : Fin 2 → ℝ) : Prop where
  thetaNonnegative : 0 ≤ theta
  tailNonnegative : 0 ≤ tail
  evaluation : ∀ (a : V) x, ‖c.topVelocity a x‖ ≤ theta * ‖(b.metric c.rows).velocity a‖
  tailGain : ∀ a : V, rms c.rows.parameters (omitted c.rows.parameters mask (c.normal a)) ≤
    tail * ‖(b.metric c.rows).velocity a‖
  centerSpeed : ∀ j x, ‖c.topVelocity (b.stages j).decode.fst x‖ ≤ speed j

omit [Fintype μ] [DecidableEq ι] in
private theorem posterior_velocity {x y : Fin 2 → Z} {delta : ℝ} (bound : stageNorm (x - y) ≤ delta) (j : Fin 2) :
    ‖(x j).fst - (y j).fst‖ ≤ stageScale j * delta := by
  have nonnegative : 0 ≤ delta := (norm_nonneg _).trans bound
  refine (stage_velocity_error bound j).trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (stageScale_sound j) nonnegative

def candidateSpeed {ball : c.Ball b} (candidate : c.StoredCandidate b ball) (theta : ℝ)
    (centerSpeed : Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  centerSpeed j + theta * (stageScale j * c.distance b candidate.words)

def stageRadius {ball : c.Ball b} (candidate : c.StoredCandidate b ball) (j : Fin 2) : ℝ :=
  stageScale j * (c.beta b candidate.words candidate.forward / (1 - (ball.gain : ℝ)))

def energyChange {ball : c.Ball b} (candidate : c.StoredCandidate b ball) (theta : ℝ)
    (speed : Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  let du := theta * c.stageRadius b candidate j
  c.rows.parameters.physical.1.density * (c.candidateSpeed b candidate theta speed j + du / 2) * du

def normalChange {ball : c.Ball b} (candidate : c.StoredCandidate b ball) (tail : ℝ) (j : Fin 2) : ℝ :=
  tail * c.stageRadius b candidate j

omit [Fintype μ] [DecidableEq ι] in
/-- The later stage's velocity perturbation in the primal wet mass norm. -/
theorem stageRadius_sound {ball : c.Ball b} {root : Fin 2 → Z} (proved : c.LocalRoot b ball root)
    (candidate : c.StoredCandidate b ball) (j : Fin 2) :
    ‖(b.metric c.rows).velocity (((b.metric c.rows).unscale (root j)).fst - (candidate.words j).decode.fst)‖ ≤
      c.stageRadius b candidate j := by
  rw [map_sub, norm_sub_rev]
  simpa only [stageRadius, energy, Metric.state, Metric.unscale, WithLp.toLp_fst,
    ContinuousLinearEquiv.apply_symm_apply] using posterior_velocity (c.later_error b proved candidate) j

omit [DecidableEq ι] in
private theorem candidate_speed_upper {ball : c.Ball b} (candidate : c.StoredCandidate b ball)
    {mask : Band μ} {theta tail : ℝ} {speed : Fin 2 → ℝ} (caps : c.TraceCaps b mask theta tail speed)
    (j : Fin 2) (x : Horizontal) : ‖c.topVelocity (candidate.words j).decode.fst x‖ ≤
      c.candidateSpeed b candidate theta speed j := by
  let a := (candidate.words j).decode.fst
  let first := (b.stages j).decode.fst
  have variation : ‖(b.metric c.rows).velocity (a - first)‖ ≤ stageScale j * c.distance b candidate.words := by
    rw [map_sub]
    simpa only [a, first, energy, Metric.state, WithLp.toLp_fst] using
      posterior_velocity (c.distance_sound b candidate.words) j
  have split : c.topVelocity a x = c.topVelocity first x + c.topVelocity (a - first) x := by
    rw [c.topVelocity_sub, Pi.sub_apply, add_sub_cancel]
  change ‖c.topVelocity a x‖ ≤ _
  rw [split]
  exact (norm_add_le _ _).trans (add_le_add (caps.centerSpeed j x)
    ((caps.evaluation _ x).trans (mul_le_mul_of_nonneg_left variation caps.thetaNonnegative)))

omit [DecidableEq ι] in
/-- Kinetic and normal perturbations on the fixed graph, using the later
stage's own certified residual radius. -/
theorem stage_power_change {ball : c.Ball b} {root : Fin 2 → Z} (proved : c.LocalRoot b ball root)
    (candidate : c.StoredCandidate b ball) {mask : Band μ} {theta tail : ℝ} {speed : Fin 2 → ℝ}
    (caps : c.TraceCaps b mask theta tail speed) (j : Fin 2) :
    let a := (candidate.words j).decode.fst
    let z := ((b.metric c.rows).unscale (root j)).fst
    rms c.rows.parameters (omitted c.rows.parameters mask (c.kinetic z - c.kinetic a)) ≤
      c.energyChange b candidate theta speed j ∧
    rms c.rows.parameters (omitted c.rows.parameters mask (c.normal z - c.normal a)) ≤
      c.normalChange b candidate tail j := by
  dsimp only
  let a := (candidate.words j).decode.fst
  let z := ((b.metric c.rows).unscale (root j)).fst
  let eps := c.stageRadius b candidate j
  have stage := c.stageRadius_sound b proved candidate j
  have epsPos : 0 ≤ eps := (norm_nonneg _).trans stage
  have candidateBound := c.candidate_speed_upper b candidate caps j
  have speedPos : 0 ≤ c.candidateSpeed b candidate theta speed j :=
    (norm_nonneg _).trans (candidateBound 0)
  constructor
  · have contact : c.kinetic z - c.kinetic a = (fun x => c.rows.parameters.physical.1.density / 2 *
        ‖c.topVelocity a x + c.topVelocity (z - a) x‖ ^ 2 -
        c.rows.parameters.physical.1.density / 2 * ‖c.topVelocity a x‖ ^ 2) := by
      funext x
      simp only [Pi.sub_apply, c.kinetic_eq_length, c.topVelocity_sub, add_sub_cancel]
    change rms c.rows.parameters (omitted c.rows.parameters mask (c.kinetic z - c.kinetic a)) ≤ _
    rw [contact]
    exact omitted_energy_change_cap c.rows.parameters mask (c.topVelocity_continuous a)
      (c.topVelocity_continuous (z - a)) c.rows.parameters.physical.2.density.le speedPos
      caps.thetaNonnegative epsPos candidateBound
      (fun x => (caps.evaluation _ x).trans (mul_le_mul_of_nonneg_left stage caps.thetaNonnegative))
  · change rms c.rows.parameters (omitted c.rows.parameters mask (c.normal z - c.normal a)) ≤ _
    rw [← c.normal_sub]
    exact (caps.tailGain (z - a)).trans (mul_le_mul_of_nonneg_left stage caps.tailNonnegative)

omit [DecidableEq ι] in
/-- The signed interval and the independent RMS cap both enclose the root
associated with the same accepted first ball and later stage words. -/
theorem projected_root_decision {ball : c.Ball b} {root : Fin 2 → Z} (proved : c.LocalRoot b ball root)
    (candidate : c.StoredCandidate b ball) {mask : Band μ} {theta tail : ℝ} {speed : Fin 2 → ℝ}
    (caps : c.TraceCaps b mask theta tail speed) (j : Fin 2)
    (sample : c.PowerSample (candidate.words j).decode.fst) :
    let E := c.energyChange b candidate theta speed j
    let F := c.normalChange b candidate tail j
    let K := sample.kineticOmitted mask
    let Q := sample.normalOmitted mask
    let rootVelocity := ((b.metric c.rows).unscale (root j)).fst
    let rootWork := c.defect mask rootVelocity
    ∀ words : PowerWords (sample.widened mask E F) ((K + E) * (Q + F)) (E * (Q + F) + K * F),
      (Bounds.mk (wattsPerSquareMetre words.lower.val) (wattsPerSquareMetre words.upper.val)).Contains rootWork ∧
      |rootWork - c.defect mask (candidate.words j).decode.fst| ≤ wattsPerSquareMetre words.perturbation.val ∧
      c.omissionProduct mask rootVelocity ≤ wattsPerSquareMetre words.rmsCap.val ∧
      DecisionSound words.answer (wattsPerSquareMetre words.lower.val) (wattsPerSquareMetre words.upper.val)
        (wattsPerSquareMetre words.rmsCap.val) (15 / 100000000) rootWork := by
  intro E F K Q rootVelocity rootWork words
  let a := (candidate.words j).decode.fst
  let z := rootVelocity
  obtain ⟨centerSigned, centerK, centerQ⟩ := sample.operands_sound mask
  obtain ⟨ke, qe⟩ := c.stage_power_change b proved candidate caps j
  obtain ⟨changeBound, rootCap⟩ := root_power_bounds c.rows.parameters mask
    (c.kinetic_continuous a) (c.kinetic_continuous z) (c.normal_continuous a) (c.normal_continuous z)
    centerK centerQ ke qe
  have signedError : |rootWork - c.defect mask a| ≤ E * (Q + F) + K * F := changeBound
  have omissionBound : c.omissionProduct mask z ≤ (K + E) * (Q + F) := rootCap
  have magnitude : |rootWork| ≤ (K + E) * (Q + F) := (c.defect_le_omissionProduct mask z).trans omissionBound
  have nonnegative := (abs_nonneg _).trans signedError
  have inflated : (sample.widened mask E F).Contains rootWork := by
    apply Interval.grid_contains
    have squared := (sq_le_sq₀ (abs_nonneg _) nonnegative).2 signedError
    rw [sq_abs, ← neg_sub, neg_sq] at squared
    exact Bounds.inflate_contains centerSigned squared nonnegative
  obtain ⟨reported, inflation, answer⟩ := words.sound inflated magnitude
  exact ⟨reported, signedError.trans inflation, omissionBound.trans (PowerWords.ceiling_bound _ words.capWord), answer⟩

end FrozenCell
end
end Navier.FreeSurfaceResponseCurl.NonlinearWetStage
