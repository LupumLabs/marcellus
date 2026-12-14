import Navier.FreeSurfaceResponseCurl.NonlinearWetStage.Convection
import Navier.FreeSurfaceResponseCurl.ProjectedKineticPower.Replay
import Navier.FreeSurfaceResponseCurl.WetVolume.Certificate
import Navier.NonlinearWetSource.Meaning

/-! The native residual and ball membership use the same frozen matrices,
source, wind, and decoded candidate words. -/

namespace Navier.FreeSurfaceResponseCurl.NonlinearWetStage

open Aeneas.Std
open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open NavierReciprocalGraphDecisionSource (inverseCoefficient weight)
open ReciprocalGraph WetVolume ProjectedKineticPower
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (value)
open Transport (SlabVelocity SlabScalar SmoothVelocity)
open scoped BigOperators ContDiff NNReal RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "V" => Coordinates (Fin n)
local notation "H" => HeightEnergy ι
local notation "Z" => EnergyState V H
local notation "Words" => StateWords (Fin n) (PhaseIndex ι)

/-- One frozen wet B4 cell. The dense mass and strain are the wet
Cartesian forms on the same graph used for the full reciprocal trace. -/
structure FrozenCell (n : ℕ) (ι : Type) where
  receipt : GraphWindImpulse.Trajectory
  rows : StepRows (Fin n) ι
  basis : CartesianBasis (Fin n)
  graph : ExactSpectrum

namespace FrozenCell

variable (c : FrozenCell n ι)

def chart : ExactSpectrum := WetVolume.chart c.receipt.parametersQ.depth c.graph

def mass : Matrix (Fin n) (Fin n) ℝ :=
  massMatrix c.receipt.parametersQ c.chart c.basis.spectrum

def strain : Matrix (Fin n) (Fin n) ℝ :=
  viscousMatrix c.receipt.parametersQ c.chart (c.basis.gradient c.receipt.parametersQ)

def velocity : V → SlabVelocity := WetVolume.velocity (c.basis.field c.receipt.parameters)

def convection : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  weakBilinear (wetTensor c.receipt.parameters c.rows.frozenGraph (c.basis.field c.receipt.parameters))

def timeNode (j : Fin 2) : ℝ := if j = 0 then 1 / 3 else 1

/-- Match the native operand ordering and Cartesian source reconstruction
to the original committed B4 cell. The wind is the fixed-reference weak
load of the original affine traction at the Radau nodes. -/
structure Matches : Prop where
  method : c.receipt.receipt.method = .RadauIIA
  parameters : c.rows.parameters = c.receipt.parameters
  duration : c.rows.duration = (c.receipt.duration : ℝ)
  sourceGraph : c.rows.frozenGraph = c.receipt.graph 0
  sourceVelocity : c.velocity c.rows.source.decode.fst = c.receipt.velocity 0
  graph : ∀ x, value (c.rows.parameters.fundamental • x) c.graph = (c.rows.frozenGraph x : ℂ)
  wind : ∀ j i, c.rows.wind j i = normalizedMean c.receipt.parameters (fun x =>
    ∑ a, c.basis.field c.receipt.parameters i 0 x a * c.receipt.applied (timeNode j) x a)
  trace : IsGraphTrace c.rows.parameters c.rows.band c.rows.trace c.rows.frozenGraph c.velocity

omit [DecidableEq ι] in
variable {c} in
theorem chart_matches (matched : c.Matches) (x : Horizontal) :
    value (c.receipt.parameters.fundamental • x) c.chart =
      (depthCoordinate c.receipt.parameters (c.rows.frozenGraph x) : ℂ) := by
  exact chart_value c.receipt.parameters c.receipt.parametersQ.depth rfl c.graph c.rows.frozenGraph
    (by simpa only [matched.parameters] using matched.graph) x

omit [DecidableEq ι] in
theorem frozen_smooth : ContDiff ℝ ∞ c.rows.frozenGraph :=
  frozenGeometry_smooth c.rows.parameters c.rows.band false c.rows.source.decode.snd

omit [Fintype ι] [DecidableEq ι] in
theorem velocity_smooth (a : V) : SmoothVelocity (c.velocity a) :=
  WetVolume.velocity_smooth _ (c.basis.field_smooth c.receipt.parameters) a

omit [DecidableEq ι] in
theorem forms_match (matched : c.Matches) (test a : V) :
    inner ℝ test (rowMap c.mass a) = massPair c.rows.parameters c.rows.frozenGraph (c.velocity test) (c.velocity a) ∧
    inner ℝ test (rowMap c.strain a) = viscousPair c.rows.parameters c.rows.frozenGraph (c.velocity test) (c.velocity a) := by
  rw [matched.parameters]
  exact exactMatrix_pair c.receipt.parametersQ c.chart c.frozen_smooth.continuous (chart_matches matched)
    (c.basis.field c.receipt.parameters) (c.basis.field_smooth c.receipt.parameters)
    c.basis.spectrum (c.basis.gradient c.receipt.parametersQ) (c.basis.spectrum_match c.receipt.parameters)
    (c.basis.gradient_match c.receipt.parametersQ) test a

omit [DecidableEq ι] in
/-- This equality binds the stored stage word evaluation to the nonlinear
operator used on arbitrary real stages at the root. -/
theorem convection_stage_words (matched : c.Matches) (words : Words) :
    c.convection words.decode.fst words.decode.fst =
      stageWeakLoad c.receipt.parametersQ c.chart c.basis (storedVelocity words) := by
  apply PiLp.ext
  intro i
  rw [convection, weakBilinear_physical _ c.frozen_smooth.continuous _
    (c.basis.field_smooth c.receipt.parameters),
    stageWeakLoad_physical c.receipt.parametersQ c.chart c.rows.frozenGraph (chart_matches matched),
    storedVelocity_decode]
  rfl

abbrev Branch := AuditedBranch n ι c.mass c.strain

variable (b : c.Branch)

def energy (words : Words) : Z := (b.metric c.rows).state words.decode

def selfConsistent (x : Fin 2 → Z) : Prop :=
  let s := b.metric c.rows
  let y := fun j => s.unscale (x j)
  ∀ j, s.rawResidual (rowMap c.strain) (rowMap c.rows.trace.matrix) c.rows.duration c.rows.source.decode
    (fun k => c.rows.wind k - c.convection (y k).fst (y k).fst) y j = 0

private def timeRow {α : Type} (source : α → ℝ) (state : Fin 2 → α → ℝ) (j : Fin 2) (i : α) : Bounds :=
  Interval.dot Finset.univ (fun k => Interval.exact (inverseCoefficient j k))
    (fun k => (Interval.exact (state k i)).sub (Interval.exact (source i)))

private theorem timeRow_contains {α : Type} (source : α → ℝ) (state : Fin 2 → α → ℝ)
    (j : Fin 2) (i : α) :
    (timeRow source state j i).Contains (∑ k, inverseCoefficient j k * (state k i - source i)) :=
  Interval.dot_contains Finset.univ (fun _ _ => Interval.exact_contains _)
    (fun _ _ => Bounds.sub_contains (Interval.exact_contains _) (Interval.exact_contains _))

/-- Raw nonlinear momentum row enclosed in the native order of operations.
The rounded convection row is subtracted from the original wind inside
this stage's spatial term. -/
def momentum (words : Fin 2 → Words) (j : Fin 2) (i : Fin n) : Bounds :=
  let mass := Interval.dot Finset.univ (b.massRows.intervals i)
    (timeRow (fun k => c.rows.source.decode.fst k) (fun l k => (words l).decode.fst k) j)
  let strain := Interval.dot Finset.univ (b.strainRows.intervals i)
    (fun k => Interval.exact ((words j).decode.fst k))
  let pressure := Interval.dot Finset.univ (fun h => Interval.grid (c.rows.trace.intervals h i))
    (fun h => Interval.mul (Interval.exact (phaseStiffness c.rows.parameters c.rows.band h))
      (Interval.exact ((words j).decode.snd h)))
  let rootTwo := Interval.sqrt (Interval.exact 2)
  let a := storedVelocity (words j)
  let acceleration := accelerationSpectrum (velocitySpectrum c.basis a)
    (gradientSpectrum c.receipt.parametersQ c.basis a)
  forcedMomentumBounds mass strain pressure (Interval.exact c.rows.duration)
    (Interval.exact (c.rows.wind j i)) (loadBounds c.receipt.parametersQ c.chart c.basis acceleration rootTwo i)

private theorem momentum_contains (words : Fin 2 → Words) (j : Fin 2) (i : Fin n) :
    (c.momentum b words j i).Contains
      (((b.metric c.rows).rawResidual (rowMap c.strain) (rowMap c.rows.trace.matrix) c.rows.duration
        c.rows.source.decode (effectiveWind c.rows.wind (fun k =>
          storedStageForce c.receipt.parametersQ c.chart c.basis (words k))) (fun k => (words k).decode) j).fst i) := by
  let s := b.metric c.rows
  let d := inverseTableau (fun k => (words k).decode - c.rows.source.decode) j
  let z := (words j).decode
  have velTime (k : Fin n) : (timeRow (fun i => c.rows.source.decode.fst i)
      (fun l i => (words l).decode.fst i) j k).Contains (d.fst k) := by
    have time := timeRow_contains (fun i => c.rows.source.decode.fst i) (fun l i => (words l).decode.fst i) j k
    rw [Fin.sum_univ_two] at time
    simpa only [d, inverseTableau_source, Fin.sum_univ_two, WithLp.add_fst, WithLp.smul_fst,
      WithLp.sub_fst, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using time
  have cPos := phaseStiffness_pos c.rows.parameters c.rows.band
  have massEq : s.mass = rowMap c.mass := b.massFactor.mass_eq _ cPos
  have restoring (h : PhaseIndex ι) : s.stiffness z.snd h =
      phaseStiffness c.rows.parameters c.rows.band h * z.snd h :=
    finiteMetric_stiffness _ _ _ b.massFactor.pivot_pos cPos _ _
  apply forcedMomentumBounds_contains s (rowMap c.strain) (rowMap c.rows.trace.matrix)
    c.rows.duration c.rows.source.decode c.rows.wind
    (fun k => storedStageForce c.receipt.parametersQ c.chart c.basis (words k)) _ j i
  · change Bounds.Contains _ (s.mass d.fst i)
    rw [massEq, rowMap_apply]
    exact Interval.dot_contains Finset.univ (fun k _ => b.massRows.contains i k) (fun k _ => velTime k)
  · rw [rowMap_apply]
    exact Interval.dot_contains Finset.univ (fun k _ => b.strainRows.contains i k) (fun _ _ => Interval.exact_contains _)
  · change Bounds.Contains _ ((rowMap c.rows.trace.matrix).adjoint (s.stiffness z.snd) i)
    rw [rowMap_adjoint]
    simp only [restoring]
    exact Interval.dot_contains Finset.univ (fun h _ => Interval.grid_contains (c.rows.trace.contained h i))
      (fun _ _ => Interval.mul_contains (Interval.exact_contains _) (Interval.exact_contains _))
  · exact Interval.exact_contains _
  · exact Interval.exact_contains _
  · exact loadBounds_contains _ _ _ _ _ (Interval.sqrt_contains (Interval.exact_contains 2)) _

def height (words : Fin 2 → Words) (j : Fin 2) (h : PhaseIndex ι) : Bounds :=
  ({ b with stages := words } : c.Branch).heightRow c.rows j h

def ForwardChecked (words : Fin 2 → Words) (forward : Fin 2 → Fin n → Bounds) : Prop :=
  ∀ j, b.massFactor.forward (c.momentum b words j) (forward j)

def budget (words : Fin 2 → Words) (forward : Fin 2 → Fin n → Bounds) : Bounds :=
  replayBudgetBounds b.massFactor (phaseStiffness c.rows.parameters c.rows.band) forward (c.height b words)

/-- The same positive wet LDL factor is used on both candidates' own
recomputed momentum rows. The height residual uses the primal stiffness. -/
theorem budget_contains (matched : c.Matches) (words : Fin 2 → Words) (forward : Fin 2 → Fin n → Bounds)
    (checked : c.ForwardChecked b words forward) :
    (c.budget b words forward).Contains
      ((b.metric c.rows).budget (rowMap c.strain) (rowMap c.rows.trace.matrix) c.rows.duration
        c.rows.source.decode (fun k => c.rows.wind k - c.convection (words k).decode.fst (words k).decode.fst)
        (fun k => (words k).decode)) := by
  simp_rw [c.convection_stage_words matched]
  apply replayBudgetBounds_contains b.massFactor (phaseStiffness c.rows.parameters c.rows.band)
    (phaseStiffness_pos c.rows.parameters c.rows.band) (rowMap c.strain) (rowMap c.rows.trace.matrix)
    c.rows.duration c.rows.source.decode c.rows.wind
    (fun k => storedStageForce c.receipt.parametersQ c.chart c.basis (words k)) _
    (c.momentum b words) forward (c.height b words) (c.momentum_contains b words) _ checked
  intro j h
  exact ({ b with stages := words } : c.Branch).heightRow_contains c.rows j h

/-- Separate primal mass and stiffness check for candidate displacement
from the first replay center. -/
def displacementBounds (words : Fin 2 → Words) : Bounds :=
  Bounds.sum Finset.univ fun j =>
    let dv := fun i => Interval.exact ((words j).decode.fst i - (b.stages j).decode.fst i)
    let dh := fun i => Interval.exact ((words j).decode.snd i - (b.stages j).decode.snd i)
    let md := fun i => Interval.dot Finset.univ (b.massRows.intervals i) dv
    let height := Bounds.sum Finset.univ (fun h => Interval.mul
      (Interval.exact (phaseStiffness c.rows.parameters c.rows.band h)) (Interval.square (dh h)))
    Interval.mul (Interval.exact (weight j)) (Interval.add (Interval.dot Finset.univ dv md) height)

omit [DecidableEq ι] in
private theorem energy_sub (x y : Z) :
    (b.metric c.rows).state (x - y) = (b.metric c.rows).state x - (b.metric c.rows).state y := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [Metric.state]

omit [DecidableEq ι] in
theorem displacementBounds_contains (words : Fin 2 → Words) :
    (c.displacementBounds b words).Contains (stageNorm ((fun j => c.energy b (words j)) -
      (fun j => c.energy b (b.stages j))) ^ 2) := by
  rw [stageNorm_sq]
  apply Bounds.sum_contains
  intro j _
  apply Interval.mul_contains (Interval.exact_contains _)
  let diff := (words j).decode - (b.stages j).decode
  change Bounds.Contains _ (‖c.energy b (words j) - c.energy b (b.stages j)‖ ^ 2)
  rw [energy, energy, ← c.energy_sub b, WithLp.prod_norm_sq_eq_of_L2]
  change Bounds.Contains _ (‖(b.metric c.rows).velocity diff.fst‖ ^ 2 + ‖(b.metric c.rows).height diff.snd‖ ^ 2)
  have mass : ‖(b.metric c.rows).velocity diff.fst‖ ^ 2 = inner ℝ diff.fst (rowMap c.mass diff.fst) := by
    rw [← b.massFactor.mass_eq _ (phaseStiffness_pos c.rows.parameters c.rows.band), Metric.mass,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    rfl
  have height : ‖(b.metric c.rows).height diff.snd‖ ^ 2 =
      ∑ h, phaseStiffness c.rows.parameters c.rows.band h * diff.snd h ^ 2 :=
    finiteMetric_primal b.massFactor.upper b.massFactor.pivot _ b.massFactor.pivot_pos
      (phaseStiffness_pos c.rows.parameters c.rows.band) diff.snd
  rw [mass, height]
  apply Interval.add_contains
  · simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    simp_rw [mul_comm (rowMap c.mass diff.fst _)]
    apply Interval.dot_contains Finset.univ
    · exact fun _ _ => Interval.exact_contains _
    · intro i _
      rw [rowMap_apply]
      exact Interval.dot_contains Finset.univ (fun k _ => b.massRows.contains i k)
        (fun _ _ => Interval.exact_contains _)
  · exact Bounds.sum_contains fun _ _ => Interval.mul_contains (Interval.exact_contains _)
      (Interval.square_contains (Interval.exact_contains _))

/-- The exact nonnegative square root is rounded outward on the same
160-bit grid as the residual and displacement operations. -/
def sqrtUpper (q : Bounds) : ℝ := (Interval.sqrt (Interval.exact q.upper)).upper

theorem sqrtUpper_sound {q : Bounds} {x : ℝ} (hx : q.Contains x) :
    0 ≤ sqrtUpper q ∧ x ≤ sqrtUpper q ^ 2 :=
  Real.sqrt_le_iff.mp ((Real.sqrt_le_sqrt hx.2).trans
    (Interval.sqrt_contains (Interval.exact_contains q.upper)).2)

def beta (words : Fin 2 → Words) (forward : Fin 2 → Fin n → Bounds) : ℝ :=
  sqrtUpper (c.budget b words forward)

def distance (words : Fin 2 → Words) : ℝ := sqrtUpper (c.displacementBounds b words)

/-- The native membership gate takes the square root after normalizing
the squared displacement by the first ball radius. -/
def relativeDistance (words : Fin 2 → Words) (radius : ℝ) : ℝ :=
  sqrtUpper (Bounds.exact ((c.displacementBounds b words).upper / radius ^ 2))

omit [DecidableEq ι] in
theorem relativeDistance_sound (words : Fin 2 → Words) {radius : ℝ} (positive : 0 < radius) :
    stageNorm ((fun j => c.energy b (words j)) - (fun j => c.energy b (b.stages j))) / radius ≤
      c.relativeDistance b words radius := by
  have h := div_le_div_of_nonneg_right (c.displacementBounds_contains b words).2 (sq_nonneg radius)
  rw [← div_pow] at h
  have root := Real.sqrt_le_sqrt h
  have nonnegative : 0 ≤ stageNorm ((fun j => c.energy b (words j)) -
      (fun j => c.energy b (b.stages j))) / radius := div_nonneg (norm_nonneg _) positive.le
  rw [Real.sqrt_sq nonnegative] at root
  exact root.trans (Interval.sqrt_contains (Interval.exact_contains _)).2

theorem beta_sound (matched : c.Matches) (words : Fin 2 → Words) (forward : Fin 2 → Fin n → Bounds)
    (checked : c.ForwardChecked b words forward) :
    0 ≤ c.beta b words forward ∧
    (b.metric c.rows).budget (rowMap c.strain) (rowMap c.rows.trace.matrix) c.rows.duration
      c.rows.source.decode (fun k => c.rows.wind k - c.convection (words k).decode.fst (words k).decode.fst)
      (fun k => (words k).decode) ≤ c.beta b words forward ^ 2 :=
  sqrtUpper_sound (c.budget_contains b matched words forward checked)

omit [DecidableEq ι] in
theorem distance_sound (words : Fin 2 → Words) :
    stageNorm ((fun j => c.energy b (words j)) - (fun j => c.energy b (b.stages j))) ≤ c.distance b words := by
  have h := sqrtUpper_sound (c.displacementBounds_contains b words)
  exact (sq_le_sq₀ (norm_nonneg _) h.1).mp h.2

end FrozenCell
end
end Navier.FreeSurfaceResponseCurl.NonlinearWetStage
