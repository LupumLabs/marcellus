import Navier.FreeSurfaceResponseCurl.WetChartHandoff.StoredCell
import Navier.FreeSurfaceResponseCurl.WetVolume.Radau

/-! The following nonlinear wet solve carries the complete stored terminal
state. It uses one projected trace and its adjoint on each frozen chart. -/

namespace Navier.FreeSurfaceResponseCurl.WetChartHandoff

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open NonlinearWetStage ReciprocalGraph
open WetVolume (Ldl massPair viscousPair)
open GraphWindImpulse (Trajectory)
open GraphKinetic (advectiveBulk)
open scoped BigOperators ContDiff NNReal RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000

noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] (c : FrozenCell n ι)
  (b : c.Branch) {ball : c.Ball b} (candidate : c.StoredCandidate b ball)

local notation "V" => Coordinates (Fin n)
local notation "H" => HeightEnergy ι
local notation "Z" => EnergyState V H

/-- The original following receipt supplies the time and prescribed affine
load. Its flat endpoint is a receipt join and the nonlinear carry is
formed separately from the later B4 stage words. -/
structure Following where
  receipt : Trajectory
  joined : Continuation.ReceiptContact c.receipt.receipt receipt.receipt
  method : receipt.receipt.method = .RadauIIA

variable {c} in
def Following.wind (next : Following c) (j : Fin 2) : V := WithLp.toLp 2 (fun i =>
  normalizedMean c.receipt.parameters (fun x => ∑ a,
    c.basis.field c.receipt.parameters i 0 x a * next.receipt.applied (FrozenCell.timeNode j) x a))

def Following.duration (next : Following c) : ℝ := next.receipt.duration

omit [Fintype ι] in
theorem following_receipt_words (next : Following c) :
    next.duration = wordValue next.receipt.receipt.duration.bits.val ∧
      (Navier.FreeSurfaceResponseDetailSource.Commit.endpointTime c.receipt.receipt).bits =
        next.receipt.receipt.start.bits ∧
      ∀ m, c.receipt.endLoad m = next.receipt.startLoad m :=
  ⟨next.receipt.duration_word, next.joined.clock, next.joined.joinLoad_eq⟩

def carried : CellWords (ι := ι) (n := n) := candidate.words 1

def followingGraph (refresh : Bool) : Horizontal → ℝ :=
  if refresh then endpointGraph c (carried c b candidate) else c.rows.frozenGraph

theorem followingGraph_smooth (refresh : Bool) :
    ContDiff ℝ ∞ (followingGraph c b candidate refresh) := by
  cases refresh
  · exact c.frozen_smooth
  · exact frozenGeometry_smooth _ _ _ _

/-- Both branches use the same height space and initial state. Only the
geometry-dependent forms, trace and convection are branch-specific. The
matrix factors act on the exact rows enclosed by the native intervals. -/
structure SuccessorBranch (refresh : Bool) where
  mass : Matrix (Fin n) (Fin n) ℝ
  strain : Matrix (Fin n) (Fin n) ℝ
  massFactor : Ldl mass
  strainFactor : Ldl strain
  trace : Trace (Fin n) (PhaseIndex ι)
  physicalMass : ∀ a v, inner ℝ a (rowMap mass v) =
    massPair c.receipt.parameters (followingGraph c b candidate refresh) (c.velocity a) (c.velocity v)
  physicalStrain : ∀ a v, inner ℝ a (rowMap strain v) =
    viscousPair c.receipt.parameters (followingGraph c b candidate refresh) (c.velocity a) (c.velocity v)
  physicalTrace : IsGraphTrace c.receipt.parameters c.rows.band trace
    (followingGraph c b candidate refresh) c.velocity

namespace SuccessorBranch

variable {c b candidate} {refresh : Bool} (s : SuccessorBranch c b candidate refresh)

def metric : Metric V H := s.massFactor.metric (phaseStiffness c.receipt.parameters c.rows.band)
  (phaseStiffness_pos c.receipt.parameters c.rows.band)

def convection (_s : SuccessorBranch c b candidate refresh) : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  weakBilinear (wetTensor c.receipt.parameters (followingGraph c b candidate refresh)
    (c.basis.field c.receipt.parameters))

def effectiveLoad (next : Following c) (stage : Fin 2 → Z) (j : Fin 2) : V :=
  next.wind j - s.convection (stage j).fst (stage j).fst

def rawResidual (next : Following c) (stage : Fin 2 → Z) (j : Fin 2) : Z :=
  s.metric.rawResidual (rowMap s.strain) (rowMap s.trace.matrix) next.duration
    (carried c b candidate).decode (s.effectiveLoad next stage) stage j

def Solves (next : Following c) (stage : Fin 2 → Z) : Prop :=
  ∀ j, s.rawResidual next (fun k => s.metric.unscale (stage k)) j = 0

theorem convection_power (a : V) :
    inner ℝ a (s.convection a a) =
      advectiveBulk c.receipt.parameters (c.velocity a) (followingGraph c b candidate refresh) :=
  weakBilinear_pair c.receipt.parameters (followingGraph_smooth c b candidate refresh).continuous
    _ (c.basis.field_smooth c.receipt.parameters) a a a

/-- The pressure law uses the transpose of the same projected normal row
as the kinematic equation and acts on the complete carried height space. -/
theorem pressure_contact (a : V) (height : H) :
    inner ℝ a (- (rowMap s.trace.matrix).adjoint (s.metric.stiffness height)) =
      restoringWork c.receipt.parameters c.rows.band (followingGraph c b candidate refresh)
        (heightPhases height) (c.velocity a) := by
  apply graph_trace_pressure _ _ _ _ (followingGraph_smooth c b candidate refresh)
    _ (c.velocity_smooth ·) s.physicalTrace _ _ height a
  exact finiteMetric_stiffness s.massFactor.upper s.massFactor.pivot _ s.massFactor.pivot_pos
    (phaseStiffness_pos c.receipt.parameters c.rows.band)

theorem kinematics_contact (next : Following c) (stage : Fin 2 → Z) (solves : s.Solves next stage) (j : Fin 2) :
    let y := fun k => s.metric.unscale (stage k)
    let d := inverseTableau (fun k => y k - (carried c b candidate).decode) j
    heightPhases d.snd = (fun m ph => next.duration *
      projectedFlux c.receipt.parameters c.rows.band (followingGraph c b candidate refresh)
        (c.velocity (y j).fst) m ph) := by
  intro y d
  have row := congrArg (fun z : Z => z.snd) (solves j)
  change d.snd - next.duration • rowMap s.trace.matrix (y j).fst = 0 at row
  rw [sub_eq_zero.mp row]
  funext m ph
  change next.duration * heightPhases (rowMap s.trace.matrix (y j).fst) m ph = _
  rw [s.physicalTrace]

/-- The B5 kinetic, restoring and temporal account at the local nonlinear
root. The signed Cartesian convection work uses each stage's own velocity. -/
theorem physical_balance (next : Following c) (stage : Fin 2 → Z) (solves : s.Solves next stage) :
    let z := fun j => s.metric.unscale (stage j)
    let v := fun j => c.velocity (z j).fst
    let top := followingGraph c b candidate refresh
    let old := (carried c b candidate).decode
    WetVolume.energy c.receipt.parameters top s.metric c.velocity (z 1) +
      Temporal.radauLoss (s.metric.state old) stage +
      next.duration * Temporal.weighted (fun j => viscousPair c.receipt.parameters top (v j) (v j)) =
      WetVolume.energy c.receipt.parameters top s.metric c.velocity old +
        next.duration * Temporal.weighted (fun j => inner ℝ (z j).fst (next.wind j) -
          advectiveBulk c.receipt.parameters (v j) top) := by
  intro z v top old
  have scaled := (nonlinear_iff_raw_zero s.metric (rowMap s.strain) (rowMap s.trace.matrix)
    next.duration old next.wind s.convection stage).mpr solves
  have linear : Stages (s.metric.viscous (rowMap s.strain)) (s.metric.flux (rowMap s.trace.matrix))
      next.duration (s.metric.state old)
      (fun j => WithLp.toLp 2 (s.metric.dual (s.effectiveLoad next z j), 0)) stage := by
    have matchLoad (j : Fin 2) :
        WithLp.toLp 2 (s.metric.dual (s.effectiveLoad next z j), (0 : H)) =
          velocityLoad (s.metric.dual (next.wind j)) -
            velocityLoad (energyBilinear s.metric s.convection (stage j).fst (stage j).fst) := by
      apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp [effectiveLoad, z, Metric.unscale, velocityLoad, map_sub]
    simpa only [matchLoad, NonlinearStages] using scaled
  have mass (a v : V) : inner ℝ a (s.metric.mass v) =
      massPair c.receipt.parameters top (c.velocity a) (c.velocity v) := by
    rw [show s.metric.mass = rowMap s.mass from s.massFactor.mass_eq _ _]
    exact s.physicalMass a v
  have balance := WetVolume.radau_energy c.receipt.parameters top s.metric c.velocity
    mass (rowMap s.strain) s.physicalStrain (rowMap s.trace.matrix) next.duration old _ stage linear
  simpa only [z, v, top, effectiveLoad, inner_sub_right, convection_power] using balance

/-- The exact root is unique in the measured contraction ball, and the
returned candidate pays its own recomputed residual. The result is
conditional on the common stored B4 source used in both B5 branches. -/
theorem later_endpoint_bound (next : Following c) (center later : Fin 2 → Z)
    {r β βLater A : ℝ} (J : Fin 2 → ℝ) {gain : ℝ≥0}
    (radius : 0 ≤ r) (beta : 0 ≤ β) (betaLater : 0 ≤ βLater)
    (centerResidual : s.metric.budget (rowMap s.strain) (rowMap s.trace.matrix) next.duration
      (carried c b candidate).decode (s.effectiveLoad next center) center ≤ β ^ 2)
    (laterResidual : s.metric.budget (rowMap s.strain) (rowMap s.trace.matrix) next.duration
      (carried c b candidate).decode (s.effectiveLoad next later) later ≤ βLater ^ 2)
    (inside : stageNorm ((fun j => s.metric.state (later j)) - (fun j => s.metric.state (center j))) ≤ r)
    (A_nonneg : 0 ≤ A)
    (quadratic : ∀ u v, ‖energyBilinear s.metric s.convection u v‖ ≤ A * ‖u‖ * ‖v‖)
    (J_bound : ∀ j v, ‖jacobian (energyBilinear s.metric s.convection) (s.metric.state (center j)).fst v‖ ≤
      J j * ‖v‖)
    (bound : ∀ j, next.duration * (J j + 2 * A * (r / weightRoot j)) ≤ (gain : ℝ))
    (contracting : gain < 1) (invariant : β ≤ (1 - (gain : ℝ)) * r) :
    ∃ root, s.Solves next root ∧
      stageNorm (root - (fun j => s.metric.state (center j))) ≤ r ∧
      (∀ other, stageNorm (other - (fun j => s.metric.state (center j))) ≤ r →
        s.Solves next other → other = root) ∧
      ‖s.metric.state (later 1) - root 1‖ ≤ 2 * (βLater / (1 - (gain : ℝ))) ∧
      ∀ observer : H, |inner ℝ observer (s.metric.state (later 1) - root 1).snd| ≤
        2 * ‖observer‖ * (βLater / (1 - (gain : ℝ))) := by
  obtain ⟨root, solved, contained, _, _, _, unique, posterior⟩ :=
    certify_wet_local_step s.metric (rowMap s.strain) s.strainFactor.nonnegative
      (rowMap s.trace.matrix) next.receipt.duration_pos (carried c b candidate).decode next.wind
      s.convection center J radius beta centerResidual A_nonneg quadratic J_bound bound contracting invariant
  obtain ⟨_, endpoint, observer⟩ := posterior later inside betaLater laterResidual
  exact ⟨root, solved, contained, unique, endpoint, observer⟩

end SuccessorBranch
end
end Navier.FreeSurfaceResponseCurl.WetChartHandoff
