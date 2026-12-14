import Navier.FreeSurfaceResponseCurl.WetSourceFamily.Enclosure
import Navier.FreeSurfaceResponseCurl.MovingWetStage.Observations

/-! Bind both B5 equations to the same later B4 candidate, its exact
endpoint posterior, and the following physical receipt. -/

namespace Navier.FreeSurfaceResponseCurl.WetSourceFamily

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open MovingWetStage NonlinearWetStage ReciprocalGraph
open WetChartHandoff (Following SuccessorBranch carried)
open scoped ContDiff RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000

noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι]
  {c : FrozenCell n ι} {b : c.Branch} {ball : c.Ball b} (candidate : c.StoredCandidate b ball)

local notation "V" => Coordinates (Fin n)
local notation "H" => HeightEnergy ι
local notation "Z" => EnergyState V H
local notation "X" => WeightedStages Z
local notation "Words" => StateWords (Fin n) (PhaseIndex ι)

/-- The unweighted endpoint radius from the later B4 residual, measured
in the actual B4 frozen-chart mass and restoring stiffness. -/
def priorError : ℝ :=
  2 * (c.beta b candidate.words candidate.forward / (1 - (ball.gain : ℝ)))

/-- The perturbation is the exact B4 terminal endpoint minus the
decoded later stage-two words passed into the following cell. -/
def priorChange (b4Root : Fin 2 → Z) : Z :=
  (b.metric c.rows).unscale (b4Root 1) - (carried c b candidate).decode

theorem prior_change_bound {b4Root : Fin 2 → Z} (checked : c.LocalRoot b ball b4Root) :
    ‖(b.metric c.rows).state (priorChange candidate b4Root)‖ ≤ priorError candidate := by
  have stateSub (x y : Z) :
      (b.metric c.rows).state (x - y) = (b.metric c.rows).state x - (b.metric c.rows).state y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [Metric.state]
  rw [priorChange, stateSub, Metric.state_unscale, norm_sub_rev]
  exact c.later_endpoint_error b checked candidate

variable {candidate} {next : Following c} {s : System (Coordinates (Fin n)) (HeightEnergy ι)}

/-- Both branch equations use the exact prior endpoint as their common
source. The original receipt still supplies the duration and both winds. -/
theorem source_from_prior (contact : Physical.FollowingContact candidate next s) (b4Root : Fin 2 → Z) :
    let exactSource := (b.metric c.rows).unscale (b4Root 1)
    let t := s.shiftSource (priorChange candidate b4Root)
    t.source = exactSource ∧ t.freezeIncoming.source = exactSource ∧
      t.duration = next.duration ∧ t.freezeIncoming.duration = next.duration ∧
      t.wind = next.wind ∧ t.freezeIncoming.wind = next.wind := by
  have source : (s.shiftSource (priorChange candidate b4Root)).source =
      (b.metric c.rows).unscale (b4Root 1) := by
    change s.source + _ = _
    rw [contact.source, priorChange]
    abel
  exact ⟨source, source, contact.duration, contact.duration, contact.wind, contact.wind⟩

/-- The zero-perturbation instance of the incoming-chart family is
the existing frozen solve on the full carried height band. -/
theorem nominal_frozen_rows (contact : Physical.FollowingContact candidate next s)
    (frozen : SuccessorBranch c b candidate true) (z : Fin 2 → Z) (j : Fin 2) :
    s.freezeIncoming.rawRow z j = WithLp.ofLp (frozen.rawResidual next z j) := by
  have mass : frozen.metric.mass = s.mass s.source.snd := by
    rw [show frozen.metric.mass = rowMap frozen.mass from frozen.massFactor.mass_eq _ _]
    ext u : 1
    apply ext_inner_left ℝ
    intro test
    rw [frozen.physicalMass, contact.incoming_graph, contact.assembly.mass]
  have strain : rowMap frozen.strain = s.strain s.source.snd := by
    ext u : 1
    apply ext_inner_left ℝ
    intro test
    rw [frozen.physicalStrain, contact.incoming_graph, contact.assembly.strain]
  have trace : rowMap frozen.trace.matrix = s.trace s.source.snd := by
    ext u : 1
    apply PiLp.ext
    intro i
    have projected := congrFun (congrFun (frozen.physicalTrace u) i.1) i.2
    rw [contact.incoming_graph, ← contact.assembly.trace] at projected
    exact projected
  have stiff : frozen.metric.stiffness = s.stiffness := by
    ext h : 1
    apply PiLp.ext
    intro i
    rw [contact.assembly.stiffness]
    exact finiteMetric_stiffness frozen.massFactor.upper frozen.massFactor.pivot _
      frozen.massFactor.pivot_pos (phaseStiffness_pos c.receipt.parameters c.rows.band) h i
  have convection (u v : V) : frozen.convection u v = s.convection s.source.snd u v := by
    apply ext_inner_left ℝ
    intro test
    rw [SuccessorBranch.convection, weakBilinear_pair _ (WetChartHandoff.followingGraph_smooth _ _ _ _).continuous
      _ (c.basis.field_smooth c.receipt.parameters), contact.assembly.convection, contact.incoming_graph]
    rfl
  simp only [System.freezeIncoming, System.freezeAt, System.rawRow, SuccessorBranch.rawResidual,
    Metric.rawResidual, WithLp.ofLp_toLp, mass, strain, trace, stiff, contact.source, contact.duration, contact.wind,
    SuccessorBranch.effectiveLoad, convection]
  apply Prod.ext
  · dsimp only
    congr 2
    abel
  · rfl

/-- Containment of the new ball is checked using the two centers'
displacement and the two radii. -/
theorem nested_closedBall (center oldCenter : X) {radius oldRadius : ℝ}
    (fits : dist center oldCenter + radius ≤ oldRadius) :
    Metric.closedBall center radius ⊆ Metric.closedBall oldCenter oldRadius := by
  intro x inside
  rw [Metric.mem_closedBall] at inside ⊢
  exact (dist_triangle x center oldCenter).trans (by linarith only [inside, fits])

/-- The nominal root supplied by the new admission agrees with the
previous frozen posterior when its new ball is contained in the older
certified ball. The older coordinates here are the exact Radau metric. -/
theorem frozen_nominal_identity (contact : Physical.FollowingContact candidate next s)
    (frozen : SuccessorBranch c b candidate true) (oldCenter : Fin 2 → Z) (oldRoot : Fin 2 → Z)
    (center nominal : X) {radius oldRadius : ℝ}
    (inNew : nominal ∈ Metric.closedBall center radius)
    (nested : Metric.closedBall center radius ⊆
      Metric.closedBall (System.stageCoordinates (.reference frozen.metric) oldCenter) oldRadius)
    (rows : ∀ j, s.freezeIncoming.rawRow (System.rawStages (.reference frozen.metric) nominal) j = 0)
    (oldUnique : ∀ y, stageNorm (y - (fun j => frozen.metric.state (oldCenter j))) ≤ oldRadius →
      frozen.Solves next y → y = oldRoot) :
    unweigh nominal = oldRoot := by
  apply oldUnique
  · rw [← dist_weigh, weigh_unweigh]
    exact nested inNew
  · intro j
    apply WithLp.ofLp_injective 2
    rw [← nominal_frozen_rows contact frozen]
    exact rows j

/-- The two native word replays share the whole B4 basis and height band,
the later B4 source words, the prior physical metric and one B5 receipt.
Only their stage-coordinate factors, stored B5 states and ball witnesses
are branch-specific. The frozen replay uses the exact incoming metric. -/
structure PairReplay (candidate : c.StoredCandidate b ball) (next : Following c)
    (s : System V H) (reference : SuccessorBranch c b candidate true) where
  contact : Physical.FollowingContact candidate next s
  sourceRadius : ℝ
  posteriorUpper : priorError candidate ≤ sourceRadius
  movingMetric : StageMetric V H
  movingWords : Fin 2 → Words
  frozenWords : Fin 2 → Words
  moving : Replay .moving s movingMetric
    (System.stageCoordinates movingMetric (fun j => (movingWords j).decode)) (b.metric c.rows) sourceRadius
  frozen : Replay .incoming s (.reference reference.metric)
    (System.stageCoordinates (.reference reference.metric) (fun j => (frozenWords j).decode))
    (b.metric c.rows) sourceRadius
  wetSource : ∀ d, ‖(b.metric c.rows).state d‖ ≤ sourceRadius → ∀ x,
    c.receipt.parameters.physical.1.depth / 2 < c.receipt.parameters.physical.1.depth +
      Physical.graph c.receipt.parameters c.rows.band (s.shiftSource d).source.snd x
  wetStages : ∀ z ∈ Metric.closedBall
    (System.stageCoordinates movingMetric (fun j => (movingWords j).decode)) moving.radius,
    ∀ j x, 0 < c.receipt.parameters.physical.1.depth +
      Physical.graph c.receipt.parameters c.rows.band (System.rawStages movingMetric z j).snd x

namespace PairReplay

variable {reference : SuccessorBranch c b candidate true} (pair : PairReplay candidate next s reference)

structure Roots (d : Z) (moving frozen : X) : Prop where
  movingRoot : pair.moving.Root d moving
  frozenRoot : pair.frozen.Root d frozen
  incomingWet : ∀ x, c.receipt.parameters.physical.1.depth / 2 < c.receipt.parameters.physical.1.depth +
    Physical.graph c.receipt.parameters c.rows.band (s.shiftSource d).source.snd x
  movingWet : ∀ j x, 0 < c.receipt.parameters.physical.1.depth +
    Physical.graph c.receipt.parameters c.rows.band (System.rawStages pair.movingMetric moving j).snd x

/-- The same perturbation is used in both certified calls. In particular
the frozen graph is the perturbed incoming graph for its whole cell. -/
theorem roots (d : Z) (small : ‖(b.metric c.rows).state d‖ ≤ pair.sourceRadius) :
    ∃ moving frozen, pair.Roots d moving frozen := by
  obtain ⟨moving, movingRoot⟩ := pair.moving.root d small
  obtain ⟨frozen, frozenRoot⟩ := pair.frozen.root d small
  exact ⟨moving, frozen, movingRoot, frozenRoot, pair.wetSource d small,
    pair.wetStages moving movingRoot.inside⟩

/-- The admitted ball of the later B4 endpoint contains the actual
stiffly accurate B4 root, in the B4 metric used by both B5 replays. -/
theorem roots_from_prior {b4Root : Fin 2 → Z} (checked : c.LocalRoot b ball b4Root) :
    ∃ moving frozen, pair.Roots (priorChange candidate b4Root) moving frozen :=
  pair.roots _ ((prior_change_bound candidate checked).trans pair.posteriorUpper)

/-- The new incoming-chart replay recovers the nominal root already
certified by the previous frozen solve inside the original ball. -/
theorem frozen_nominal (radiusNonnegative : 0 ≤ pair.sourceRadius)
    (oldCenter oldRoot : Fin 2 → Z) {oldRadius : ℝ}
    (nested : dist (System.stageCoordinates (.reference reference.metric) (fun j => (pair.frozenWords j).decode))
      (System.stageCoordinates (.reference reference.metric) oldCenter) + pair.frozen.radius ≤ oldRadius)
    (oldUnique : ∀ y, stageNorm (y - (fun j => reference.metric.state (oldCenter j))) ≤ oldRadius →
      reference.Solves next y → y = oldRoot) :
    ∃ nominal, pair.frozen.Root 0 nominal ∧ unweigh nominal = oldRoot := by
  obtain ⟨nominal, checked⟩ := pair.frozen.root 0 (by simpa [Metric.state] using radiusNonnegative)
  refine ⟨nominal, checked, frozen_nominal_identity pair.contact reference oldCenter oldRoot
    _ nominal checked.inside (nested_closedBall _ _ nested) ?_ oldUnique⟩
  simpa only [shiftSource_zero, Chart.cell] using checked.solves

end PairReplay

end
end Navier.FreeSurfaceResponseCurl.WetSourceFamily
