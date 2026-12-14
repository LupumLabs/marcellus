import Navier.FreeSurfaceResponseCurl.WetSourceFamily.Bookends

/-! Pay the source-induced shift and the nominal candidate's error at
the last Radau stage of each branch. -/

namespace Navier.FreeSurfaceResponseCurl.WetSourceFamily

open MovingWetStage NonlinearWetStage ReciprocalGraph
open WetChartHandoff (Following SuccessorBranch)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι]
  {c : FrozenCell n ι} {b : c.Branch} {ball : c.Ball b} {candidate : c.StoredCandidate b ball}

local notation "V" => Coordinates (Fin n)
local notation "H" => HeightEnergy ι
local notation "Z" => EnergyState V H
local notation "X" => WeightedStages Z

structure EndpointWithin (metric : Metric V H) (stored exactEnd : Z) (height velocity : ℝ) : Prop where
  heightError : ‖metric.height (stored.snd - exactEnd.snd)‖ ≤ height
  velocityError : ‖metric.velocity (stored.fst - exactEnd.fst)‖ ≤ velocity

theorem EndpointWithin.of_state (metric : Metric V H) {stored exactEnd : Z} {radius : ℝ}
    (bound : ‖metric.state stored - metric.state exactEnd‖ ≤ radius) :
    EndpointWithin metric stored exactEnd radius radius := by
  constructor
  · rw [map_sub]
    exact (WithLp.norm_snd_le (p := 2) V (metric.state stored - metric.state exactEnd)).trans bound
  · rw [map_sub]
    exact (WithLp.norm_fst_le (p := 2) V (metric.state stored - metric.state exactEnd)).trans bound

/-- Transfer the last-stage source shift from the branch coordinates to
the common physical reference factors, and add the nominal errors. -/
theorem EndpointWithin.add_shift (σ : StageMetric V H) (reference : Metric V H)
    (stored : Z) (nominal perturbed : X) {height velocity heightFactor velocityFactor shift : ℝ}
    (nominalBound : EndpointWithin reference stored (System.rawStages σ nominal 1) height velocity)
    (perturbation : ‖perturbed - nominal‖ ≤ shift)
    (heightNonnegative : 0 ≤ heightFactor) (velocityNonnegative : 0 ≤ velocityFactor)
    (heightTransfer : ∀ h, ‖reference.height h‖ ≤ heightFactor * ‖σ.metric.height h‖)
    (velocityTransfer : ∀ v, ‖reference.velocity v‖ ≤ velocityFactor * ‖σ.metric.velocity v‖) :
    EndpointWithin reference stored (System.rawStages σ perturbed 1)
      (height + heightFactor * (shift / σ.stageFactor 1))
      (velocity + velocityFactor * (shift / σ.stageFactor 1)) := by
  let u := System.rawStages σ nominal 1
  let v := System.rawStages σ perturbed 1
  have prior : EndpointWithin σ.metric u v (shift / σ.stageFactor 1) (shift / σ.stageFactor 1) :=
    .of_state σ.metric (System.endpoint_error σ (by simpa only [norm_sub_rev] using perturbation))
  have h : ‖reference.height (u.snd - v.snd)‖ ≤ heightFactor * (shift / σ.stageFactor 1) :=
    (heightTransfer _).trans (mul_le_mul_of_nonneg_left prior.heightError heightNonnegative)
  have w : ‖reference.velocity (u.fst - v.fst)‖ ≤ velocityFactor * (shift / σ.stageFactor 1) :=
    (velocityTransfer _).trans (mul_le_mul_of_nonneg_left prior.velocityError velocityNonnegative)
  constructor
  · change ‖reference.height (stored.snd - v.snd)‖ ≤ _
    rw [show stored.snd - v.snd = (stored.snd - u.snd) + (u.snd - v.snd) by abel, map_add]
    exact (norm_add_le _ _).trans (add_le_add nominalBound.heightError h)
  · change ‖reference.velocity (stored.fst - v.fst)‖ ≤ _
    rw [show stored.fst - v.fst = (stored.fst - u.fst) + (u.fst - v.fst) by abel, map_add]
    exact (norm_add_le _ _).trans (add_le_add nominalBound.velocityError w)

namespace PairReplay

variable {next : Following c} {s : System (Coordinates (Fin n)) (HeightEnergy ι)}
  {reference : SuccessorBranch c b candidate true} (pair : PairReplay candidate next s reference)

def movingEnd (x : X) : Z := System.rawStages pair.movingMetric x 1

def frozenEnd (_pair : PairReplay candidate next s reference) (x : X) : Z :=
  System.rawStages (.reference reference.metric) x 1

def movingShift : ℝ := pair.moving.sourceDefect / (1 - pair.moving.nominalGain)

def frozenShift : ℝ :=
  (pair.frozen.sourceDefect + pair.frozen.sourceGain * pair.frozen.centerError) / (1 - pair.frozen.nominalGain)

structure Endpoints (d : Z) (moving frozen : X) (movingHeight movingVelocity frozenRadius : ℝ) : Prop where
  roots : pair.Roots d moving frozen
  movingBound : EndpointWithin reference.metric (pair.movingWords 1).decode (pair.movingEnd moving)
    movingHeight movingVelocity
  frozenBound : EndpointWithin reference.metric (pair.frozenWords 1).decode (pair.frozenEnd frozen)
    frozenRadius frozenRadius

/-- Start with the two nominal endpoint errors. The incoming-only
branch uses its original frozen posterior, linked by ball containment.
Its extra forcing is integrated only as far as the new root's radius. -/
theorem endpoints (d : Z) (small : ‖(b.metric c.rows).state d‖ ≤ pair.sourceRadius)
    (movingNominal : X)
    (movingIn : movingNominal ∈ Metric.closedBall
      (System.stageCoordinates pair.movingMetric (fun j => (pair.movingWords j).decode)) pair.moving.radius)
    (movingSolves : ∀ j, s.rawRow (System.rawStages pair.movingMetric movingNominal) j = 0)
    (movingForce : ∀ d, ‖(b.metric c.rows).state d‖ ≤ pair.sourceRadius →
      ∀ x ∈ Metric.closedBall (System.stageCoordinates pair.movingMetric (fun j => (pair.movingWords j).decode))
        pair.moving.radius,
      ‖pair.moving.preconditioner (s.sourceForcing pair.movingMetric x d)‖ ≤ pair.moving.sourceDefect)
    (frozenOldCenter oldRoot : Fin 2 → Z) {oldRadius : ℝ}
    (nested : dist (System.stageCoordinates (.reference reference.metric) (fun j => (pair.frozenWords j).decode))
      (System.stageCoordinates (.reference reference.metric) frozenOldCenter) + pair.frozen.radius ≤ oldRadius)
    (oldUnique : ∀ y, stageNorm (y - (fun j => reference.metric.state (frozenOldCenter j))) ≤ oldRadius →
      reference.Solves next y → y = oldRoot)
    {height velocity oldError heightFactor velocityFactor : ℝ}
    (movingBound : EndpointWithin reference.metric (pair.movingWords 1).decode (pair.movingEnd movingNominal)
      height velocity)
    (oldBound : ‖reference.metric.state (pair.frozenWords 1).decode - oldRoot 1‖ ≤ oldError)
    (heightNonnegative : 0 ≤ heightFactor) (velocityNonnegative : 0 ≤ velocityFactor)
    (heightTransfer : ∀ h, ‖reference.metric.height h‖ ≤ heightFactor * ‖pair.movingMetric.metric.height h‖)
    (velocityTransfer : ∀ v, ‖reference.metric.velocity v‖ ≤ velocityFactor *
      ‖pair.movingMetric.metric.velocity v‖) :
    ∃ moving frozen, pair.Endpoints d moving frozen
      (height + heightFactor * (pair.movingShift / pair.movingMetric.stageFactor 1))
      (velocity + velocityFactor * (pair.movingShift / pair.movingMetric.stageFactor 1))
      (oldError + 2 * pair.frozenShift) := by
  obtain ⟨frozenNominal, fNominal, same⟩ :=
    pair.frozen_nominal ((norm_nonneg _).trans small) frozenOldCenter oldRoot nested oldUnique
  obtain ⟨moving, frozen, roots⟩ := pair.roots d small
  have moveShift : ‖moving - movingNominal‖ ≤ pair.movingShift := by
    apply pair.moving.source_shift d roots.movingRoot.inside movingIn roots.movingRoot.solves movingSolves
    change ‖pair.moving.preconditioner
      ((s.shiftSource d).residual pair.movingMetric moving - s.residual pair.movingMetric moving)‖ ≤ _
    rw [s.residual_shiftSource]
    exact movingForce d small moving roots.movingRoot.inside
  have freezeShift : ‖frozen - frozenNominal‖ ≤ pair.frozenShift :=
    pair.frozen.source_shift_from_center d small roots.frozenRoot fNominal.inside
      (by simpa only [shiftSource_zero] using fNominal.solves)
  have exactOld : pair.frozenEnd frozenNominal = reference.metric.unscale (oldRoot 1) := by
    change reference.metric.unscale (unweigh frozenNominal 1) = _
    rw [same]
  have frozenBound : EndpointWithin reference.metric (pair.frozenWords 1).decode (pair.frozenEnd frozenNominal)
      oldError oldError :=
    .of_state reference.metric (by simpa only [exactOld, Metric.state_unscale] using oldBound)
  refine ⟨moving, frozen, ⟨roots, ?_, ?_⟩⟩
  · exact EndpointWithin.add_shift pair.movingMetric reference.metric _ _ _ movingBound moveShift
      heightNonnegative velocityNonnegative heightTransfer velocityTransfer
  · have lastScale : pair.frozenShift / (1 / 2 : ℝ) = 2 * pair.frozenShift := by ring
    simpa only [frozenEnd, StageMetric.reference, weightRoot_last, one_mul, lastScale] using
      EndpointWithin.add_shift (.reference reference.metric) reference.metric _ _ _ frozenBound freezeShift
        zero_le_one zero_le_one (fun _ => by simp [StageMetric.reference]) (fun _ => by simp [StageMetric.reference])

/-- The actual B4 endpoint supplies the common source for both endpoint bounds. -/
def endpoints_from_prior {b4Root : Fin 2 → Z} (checked : c.LocalRoot b ball b4Root) :=
  pair.endpoints (priorChange candidate b4Root) ((prior_change_bound candidate checked).trans pair.posteriorUpper)

end PairReplay

end
end Navier.FreeSurfaceResponseCurl.WetSourceFamily
