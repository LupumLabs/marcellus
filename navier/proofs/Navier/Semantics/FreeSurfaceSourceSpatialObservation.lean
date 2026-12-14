import Navier.Semantics.FreeSurfaceFiniteFootprint
import Navier.Semantics.FreeSurfaceSourceHeightExposure

/-! Scalar physical observations of the actual admitted primary-mode source history.
The footprint is fixed. Density shutters retain original mass and covered contributions.
The half-open source history is an integration representative, not an atomic event trace. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceSpatialObservation

open MeasureTheory Set FreeSurfaceCellCertificate FreeSurfacePhysical FreeSurfaceHilbert
  FreeSurfaceStateSpace FreeSurfaceTimeRegularization FreeSurfaceSourceCell FreeSurfaceSourceDual
  FreeSurfaceSourceReconstruction FreeSurfaceSourceJoin FreeSurfaceSourcePrefix
  FreeSurfaceSourceGlobalCertificate FreeSurfaceSourceLoadComparison FreeSurfaceSourceHeightExposure
  FreeSurfaceEvolutionWeakSolution FreeSurfaceHorizontalRealization FreeSurfaceFiniteFootprint
open scoped BigOperators RealInnerProductSpace ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def primaryWavevector : Wavevector := ![1, 0]

def primaryFrequency : FreeSurfaceModeFamily.Frequency :=
  ⟨primaryWavevector, by intro h; have h0 := congrFun h 0; norm_num [primaryWavevector] at h0⟩

theorem primary_unit : FreeSurfaceModeFamily.waveNumber primaryFrequency = 1 := by
  norm_num [FreeSurfaceModeFamily.waveNumber, FreeSurfaceModeFamily.waveSquare,
    primaryFrequency, primaryWavevector]

theorem primary_restoringWeight (p : Point) :
    FreeSurfaceModeFamily.restoringWeight (toPositivePoint p) primaryFrequency = kappa p.1 :=
  FreeSurfaceModeFamily.restoringWeight_unit (toPositivePoint p) primaryFrequency primary_unit

inductive Observable where
  | height
  | slope (direction : Horizontal)

def realization (observable : Observable) (a : PhaseVector) : Horizontal → ℝ :=
  match observable with
  | .height => FreeSurfaceHorizontalRealization.height primaryWavevector a
  | .slope d => FreeSurfaceHorizontalRealization.slope primaryWavevector a d

def observationRow (r : Rectangle) (observable : Observable) : PhaseVector :=
  match observable with
  | .height => moment r primaryWavevector
  | .slope d => slopeMoment r primaryWavevector d

def observation (r : Rectangle) (observable : Observable) : PhaseVector →L[ℝ] ℝ :=
  innerSL ℝ (observationRow r observable)

theorem observation_denotes (r : Rectangle) (observable : Observable) (a : PhaseVector) :
    r.mean (realization observable a) = observation r observable a := by
  cases observable with
  | height => exact mean_height r primaryWavevector a
  | slope d => exact mean_slope r primaryWavevector a d

theorem observation_bound (r : Rectangle) (observable : Observable) (a : PhaseVector) :
    |observation r observable a| ≤ ‖observationRow r observable‖ * ‖a‖ := by
  exact norm_inner_le_norm (𝕜 := ℝ) (observationRow r observable) a

theorem slope_row_norm (r : Rectangle) (d : Horizontal) :
    ‖observationRow r (.slope d)‖ = |d 0| * ‖moment r primaryWavevector‖ := by
  rw [observationRow, slopeMoment_norm]
  simp [directionFactor, angle, primaryWavevector]

def spatialExposure (r : Rectangle) (observable : Observable) (shutter observed : ℝ → ℝ)
    (coefficients : ℝ → PhaseVector) : ℝ :=
  (originalMass shutter)⁻¹ * ∫ t, observed t * r.mean (realization observable (coefficients t))

theorem spatialExposure_denotes (r : Rectangle) (observable : Observable)
    (shutter observed : ℝ → ℝ) (coefficients : ℝ → PhaseVector)
    (integrable : Integrable (fun t => observed t • coefficients t)) :
    spatialExposure r observable shutter observed coefficients =
      observation r observable ((originalMass shutter)⁻¹ • ∫ t, observed t • coefficients t) := by
  simp only [spatialExposure, observation_denotes]
  have commute := (observation r observable).integral_comp_comm integrable
  simpa only [map_smul, smul_eq_mul] using congrArg
    (fun value : ℝ => (originalMass shutter)⁻¹ * value) commute

theorem scalar_difference_bound (r : Rectangle) (observable : Observable) {a b : PhaseVector} {B : ℝ}
    (bound : ‖a - b‖ ≤ B) :
    |observation r observable a - observation r observable b| ≤ ‖observationRow r observable‖ * B := by
  rw [← map_sub]
  exact (observation_bound r observable (a - b)).trans
    (mul_le_mul_of_nonneg_left bound (norm_nonneg _))

theorem source_cell_q44_start (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) (x : Horizontal) :
    realization .height
        (physicalHeight (actualPhysicalPoint r parameters) (sourceState r parameters start start)) x =
      Real.sqrt 2 *
        (((Word.wordValue (Evolution.phaseWord r.eta_start 0) : ℝ) / 2 ^ 44) * Real.cos (x 0) +
          ((Word.wordValue (Evolution.phaseWord r.eta_start 1) : ℝ) / 2 ^ 44) * Real.sin (x 0)) := by
  rw [realization, height_apply]
  obtain ⟨h0, _⟩ := source_height_q44_endpoints r parameters start 0
  obtain ⟨h1, _⟩ := source_height_q44_endpoints r parameters start 1
  rw [h0, h1]
  simp [angle, primaryWavevector]

theorem source_cell_q44_end (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) (x : Horizontal) :
    realization .height
        (physicalHeight (actualPhysicalPoint r parameters)
          (sourceState r parameters start (start + step))) x =
      Real.sqrt 2 *
        (((Word.wordValue (Evolution.phaseWord r.eta_end 0) : ℝ) / 2 ^ 44) * Real.cos (x 0) +
          ((Word.wordValue (Evolution.phaseWord r.eta_end 1) : ℝ) / 2 ^ 44) * Real.sin (x 0)) := by
  rw [realization, height_apply]
  obtain ⟨_, h0⟩ := source_height_q44_endpoints r parameters start 0
  obtain ⟨_, h1⟩ := source_height_q44_endpoints r parameters start 1
  rw [h0, h1]
  simp [angle, primaryWavevector]

section Execution
variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets receipts final remaining}

def sourceSpatialExposure (view : ExecutionView execution) (start : ℝ) (r : Rectangle)
    (observable : Observable) (shutter observed : ℝ → ℝ) : ℝ :=
  spatialExposure r observable shutter observed (heightHistory view start)

def referenceSpatialExposure (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (r : Rectangle) (observable : Observable) (shutter observed : ℝ → ℝ)
    (U : ℝ → X (view.point ⟨0, nonempty⟩)) : ℝ :=
  spatialExposure r observable shutter observed (fun t => physicalHeight (view.point ⟨0, nonempty⟩) (U t))

def postExposureCap (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (initial : X (view.point ⟨0, nonempty⟩)) (shutter observed : ℝ → ℝ) : ℝ :=
  (1 / (originalMass shutter * heightScale (view.point ⟨0, nonempty⟩))) *
    ∑ i : Fin receipts.length, ∫ t in cellStart start i.val..cellStart start i.val + step,
      observed t * postStateCap view nonempty start external initial i t

def preExposureCap (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (initial : X (view.point ⟨0, nonempty⟩)) (shutter observed : ℝ → ℝ) : ℝ :=
  (1 / (originalMass shutter * heightScale (view.point ⟨0, nonempty⟩))) *
    ∑ i : Fin receipts.length, ∫ t in cellStart start i.val..cellStart start i.val + step,
      observed t * preStateCap view nonempty start external initial i t

theorem sourceSpatialExposure_denotes (view : ExecutionView execution)
    (start : ℝ) (r : Rectangle) (observable : Observable) (shutter observed : ℝ → ℝ)
    (integrable : Integrable (fun t => observed t • heightHistory view start t))
    (support : ∀ t ∉ Icc start (cellStart start receipts.length), observed t = 0) :
    sourceSpatialExposure view start r observable shutter observed =
      observation r observable (sourceExposure view start shutter observed) := by
  rw [sourceSpatialExposure, spatialExposure_denotes r observable _ _ _ integrable,
    sourceExposure_eq_global view start shutter observed support]

theorem referenceSpatialExposure_denotes (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (r : Rectangle) (observable : Observable)
    (shutter observed : ℝ → ℝ) (U : ℝ → X (view.point ⟨0, nonempty⟩))
    (integrable : Integrable (fun t => observed t • physicalHeight (view.point ⟨0, nonempty⟩) (U t))) :
    referenceSpatialExposure view nonempty r observable shutter observed U =
      observation r observable (physicalHeightExposure (view.point ⟨0, nonempty⟩) shutter observed U) := by
  exact spatialExposure_denotes r observable shutter observed _ integrable

theorem external_spatial_exposure_exists (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
    (initial : X (view.point ⟨0, nonempty⟩)) (shutter observed : ℝ → ℝ)
    (hs : Integrable shutter) (ho : AEStronglyMeasurable observed)
    (coverage : ∀ t, 0 ≤ observed t ∧ observed t ≤ shutter t) (mass : 0 < originalMass shutter)
    (support : ∀ t ∉ Icc start (cellStart start receipts.length), observed t = 0) :
    ∃ (u : ℝ → W (view.point ⟨0, nonempty⟩)) (U : ℝ → X (view.point ⟨0, nonempty⟩)),
      MemLp u 2 (timeMeasure start (cellStart start receipts.length)) ∧
      HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start (cellStart start receipts.length)
        u (evolutionRhs _ external u) ∧
      ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
      (U =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (u t)) ∧
      U start = initial ∧
      (∀ (r : Rectangle) (observable : Observable),
        |referenceSpatialExposure view nonempty r observable shutter observed U -
          sourceSpatialExposure view start r observable shutter observed| ≤
            ‖observationRow r observable‖ * postExposureCap view nonempty start external initial shutter observed ∧
        |referenceSpatialExposure view nonempty r observable shutter observed U -
          sourceSpatialExposure view start r observable shutter observed| ≤
            ‖observationRow r observable‖ * preExposureCap view nonempty start external initial shutter observed) := by
  obtain ⟨u, U, hu, weak, continuous, ae, atInitial, _, _, post, pre⟩ :=
    external_height_exposure_exists view nonempty start external hf initial shutter observed
      hs ho coverage mass support
  obtain ⟨referenceIntegrable, sourceIntegrable⟩ := exposure_integrable view nonempty start observed
    (observed_integrable hs ho coverage) support U continuous
  refine ⟨u, U, hu, weak, continuous, ae, atInitial, ?_⟩
  intro r observable
  rw [referenceSpatialExposure_denotes view nonempty r observable shutter observed U referenceIntegrable,
    sourceSpatialExposure_denotes view start r observable shutter observed sourceIntegrable support]
  exact ⟨scalar_difference_bound r observable post, scalar_difference_bound r observable pre⟩

theorem empty_sourceSpatialExposure (view : ExecutionView execution) (empty : receipts = [])
    (start : ℝ) (r : Rectangle) (observable : Observable) (shutter observed : ℝ → ℝ) :
    sourceSpatialExposure view start r observable shutter observed = 0 := by
  letI : IsEmpty (Fin receipts.length) := ⟨fun i => by
    have hi := i.isLt
    exact Nat.not_lt_zero _ (lt_of_lt_of_le hi (congrArg List.length empty).le)⟩
  simp [sourceSpatialExposure, spatialExposure, heightHistory, observation_denotes]

end Execution
end
end Navier.Semantics.FreeSurfaceSourceSpatialObservation
