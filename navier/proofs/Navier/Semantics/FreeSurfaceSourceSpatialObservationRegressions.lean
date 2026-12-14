import Navier.Semantics.FreeSurfaceSourceSpatialObservation
import Navier.Semantics.FreeSurfaceSourceHeightExposureRegressions

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions

open MeasureTheory Set FreeSurfaceCellCertificate FreeSurfacePhysical FreeSurfaceHilbert
  FreeSurfaceStateSpace FreeSurfaceTimeRegularization FreeSurfaceSourceCell FreeSurfaceSourceDual
  FreeSurfaceSourceReconstruction FreeSurfaceSourceJoin FreeSurfaceSourcePrefix
  FreeSurfaceSourceGlobalCertificate FreeSurfaceSourceLoadComparison FreeSurfaceSourceHeightExposure
  FreeSurfaceEvolutionWeakSolution FreeSurfaceHorizontalRealization FreeSurfaceFiniteFootprint
  FreeSurfaceSourceSpatialObservation FreeSurfaceSourceHeightExposureRegressions
  FreeSurfaceSourceLoadComparisonRegressions FreeSurfaceEvolutionResolventRegressions
  FreeSurfaceSourceCharges FreeSurfaceSourceChargesRegressions
open scoped BigOperators RealInnerProductSpace ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem primary_matches_source_weight (p : Point) :
    FreeSurfaceModeFamily.waveNumber primaryFrequency = 1 ∧
      FreeSurfaceModeFamily.restoringWeight (toPositivePoint p) primaryFrequency = kappa p.1 :=
  ⟨primary_unit, primary_restoringWeight p⟩

theorem q44_physical_phase_points (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    realization .height
        (physicalHeight (actualPhysicalPoint r parameters) (sourceState r parameters start start)) ![0, 0] =
      Real.sqrt 2 * ((Word.wordValue (Evolution.phaseWord r.eta_start 0) : ℝ) / 2 ^ 44) ∧
    realization .height
        (physicalHeight (actualPhysicalPoint r parameters) (sourceState r parameters start start))
          ![Real.pi / 2, 0] =
      Real.sqrt 2 * ((Word.wordValue (Evolution.phaseWord r.eta_start 1) : ℝ) / 2 ^ 44) ∧
    realization .height
        (physicalHeight (actualPhysicalPoint r parameters) (sourceState r parameters start (start + step)))
          ![0, 0] =
      Real.sqrt 2 * ((Word.wordValue (Evolution.phaseWord r.eta_end 0) : ℝ) / 2 ^ 44) ∧
    realization .height
        (physicalHeight (actualPhysicalPoint r parameters) (sourceState r parameters start (start + step)))
          ![Real.pi / 2, 0] =
      Real.sqrt 2 * ((Word.wordValue (Evolution.phaseWord r.eta_end 1) : ℝ) / 2 ^ 44) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using source_cell_q44_start r parameters start ![0, 0]
  · simpa using source_cell_q44_start r parameters start ![Real.pi / 2, 0]
  · simpa using source_cell_q44_end r parameters start ![0, 0]
  · simpa using source_cell_q44_end r parameters start ![Real.pi / 2, 0]

theorem transverse_exposure_is_zero (r : Rectangle) (shutter observed : ℝ → ℝ)
    (coefficients : ℝ → PhaseVector) :
    spatialExposure r (.slope ![0, 1]) shutter observed coefficients = 0 := by
  simp [spatialExposure, observation_denotes, observation, observationRow, slopeMoment,
    primaryWavevector, directionFactor, angle]

theorem partial_coverage_scalar_retains_original_mass (r : Rectangle) (observable : Observable)
    (start : ℝ) :
    let shutter := (Icc start (start + step)).indicator (fun _ : ℝ => (2 : ℝ))
    let observed := (Icc start (start + step / 2)).indicator (fun _ : ℝ => (1 : ℝ))
    originalMass shutter = 2 * step ∧ originalMass observed = step / 2 ∧
      spatialExposure r observable shutter observed (fun _ => signedHeight) =
        (1 / 4 : ℝ) * observation r observable signedHeight ∧
      (observation r observable signedHeight ≠ 0 →
        spatialExposure r observable shutter observed (fun _ => signedHeight) ≠
          observation r observable signedHeight) := by
  dsimp only
  obtain ⟨mass, _, coveredMass, _, _⟩ := partial_coverage_retains_original_mass start
  have value : spatialExposure r observable
      ((Icc start (start + step)).indicator fun _ : ℝ => (2 : ℝ))
      ((Icc start (start + step / 2)).indicator fun _ : ℝ => (1 : ℝ))
      (fun _ => signedHeight) = (1 / 4 : ℝ) * observation r observable signedHeight := by
    simp only [spatialExposure, observation_denotes]
    rw [integral_mul_const, ← originalMass, mass, coveredMass]
    norm_num [step]
    ring
  refine ⟨mass, coveredMass, value, ?_⟩
  intro nonzero equal
  rw [value] at equal
  apply nonzero
  linarith

theorem actual_signed_source_scalar_exposures
    (chart : free_surface.Chart) (event : Bool) (start : ℝ) (r : Rectangle) (observable : Observable) :
    ∃ owner receipt after remaining,
      ∃ execution : Success.Executed owner ⟨1#u32⟩ [signedPacket event] [receipt] after remaining,
      ∃ view : ExecutionView execution,
        free_surface.commit.Producer.advance owner (signedPacket event) ⟨1#u32⟩ =
          ok (.Ok receipt, after, remaining) ∧
        receipt.reconstruction.old_chart = chart ∧
        receipt.reconstruction.chart = (if event then oppositeChart chart else chart) ∧
        endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start
          receipt.reconstruction.eta_start 0 = 1 / 16384 ∧
        endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start
          receipt.reconstruction.eta_start 1 = -(1 / 16384) ∧
        let p := view.point ⟨0, Nat.zero_lt_succ 0⟩
        let offset := normalForceDual p (kappa p.1 • signedHeight)
        let external : ℝ → StrongDual ℝ (V p) :=
          fun t => announcedLoad view (Nat.zero_lt_succ 0) start t + offset
        let shutter := (Icc start (start + step)).indicator (fun _ : ℝ => (2 : ℝ))
        let observed := (Icc start (start + step / 2)).indicator (fun _ : ℝ => (1 : ℝ))
        offset ≠ 0 ∧
        0 < ∫ x in start..(start + step), ‖announcedLoad view (Nat.zero_lt_succ 0) start x - external x‖ ^ 2 ∧
        originalMass shutter = 2 * step ∧ originalMass observed = step / 2 ∧
        ∀ initial : X p, ∃ (u : ℝ → W p) (U : ℝ → X p),
          MemLp u 2 (timeMeasure start (cellStart start [receipt].length)) ∧
          HasWeakTimeDerivative p start (cellStart start [receipt].length) u (evolutionRhs p external u) ∧
          ContinuousOn U (Icc start (cellStart start [receipt].length)) ∧
          (U =ᵐ[timeMeasure start (cellStart start [receipt].length)] fun t => stateInclusion p (u t)) ∧
          U start = initial ∧
          |referenceSpatialExposure view (Nat.zero_lt_succ 0) r observable shutter observed U -
            sourceSpatialExposure view start r observable shutter observed| ≤
              ‖observationRow r observable‖ * postExposureCap view (Nat.zero_lt_succ 0)
                start external initial shutter observed ∧
          |referenceSpatialExposure view (Nat.zero_lt_succ 0) r observable shutter observed U -
            sourceSpatialExposure view start r observable shutter observed| ≤
              ‖observationRow r observable‖ * preExposureCap view (Nat.zero_lt_succ 0)
                start external initial shutter observed := by
  obtain ⟨owner, receipt, after, remaining, execution, view, call, oldChart, newChart, q0, q1,
      _, data⟩ := actual_signed_source_height_and_exposure chart event start
  refine ⟨owner, receipt, after, remaining, execution, view, call, oldChart, newChart, q0, q1, ?_⟩
  dsimp only at data ⊢
  obtain ⟨offsetNonzero, mismatchPositive, mass, coveredMass, references⟩ := data
  refine ⟨offsetNonzero, mismatchPositive, mass, coveredMass, ?_⟩
  intro initial
  obtain ⟨u, U, hu, weak, continuous, ae, atInitial, _, post, pre⟩ := references initial
  have finish : cellStart start [receipt].length = start + step := by
    simp only [List.length_cons, List.length_nil, Nat.zero_add, cellStart_succ, cellStart_zero]
  let observed := (Icc start (start + step / 2)).indicator (fun _ : ℝ => (1 : ℝ))
  have observedIntegrable : Integrable observed :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrable_const 1)
  have support : ∀ t ∉ Icc start (cellStart start [receipt].length), observed t = 0 := by
    intro t outside
    apply indicator_of_notMem
    intro inside
    apply outside
    rw [finish]
    refine ⟨inside.1, inside.2.trans ?_⟩
    norm_num [step]
  obtain ⟨referenceIntegrable, sourceIntegrable⟩ := exposure_integrable view (Nat.zero_lt_succ 0)
    start observed observedIntegrable support U continuous
  have collapse (f : Fin [receipt].length → ℝ) : (∑ i, f i) = f ⟨0, Nat.zero_lt_succ 0⟩ := by
    apply Finset.sum_eq_single
    · intro i _ different
      have zero : i.val = 0 := by have hi := i.isLt; simp only [List.length_cons,
        List.length_nil, Nat.zero_add] at hi; omega
      exact (different (Fin.ext zero)).elim
    · intro absent
      exact (absent (Finset.mem_univ _)).elim
  refine ⟨u, U, hu, weak, continuous, ae, atInitial, ?_, ?_⟩
  · rw [referenceSpatialExposure_denotes _ _ _ _ _ _ _ referenceIntegrable,
      sourceSpatialExposure_denotes _ _ _ _ _ _ sourceIntegrable support]
    apply scalar_difference_bound r observable
    simpa only [postExposureCap, mass, collapse, cellStart_zero] using post
  · rw [referenceSpatialExposure_denotes _ _ _ _ _ _ _ referenceIntegrable,
      sourceSpatialExposure_denotes _ _ _ _ _ _ sourceIntegrable support]
    apply scalar_difference_bound r observable
    simpa only [preExposureCap, mass, collapse, cellStart_zero] using pre

theorem empty_scalar_history_needs_no_carrier (owner : free_surface.Producer)
    (budget : free_surface.UpdateBudget) (invariant : Success.OwnerInvariant owner)
    (start : ℝ) (r : Rectangle) (observable : Observable) (shutter observed : ℝ → ℝ) :
    ∃ view : ExecutionView (Success.Executed.nil owner budget),
      sourceSpatialExposure view start r observable shutter observed = 0 := by
  obtain ⟨view, _, _⟩ := empty_exposure_requires_no_point owner budget invariant start shutter observed
  exact ⟨view, empty_sourceSpatialExposure view rfl start r observable shutter observed⟩

section PublicStatementGuards

set_option linter.unusedVariables false

example : Navier.Semantics.FreeSurfaceHorizontalRealization.Wavevector :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.primaryWavevector

example : Navier.Semantics.FreeSurfaceModeFamily.Frequency :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.primaryFrequency

example : Navier.Semantics.FreeSurfaceModeFamily.waveNumber
    Navier.Semantics.FreeSurfaceSourceSpatialObservation.primaryFrequency =
  1 :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.primary_unit

example : ∀ (p : Navier.Semantics.FreeSurfaceHilbert.Point),
  Navier.Semantics.FreeSurfaceModeFamily.restoringWeight (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p)
      Navier.Semantics.FreeSurfaceSourceSpatialObservation.primaryFrequency =
    Navier.Semantics.FreeSurfacePhysical.kappa ↑p :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.primary_restoringWeight

example : Type :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable

example : Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable →
  Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
    Navier.Semantics.FreeSurfaceHorizontalRealization.Horizontal → ℝ :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.realization

example : Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle →
  Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable →
    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.observationRow

example : Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle →
  Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable →
    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →L[ℝ] ℝ :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation

example : ∀ (r : Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle)
  (observable : Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable)
  (a : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
  r.mean (Navier.Semantics.FreeSurfaceSourceSpatialObservation.realization observable a) =
    (Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation r observable) a :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation_denotes

example : ∀ (r : Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle)
  (observable : Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable)
  (a : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
  |(Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation r observable) a| ≤
    ‖Navier.Semantics.FreeSurfaceSourceSpatialObservation.observationRow r observable‖ * ‖a‖ :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation_bound

example : ∀ (r : Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle)
  (d : Navier.Semantics.FreeSurfaceHorizontalRealization.Horizontal),
  ‖Navier.Semantics.FreeSurfaceSourceSpatialObservation.observationRow r
        (Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable.slope d)‖ =
    |d 0| *
      ‖Navier.Semantics.FreeSurfaceFiniteFootprint.moment r
          Navier.Semantics.FreeSurfaceSourceSpatialObservation.primaryWavevector‖ :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.slope_row_norm

example : Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle →
  Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable →
    (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) → ℝ :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.spatialExposure

example : ∀ (r : Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle)
  (observable : Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable) (shutter observed : ℝ → ℝ)
  (coefficients : ℝ → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
  MeasureTheory.Integrable (fun t => observed t • coefficients t) MeasureTheory.MeasureSpace.volume →
    Navier.Semantics.FreeSurfaceSourceSpatialObservation.spatialExposure r observable shutter observed coefficients =
      (Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation r observable)
        ((Navier.Semantics.FreeSurfaceSourceHeightExposure.originalMass shutter)⁻¹ •
          ∫ (t : ℝ), observed t • coefficients t) :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.spatialExposure_denotes

example : ∀ (r : Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle)
  (observable : Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable)
  {a b : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector} {B : ℝ},
  ‖a - b‖ ≤ B →
    |(Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation r observable) a -
          (Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation r observable) b| ≤
      ‖Navier.Semantics.FreeSurfaceSourceSpatialObservation.observationRow r observable‖ * B :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.scalar_difference_bound

example : ∀ (r : NavierFreeSurfaceSource.free_surface.CellReconstruction)
  (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (start : ℝ)
  (x : Navier.Semantics.FreeSurfaceHorizontalRealization.Horizontal),
  Navier.Semantics.FreeSurfaceSourceSpatialObservation.realization
      Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable.height
      ((Navier.Semantics.FreeSurfaceStateSpace.physicalHeight
          (Navier.Semantics.FreeSurfaceSourceDual.actualPhysicalPoint r parameters))
        (Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState r parameters start start))
      x =
    √2 *
      (↑(Navier.FreeSurface.Word.wordValue (Navier.FreeSurface.Evolution.phaseWord r.eta_start 0)) / 2 ^ 44 *
          Real.cos (x 0) +
        ↑(Navier.FreeSurface.Word.wordValue (Navier.FreeSurface.Evolution.phaseWord r.eta_start 1)) / 2 ^ 44 *
          Real.sin (x 0)) :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.source_cell_q44_start

example : ∀ (r : NavierFreeSurfaceSource.free_surface.CellReconstruction)
  (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (start : ℝ)
  (x : Navier.Semantics.FreeSurfaceHorizontalRealization.Horizontal),
  Navier.Semantics.FreeSurfaceSourceSpatialObservation.realization
      Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable.height
      ((Navier.Semantics.FreeSurfaceStateSpace.physicalHeight
          (Navier.Semantics.FreeSurfaceSourceDual.actualPhysicalPoint r parameters))
        (Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState r parameters start
          (start + Navier.Semantics.FreeSurfaceCellCertificate.step)))
      x =
    √2 *
      (↑(Navier.FreeSurface.Word.wordValue (Navier.FreeSurface.Evolution.phaseWord r.eta_end 0)) / 2 ^ 44 *
          Real.cos (x 0) +
        ↑(Navier.FreeSurface.Word.wordValue (Navier.FreeSurface.Evolution.phaseWord r.eta_end 1)) / 2 ^ 44 *
          Real.sin (x 0)) :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.source_cell_q44_end

example : {owner final : NavierFreeSurfaceSource.free_surface.Producer} →
  {budget remaining : NavierFreeSurfaceSource.free_surface.UpdateBudget} →
    {packets : List (Aeneas.Std.Slice Aeneas.Std.U8)} →
      {receipts : List NavierFreeSurfaceSource.free_surface.CellReceipt} →
        {execution : Navier.FreeSurface.Success.Executed owner budget packets receipts final remaining} →
          Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView execution →
            ℝ →
              Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle →
                Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable → (ℝ → ℝ) → (ℝ → ℝ) → ℝ :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.sourceSpatialExposure

example : {owner final : NavierFreeSurfaceSource.free_surface.Producer} →
  {budget remaining : NavierFreeSurfaceSource.free_surface.UpdateBudget} →
    {packets : List (Aeneas.Std.Slice Aeneas.Std.U8)} →
      {receipts : List NavierFreeSurfaceSource.free_surface.CellReceipt} →
        {execution : Navier.FreeSurface.Success.Executed owner budget packets receipts final remaining} →
          (view : Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView execution) →
            (nonempty : 0 < receipts.length) →
              Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle →
                Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable →
                  (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → Navier.Semantics.FreeSurfaceStateSpace.X (view.point ⟨0, nonempty⟩)) → ℝ :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.referenceSpatialExposure

example : {owner final : NavierFreeSurfaceSource.free_surface.Producer} →
  {budget remaining : NavierFreeSurfaceSource.free_surface.UpdateBudget} →
    {packets : List (Aeneas.Std.Slice Aeneas.Std.U8)} →
      {receipts : List NavierFreeSurfaceSource.free_surface.CellReceipt} →
        {execution : Navier.FreeSurface.Success.Executed owner budget packets receipts final remaining} →
          (view : Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView execution) →
            (nonempty : 0 < receipts.length) →
              ℝ →
                (ℝ → StrongDual ℝ (Navier.Semantics.FreeSurfaceHilbert.V (view.point ⟨0, nonempty⟩))) →
                  Navier.Semantics.FreeSurfaceStateSpace.X (view.point ⟨0, nonempty⟩) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.postExposureCap

example : {owner final : NavierFreeSurfaceSource.free_surface.Producer} →
  {budget remaining : NavierFreeSurfaceSource.free_surface.UpdateBudget} →
    {packets : List (Aeneas.Std.Slice Aeneas.Std.U8)} →
      {receipts : List NavierFreeSurfaceSource.free_surface.CellReceipt} →
        {execution : Navier.FreeSurface.Success.Executed owner budget packets receipts final remaining} →
          (view : Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView execution) →
            (nonempty : 0 < receipts.length) →
              ℝ →
                (ℝ → StrongDual ℝ (Navier.Semantics.FreeSurfaceHilbert.V (view.point ⟨0, nonempty⟩))) →
                  Navier.Semantics.FreeSurfaceStateSpace.X (view.point ⟨0, nonempty⟩) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.preExposureCap

example : ∀ {owner final : NavierFreeSurfaceSource.free_surface.Producer}
  {budget remaining : NavierFreeSurfaceSource.free_surface.UpdateBudget}
  {packets : List (Aeneas.Std.Slice Aeneas.Std.U8)} {receipts : List NavierFreeSurfaceSource.free_surface.CellReceipt}
  {execution : Navier.FreeSurface.Success.Executed owner budget packets receipts final remaining}
  (view : Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView execution) (start : ℝ)
  (r : Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle)
  (observable : Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable) (shutter observed : ℝ → ℝ),
  MeasureTheory.Integrable
      (fun t => observed t • Navier.Semantics.FreeSurfaceSourceHeightExposure.heightHistory view start t)
      MeasureTheory.MeasureSpace.volume →
    (∀ t ∉ Set.Icc start (Navier.Semantics.FreeSurfaceSourcePrefix.cellStart start receipts.length), observed t = 0) →
      Navier.Semantics.FreeSurfaceSourceSpatialObservation.sourceSpatialExposure view start r observable shutter
          observed =
        (Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation r observable)
          (Navier.Semantics.FreeSurfaceSourceHeightExposure.sourceExposure view start shutter observed) :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.sourceSpatialExposure_denotes

example : ∀ {owner final : NavierFreeSurfaceSource.free_surface.Producer}
  {budget remaining : NavierFreeSurfaceSource.free_surface.UpdateBudget}
  {packets : List (Aeneas.Std.Slice Aeneas.Std.U8)} {receipts : List NavierFreeSurfaceSource.free_surface.CellReceipt}
  {execution : Navier.FreeSurface.Success.Executed owner budget packets receipts final remaining}
  (view : Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView execution) (nonempty : 0 < receipts.length)
  (r : Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle)
  (observable : Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable) (shutter observed : ℝ → ℝ)
  (U : ℝ → Navier.Semantics.FreeSurfaceStateSpace.X (view.point ⟨0, nonempty⟩)),
  MeasureTheory.Integrable
      (fun t => observed t • (Navier.Semantics.FreeSurfaceStateSpace.physicalHeight (view.point ⟨0, nonempty⟩)) (U t))
      MeasureTheory.MeasureSpace.volume →
    Navier.Semantics.FreeSurfaceSourceSpatialObservation.referenceSpatialExposure view nonempty r observable shutter
        observed U =
      (Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation r observable)
        (Navier.Semantics.FreeSurfaceSourceHeightExposure.physicalHeightExposure (view.point ⟨0, nonempty⟩) shutter
          observed U) :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.referenceSpatialExposure_denotes

example : ∀ {owner final : NavierFreeSurfaceSource.free_surface.Producer}
  {budget remaining : NavierFreeSurfaceSource.free_surface.UpdateBudget}
  {packets : List (Aeneas.Std.Slice Aeneas.Std.U8)} {receipts : List NavierFreeSurfaceSource.free_surface.CellReceipt}
  {execution : Navier.FreeSurface.Success.Executed owner budget packets receipts final remaining}
  (view : Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
  (external : ℝ → StrongDual ℝ (Navier.Semantics.FreeSurfaceHilbert.V (view.point ⟨0, nonempty⟩))),
  MeasureTheory.MemLp external 2
      (Navier.Semantics.FreeSurfaceTimeRegularization.timeMeasure start
        (Navier.Semantics.FreeSurfaceSourcePrefix.cellStart start receipts.length)) →
    ∀ (initial : Navier.Semantics.FreeSurfaceStateSpace.X (view.point ⟨0, nonempty⟩)) (shutter observed : ℝ → ℝ),
      MeasureTheory.Integrable shutter MeasureTheory.MeasureSpace.volume →
        MeasureTheory.AEStronglyMeasurable observed MeasureTheory.MeasureSpace.volume →
          (∀ (t : ℝ), 0 ≤ observed t ∧ observed t ≤ shutter t) →
            0 < Navier.Semantics.FreeSurfaceSourceHeightExposure.originalMass shutter →
              (∀ t ∉ Set.Icc start (Navier.Semantics.FreeSurfaceSourcePrefix.cellStart start receipts.length),
                  observed t = 0) →
                ∃ u U,
                  MeasureTheory.MemLp u 2
                      (Navier.Semantics.FreeSurfaceTimeRegularization.timeMeasure start
                        (Navier.Semantics.FreeSurfaceSourcePrefix.cellStart start receipts.length)) ∧
                    Navier.Semantics.FreeSurfaceTimeRegularization.HasWeakTimeDerivative (view.point ⟨0, nonempty⟩)
                        start (Navier.Semantics.FreeSurfaceSourcePrefix.cellStart start receipts.length) u
                        (Navier.Semantics.FreeSurfaceEvolutionWeakSolution.evolutionRhs (view.point ⟨0, nonempty⟩)
                          external u) ∧
                      ContinuousOn U
                          (Set.Icc start (Navier.Semantics.FreeSurfaceSourcePrefix.cellStart start receipts.length)) ∧
                        (U =ᵐ[Navier.Semantics.FreeSurfaceTimeRegularization.timeMeasure start
                              (Navier.Semantics.FreeSurfaceSourcePrefix.cellStart start receipts.length)]
                            fun t =>
                            (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion (view.point ⟨0, nonempty⟩)) (u t)) ∧
                          U start = initial ∧
                            ∀ (r : Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle)
                              (observable : Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable),
                              |Navier.Semantics.FreeSurfaceSourceSpatialObservation.referenceSpatialExposure view
                                        nonempty r observable shutter observed U -
                                      Navier.Semantics.FreeSurfaceSourceSpatialObservation.sourceSpatialExposure view
                                        start r observable shutter observed| ≤
                                  ‖Navier.Semantics.FreeSurfaceSourceSpatialObservation.observationRow r observable‖ *
                                    Navier.Semantics.FreeSurfaceSourceSpatialObservation.postExposureCap view nonempty
                                      start external initial shutter observed ∧
                                |Navier.Semantics.FreeSurfaceSourceSpatialObservation.referenceSpatialExposure view
                                        nonempty r observable shutter observed U -
                                      Navier.Semantics.FreeSurfaceSourceSpatialObservation.sourceSpatialExposure view
                                        start r observable shutter observed| ≤
                                  ‖Navier.Semantics.FreeSurfaceSourceSpatialObservation.observationRow r observable‖ *
                                    Navier.Semantics.FreeSurfaceSourceSpatialObservation.preExposureCap view nonempty
                                      start external initial shutter observed :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.external_spatial_exposure_exists

example : ∀ {owner final : NavierFreeSurfaceSource.free_surface.Producer}
  {budget remaining : NavierFreeSurfaceSource.free_surface.UpdateBudget}
  {packets : List (Aeneas.Std.Slice Aeneas.Std.U8)} {receipts : List NavierFreeSurfaceSource.free_surface.CellReceipt}
  {execution : Navier.FreeSurface.Success.Executed owner budget packets receipts final remaining}
  (view : Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView execution),
  receipts = [] →
    ∀ (start : ℝ) (r : Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle)
      (observable : Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable) (shutter observed : ℝ → ℝ),
      Navier.Semantics.FreeSurfaceSourceSpatialObservation.sourceSpatialExposure view start r observable shutter
          observed =
        0 :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservation.empty_sourceSpatialExposure

example : ∀ (p : Navier.Semantics.FreeSurfaceHilbert.Point),
  Navier.Semantics.FreeSurfaceModeFamily.waveNumber
        Navier.Semantics.FreeSurfaceSourceSpatialObservation.primaryFrequency =
      1 ∧
    Navier.Semantics.FreeSurfaceModeFamily.restoringWeight (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p)
        Navier.Semantics.FreeSurfaceSourceSpatialObservation.primaryFrequency =
      Navier.Semantics.FreeSurfacePhysical.kappa ↑p :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions.primary_matches_source_weight

example : ∀ (r : NavierFreeSurfaceSource.free_surface.CellReconstruction)
  (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (start : ℝ),
  Navier.Semantics.FreeSurfaceSourceSpatialObservation.realization
        Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable.height
        ((Navier.Semantics.FreeSurfaceStateSpace.physicalHeight
            (Navier.Semantics.FreeSurfaceSourceDual.actualPhysicalPoint r parameters))
          (Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState r parameters start start))
        ![0, 0] =
      √2 * (↑(Navier.FreeSurface.Word.wordValue (Navier.FreeSurface.Evolution.phaseWord r.eta_start 0)) / 2 ^ 44) ∧
    Navier.Semantics.FreeSurfaceSourceSpatialObservation.realization
          Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable.height
          ((Navier.Semantics.FreeSurfaceStateSpace.physicalHeight
              (Navier.Semantics.FreeSurfaceSourceDual.actualPhysicalPoint r parameters))
            (Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState r parameters start start))
          ![Real.pi / 2, 0] =
        √2 * (↑(Navier.FreeSurface.Word.wordValue (Navier.FreeSurface.Evolution.phaseWord r.eta_start 1)) / 2 ^ 44) ∧
      Navier.Semantics.FreeSurfaceSourceSpatialObservation.realization
            Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable.height
            ((Navier.Semantics.FreeSurfaceStateSpace.physicalHeight
                (Navier.Semantics.FreeSurfaceSourceDual.actualPhysicalPoint r parameters))
              (Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState r parameters start
                (start + Navier.Semantics.FreeSurfaceCellCertificate.step)))
            ![0, 0] =
          √2 * (↑(Navier.FreeSurface.Word.wordValue (Navier.FreeSurface.Evolution.phaseWord r.eta_end 0)) / 2 ^ 44) ∧
        Navier.Semantics.FreeSurfaceSourceSpatialObservation.realization
            Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable.height
            ((Navier.Semantics.FreeSurfaceStateSpace.physicalHeight
                (Navier.Semantics.FreeSurfaceSourceDual.actualPhysicalPoint r parameters))
              (Navier.Semantics.FreeSurfaceSourceReconstruction.sourceState r parameters start
                (start + Navier.Semantics.FreeSurfaceCellCertificate.step)))
            ![Real.pi / 2, 0] =
          √2 * (↑(Navier.FreeSurface.Word.wordValue (Navier.FreeSurface.Evolution.phaseWord r.eta_end 1)) / 2 ^ 44) :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions.q44_physical_phase_points

example : ∀ (r : Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle) (shutter observed : ℝ → ℝ)
  (coefficients : ℝ → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
  Navier.Semantics.FreeSurfaceSourceSpatialObservation.spatialExposure r
      (Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable.slope ![0, 1]) shutter observed coefficients =
    0 :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions.transverse_exposure_is_zero

example : ∀ (r : Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle)
  (observable : Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable) (start : ℝ),
  have shutter := (Set.Icc start (start + Navier.Semantics.FreeSurfaceCellCertificate.step)).indicator fun x => 2;
  have observed := (Set.Icc start (start + Navier.Semantics.FreeSurfaceCellCertificate.step / 2)).indicator fun x => 1;
  Navier.Semantics.FreeSurfaceSourceHeightExposure.originalMass shutter =
      2 * Navier.Semantics.FreeSurfaceCellCertificate.step ∧
    Navier.Semantics.FreeSurfaceSourceHeightExposure.originalMass observed =
        Navier.Semantics.FreeSurfaceCellCertificate.step / 2 ∧
      (Navier.Semantics.FreeSurfaceSourceSpatialObservation.spatialExposure r observable shutter observed fun x =>
            Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.signedHeight) =
          1 / 4 *
            (Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation r observable)
              Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.signedHeight ∧
        ((Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation r observable)
              Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.signedHeight ≠
            0 →
          (Navier.Semantics.FreeSurfaceSourceSpatialObservation.spatialExposure r observable shutter observed fun x =>
              Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.signedHeight) ≠
            (Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation r observable)
              Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.signedHeight) :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions.partial_coverage_scalar_retains_original_mass

example : ∀ (chart : NavierFreeSurfaceSource.free_surface.Chart) (event : Bool) (start : ℝ)
  (r : Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle)
  (observable : Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable),
  ∃ owner receipt after remaining,
    ∃ (execution :
      Navier.FreeSurface.Success.Executed owner { remaining := 1#u32 }
        [Navier.Semantics.FreeSurfaceSourceChargesRegressions.signedPacket event] [receipt] after remaining),
      ∃ view : Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView execution,
        NavierFreeSurfaceSource.free_surface.commit.Producer.advance owner
              (Navier.Semantics.FreeSurfaceSourceChargesRegressions.signedPacket event) { remaining := 1#u32 } =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok receipt, after, remaining) ∧
          receipt.reconstruction.old_chart = chart ∧
            (receipt.reconstruction.chart =
                if event = Bool.true then Navier.Semantics.FreeSurfaceSourceCharges.oppositeChart chart else chart) ∧
              (Navier.Semantics.FreeSurfaceSourceCell.endpointQ receipt.reconstruction.parameters
                        receipt.reconstruction.force_start receipt.reconstruction.eta_start).ofLp
                    0 =
                  1 / 16384 ∧
                (Navier.Semantics.FreeSurfaceSourceCell.endpointQ receipt.reconstruction.parameters
                          receipt.reconstruction.force_start receipt.reconstruction.eta_start).ofLp
                      1 =
                    -(1 / 16384) ∧
                  let p := view.point ⟨0, Nat.zero_lt_succ 0⟩;
                  have offset :=
                    (Navier.Semantics.FreeSurfaceSourceReconstruction.normalForceDual p)
                      (Navier.Semantics.FreeSurfacePhysical.kappa ↑p •
                        Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.signedHeight);
                  have external := fun t =>
                    Navier.Semantics.FreeSurfaceSourceGlobalCertificate.announcedLoad view (Nat.zero_lt_succ 0) start
                        t +
                      offset;
                  have shutter :=
                    (Set.Icc start (start + Navier.Semantics.FreeSurfaceCellCertificate.step)).indicator fun x => 2;
                  have observed :=
                    (Set.Icc start (start + Navier.Semantics.FreeSurfaceCellCertificate.step / 2)).indicator fun x => 1;
                  offset ≠ 0 ∧
                    0 <
                        ∫ (x : ℝ) in start..start + Navier.Semantics.FreeSurfaceCellCertificate.step,
                          ‖Navier.Semantics.FreeSurfaceSourceGlobalCertificate.announcedLoad view (Nat.zero_lt_succ 0)
                                  start x -
                                external x‖ ^
                            2 ∧
                      Navier.Semantics.FreeSurfaceSourceHeightExposure.originalMass shutter =
                          2 * Navier.Semantics.FreeSurfaceCellCertificate.step ∧
                        Navier.Semantics.FreeSurfaceSourceHeightExposure.originalMass observed =
                            Navier.Semantics.FreeSurfaceCellCertificate.step / 2 ∧
                          ∀ (initial : Navier.Semantics.FreeSurfaceStateSpace.X p),
                            ∃ u U,
                              MeasureTheory.MemLp u 2
                                  (Navier.Semantics.FreeSurfaceTimeRegularization.timeMeasure start
                                    (Navier.Semantics.FreeSurfaceSourcePrefix.cellStart start [receipt].length)) ∧
                                Navier.Semantics.FreeSurfaceTimeRegularization.HasWeakTimeDerivative p start
                                    (Navier.Semantics.FreeSurfaceSourcePrefix.cellStart start [receipt].length) u
                                    (Navier.Semantics.FreeSurfaceEvolutionWeakSolution.evolutionRhs p external u) ∧
                                  ContinuousOn U
                                      (Set.Icc start
                                        (Navier.Semantics.FreeSurfaceSourcePrefix.cellStart start [receipt].length)) ∧
                                    (U =ᵐ[Navier.Semantics.FreeSurfaceTimeRegularization.timeMeasure start
                                          (Navier.Semantics.FreeSurfaceSourcePrefix.cellStart start [receipt].length)]
                                        fun t => (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion p) (u t)) ∧
                                      U start = initial ∧
                                        |Navier.Semantics.FreeSurfaceSourceSpatialObservation.referenceSpatialExposure
                                                  view (Nat.zero_lt_succ 0) r observable shutter observed U -
                                                Navier.Semantics.FreeSurfaceSourceSpatialObservation.sourceSpatialExposure
                                                  view start r observable shutter observed| ≤
                                            ‖Navier.Semantics.FreeSurfaceSourceSpatialObservation.observationRow r
                                                  observable‖ *
                                              Navier.Semantics.FreeSurfaceSourceSpatialObservation.postExposureCap view
                                                (Nat.zero_lt_succ 0) start external initial shutter observed ∧
                                          |Navier.Semantics.FreeSurfaceSourceSpatialObservation.referenceSpatialExposure
                                                  view (Nat.zero_lt_succ 0) r observable shutter observed U -
                                                Navier.Semantics.FreeSurfaceSourceSpatialObservation.sourceSpatialExposure
                                                  view start r observable shutter observed| ≤
                                            ‖Navier.Semantics.FreeSurfaceSourceSpatialObservation.observationRow r
                                                  observable‖ *
                                              Navier.Semantics.FreeSurfaceSourceSpatialObservation.preExposureCap view
                                                (Nat.zero_lt_succ 0) start external initial shutter observed :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions.actual_signed_source_scalar_exposures

example : ∀ (owner : NavierFreeSurfaceSource.free_surface.Producer) (budget : NavierFreeSurfaceSource.free_surface.UpdateBudget),
  Navier.FreeSurface.Success.OwnerInvariant owner →
    ∀ (start : ℝ) (r : Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle)
      (observable : Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable) (shutter observed : ℝ → ℝ),
      ∃ view : Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView (Navier.FreeSurface.Success.Executed.nil owner budget),
        Navier.Semantics.FreeSurfaceSourceSpatialObservation.sourceSpatialExposure view start r observable shutter
            observed =
          0 :=
  @Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions.empty_scalar_history_needs_no_carrier

end PublicStatementGuards

section DefinitionValueGuards

universe u

example : primaryWavevector = ![1, 0] := rfl

example : primaryFrequency.wavevector = primaryWavevector := rfl

example : Observable := Observable.height

example : Horizontal → Observable := Observable.slope

example : {motive : Observable → Sort u} → motive .height →
    ((d : Horizontal) → motive (.slope d)) → (observable : Observable) → motive observable :=
  @Observable.rec

example (a : PhaseVector) : realization .height a =
    FreeSurfaceHorizontalRealization.height primaryWavevector a := rfl

example (a : PhaseVector) (d : Horizontal) : realization (.slope d) a =
    FreeSurfaceHorizontalRealization.slope primaryWavevector a d := rfl

example (r : Rectangle) : observationRow r .height = moment r primaryWavevector := rfl

example (r : Rectangle) (d : Horizontal) :
    observationRow r (.slope d) = slopeMoment r primaryWavevector d := rfl

example (r : Rectangle) (observable : Observable) :
    observation r observable = innerSL ℝ (observationRow r observable) := rfl

example (r : Rectangle) (observable : Observable) (shutter observed : ℝ → ℝ)
    (coefficients : ℝ → PhaseVector) : spatialExposure r observable shutter observed coefficients =
      (originalMass shutter)⁻¹ * ∫ t, observed t * r.mean (realization observable (coefficients t)) := rfl

variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets receipts final remaining}

example (view : ExecutionView execution) (start : ℝ) (r : Rectangle) (observable : Observable)
    (shutter observed : ℝ → ℝ) : sourceSpatialExposure view start r observable shutter observed =
      spatialExposure r observable shutter observed (heightHistory view start) := rfl

example (view : ExecutionView execution) (nonempty : 0 < receipts.length) (r : Rectangle)
    (observable : Observable) (shutter observed : ℝ → ℝ) (U : ℝ → X (view.point ⟨0, nonempty⟩)) :
    referenceSpatialExposure view nonempty r observable shutter observed U =
      spatialExposure r observable shutter observed
        (fun t => physicalHeight (view.point ⟨0, nonempty⟩) (U t)) := rfl

example (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (initial : X (view.point ⟨0, nonempty⟩)) (shutter observed : ℝ → ℝ) :
    postExposureCap view nonempty start external initial shutter observed =
      (1 / (originalMass shutter * heightScale (view.point ⟨0, nonempty⟩))) *
        ∑ i : Fin receipts.length, ∫ t in cellStart start i.val..cellStart start i.val + step,
          observed t * postStateCap view nonempty start external initial i t := rfl

example (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (initial : X (view.point ⟨0, nonempty⟩)) (shutter observed : ℝ → ℝ) :
    preExposureCap view nonempty start external initial shutter observed =
      (1 / (originalMass shutter * heightScale (view.point ⟨0, nonempty⟩))) *
        ∑ i : Fin receipts.length, ∫ t in cellStart start i.val..cellStart start i.val + step,
          observed t * preStateCap view nonempty start external initial i t := rfl

end DefinitionValueGuards

section ExactAxiomGuards

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.primaryWavevector' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.primaryWavevector

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.primaryFrequency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.primaryFrequency

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.primary_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.primary_unit

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.primary_restoringWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.primary_restoringWeight

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.Observable

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.realization

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.observationRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.observationRow

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation_denotes

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.slope_row_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.slope_row_norm

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.spatialExposure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.spatialExposure

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.spatialExposure_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.spatialExposure_denotes

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.scalar_difference_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.scalar_difference_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.source_cell_q44_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.source_cell_q44_start

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.source_cell_q44_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.source_cell_q44_end

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.sourceSpatialExposure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.sourceSpatialExposure

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.referenceSpatialExposure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.referenceSpatialExposure

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.postExposureCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.postExposureCap

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.preExposureCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.preExposureCap

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.sourceSpatialExposure_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.sourceSpatialExposure_denotes

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.referenceSpatialExposure_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.referenceSpatialExposure_denotes

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.external_spatial_exposure_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.external_spatial_exposure_exists

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.empty_sourceSpatialExposure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.empty_sourceSpatialExposure

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions.primary_matches_source_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions.primary_matches_source_weight

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions.q44_physical_phase_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions.q44_physical_phase_points

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions.transverse_exposure_is_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions.transverse_exposure_is_zero

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions.partial_coverage_scalar_retains_original_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions.partial_coverage_scalar_retains_original_mass

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions.actual_signed_source_scalar_exposures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions.actual_signed_source_scalar_exposures

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions.empty_scalar_history_needs_no_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions.empty_scalar_history_needs_no_carrier

end ExactAxiomGuards

end
end Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions
