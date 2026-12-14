import Navier.Semantics.FreeSurfaceSourceReconstruction
import Navier.Semantics.FreeSurfaceModeTraction
import Navier.Semantics.FreeSurfaceModeIndex
import Navier.Semantics.FreeSurfacePhysicalFourierBasis

/-! Generic modal candidates built from the actual primary receipt fields.
The producer remains fixed-primary; the target frequency changes the candidate carrier. -/

namespace Navier.Semantics.FreeSurfaceModalCandidateLift

open Set MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive FreeSurfacePolynomial
  FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceSourceCell FreeSurfaceSourceDual
open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

def chartScalar (p : Point) (k : Frequency) (chart : free_surface.Chart) : ScalarV p k :=
  strainCoordinates p k (WithLp.toLp 2 ![(profile (Navier.FreeSurface.Meaning.semanticWords chart)).secondL2, 0])

def chartLift (p : Point) (k : Frequency) (chart : free_surface.Chart) : PhaseVector →L[ℝ] V p k :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ScalarV p k)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i).smulRight (chartScalar p k chart))

theorem chartLift_apply (p : Point) (k : Frequency) (chart : free_surface.Chart)
    (q : PhaseVector) (i : Fin 2) : chartLift p k chart q i = q i • chartScalar p k chart := rfl

theorem chartLift_normalTrace (p : Point) (k : Frequency) (chart : free_surface.Chart)
    (q : PhaseVector) : normalTrace p k (inclusion p k (chartLift p k chart q)) =
      (beta (Navier.FreeSurface.Meaning.semanticWords chart) : ℝ) • q := by
  apply PiLp.ext
  intro i
  change scalarTrace p k (scalarInclusion p k (q i • chartScalar p k chart)) = _
  rw [map_smul, map_smul]
  change q i * scalarTrace p k (scalarInclusion p k (chartScalar p k chart)) = _
  rw [chartScalar, scalarInclusion_coordinates, scalarTrace_coordinates]
  change q i * trace (K (profile (Navier.FreeSurface.Meaning.semanticWords chart)).secondL2) = _
  rw [K_second, trace_primitive, primitive_slope_eq_value _ (by norm_num)]
  rw [show (profile (Navier.FreeSurface.Meaning.semanticWords chart)).value 1 =
    (beta (Navier.FreeSurface.Meaning.semanticWords chart) : ℝ) from profile_top _]
  change q i * (beta (Navier.FreeSurface.Meaning.semanticWords chart) : ℝ) =
    (beta (Navier.FreeSurface.Meaning.semanticWords chart) : ℝ) * q i
  ring

def candidateForm (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters)
    (k : Frequency) (start t : ℝ) : W (actualPositivePoint r parameters) k :=
  encodeForm _ k (chartLift _ k r.chart (q r start t)) (height r start t)

def candidateRate (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters)
    (k : Frequency) : W (actualPositivePoint r parameters) k :=
  encodeForm _ k (chartLift _ k r.chart (qDot r)) (FreeSurfaceSourceCharges.heightRate r)

def candidateState (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters)
    (k : Frequency) (start t : ℝ) : X (actualPositivePoint r parameters) k :=
  stateInclusion _ k (candidateForm r parameters k start t)

theorem candidateState_encode (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start t : ℝ) :
    candidateState r parameters k start t = encodeState _ k
      (inclusion _ k (chartLift _ k r.chart (q r start t))) (height r start t) :=
  stateInclusion_encodeForm _ _ _ _

theorem candidateState_physicalHeight (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start t : ℝ) :
    physicalHeight _ k (candidateState r parameters k start t) = height r start t := by
  rw [candidateState_encode, encodeState_physicalHeight]

private def encodePair (p : Point) (k : Frequency) : (V p k × PhaseVector) →L[ℝ] W p k :=
  (PiLp.continuousLinearEquiv 2 ℝ (FormComponent p k)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun
      | false => ContinuousLinearMap.fst ℝ (V p k) PhaseVector
      | true => heightScale p k • ContinuousLinearMap.snd ℝ (V p k) PhaseVector))

private theorem encodePair_apply (p : Point) (k : Frequency) (x : V p k × PhaseVector) :
    encodePair p k x = encodeForm p k x.1 x.2 := by
  apply form_ext p k <;> rfl

theorem candidateForm_deriv (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start t : ℝ) :
    HasDerivAt (candidateForm r parameters k start) (candidateRate r parameters k) t := by
  let p := actualPositivePoint r parameters
  have velocityDerivative := (chartLift p k r.chart).hasFDerivAt.comp_hasDerivAt t (q_deriv r start t)
  have derivative : HasDerivAt
      (fun s => encodePair p k (chartLift p k r.chart (q r start s), height r start s))
      (encodePair p k (chartLift p k r.chart (qDot r), FreeSurfaceSourceCharges.heightRate r)) t :=
    (encodePair p k).hasFDerivAt.comp_hasDerivAt t
      (velocityDerivative.prodMk (height_deriv r start t))
  change HasDerivAt
    (fun s => encodeForm p k (chartLift p k r.chart (q r start s)) (height r start s))
    (encodeForm p k (chartLift p k r.chart (qDot r)) (FreeSurfaceSourceCharges.heightRate r)) t
  simpa only [encodePair_apply] using derivative

theorem candidateForm_continuous (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ) :
    Continuous (candidateForm r parameters k start) :=
  continuous_iff_continuousAt.mpr fun t => (candidateForm_deriv r parameters k start t).continuousAt

theorem candidateState_continuous (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ) :
    Continuous (candidateState r parameters k start) :=
  (stateInclusion _ k).continuous.comp (candidateForm_continuous r parameters k start)

theorem continuous_memLp {E : Type*} [NormedAddCommGroup E] (f : ℝ → E)
    (continuous : Continuous f) (a b : ℝ) :
    MemLp f 2 (volume.restrict (Icc a b)) := by
  obtain ⟨C, bounded⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous.continuousOn
  refine (memLp_const C).mono' continuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bounded t ht

theorem chartLift_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (chart : free_surface.Chart) (q : PhaseVector) :
    formUnit p k unit (chartLift (FreeSurfaceHilbert.toPositivePoint p) k chart q) = FreeSurfaceSourceReconstruction.chartLift p chart q := by
  apply PiLp.ext
  intro i
  change scalarFormUnit p k unit (q i • chartScalar (FreeSurfaceHilbert.toPositivePoint p) k chart) = _
  rw [map_smul]
  exact congrArg (fun v => q i • v) (scalarFormUnit_coordinates p k unit _)

theorem candidateForm_unit (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters)
    (k : Frequency) (unit : waveNumber k = 1) (start t : ℝ) :
    formStateUnit (actualPhysicalPoint r parameters) k unit (candidateForm r parameters k start t) =
      FreeSurfaceSourceReconstruction.sourceForm r parameters start t := by
  rw [candidateForm, formStateUnit_encodeForm, chartLift_unit]
  rfl

theorem candidateState_unit (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters)
    (k : Frequency) (unit : waveNumber k = 1) (start t : ℝ) :
    stateUnit (actualPhysicalPoint r parameters) k unit (candidateState r parameters k start t) =
      FreeSurfaceSourceReconstruction.sourceState r parameters start t := by
  rw [candidateState, stateInclusion_unit, candidateForm_unit]
  rfl

end
end Navier.Semantics.FreeSurfaceModalCandidateLift
