import Navier.FreeSurfaceResponseCurl.PeakBounds
import Navier.FreeSurfaceResponseCurl.TimeQuadratic

/-! The whole-cell peak of the signed Cartesian curl difference at a fixed
source site and depth, on the common affine cell clock. -/

open Aeneas Aeneas.Std Result NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.TimePeak

open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters)
open Navier.Semantics
open Navier.FreeSurfaceResponse
open free_surface.response.vorticity
open TimeQuadratic
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

/-- The three matched modal calls furnish six difference polynomials per axis.
Each coefficient is subtracted exactly before applying the shared phase box. -/
def modalQuadratics (candidate control : Fin 3 → Array VorticityMode 3#usize) (axis : Fin 3) :
    ModePhases Quadratic := fun mode phase =>
  Quadratic.ofSamples
    (MatchedPoint.coefficientDifference (candidate 0) (control 0) mode axis phase)
    (MatchedPoint.coefficientDifference (candidate 1) (control 1) mode axis phase)
    (MatchedPoint.coefficientDifference (candidate 2) (control 2) mode axis phase)

def sourcePhaseBox (phases : Fin 3 → free_surface.phase.PhaseEnclosure) : PhaseBox := fun mode phase =>
  let interval := MatchedPoint.phaseInterval (phases mode) phase
  ((interval.lower.val : ℚ) / (Navier.FreeSurface.PhaseModel.scale : ℚ),
    (interval.upper.val : ℚ) / (Navier.FreeSurface.PhaseModel.scale : ℚ))

private noncomputable def sitePhases (point : Array free_surface.phase.TurnCoordinate 2#usize) : ModePhases ℝ :=
  fun mode phase => phaseValue (entry free_surface.response.WAVES mode) point phase

private theorem sourcePhaseBox_contains (point : Array free_surface.phase.TurnCoordinate 2#usize)
    (phases : Fin 3 → free_surface.phase.PhaseEnclosure)
    (phaseCalls : ∀ mode : Fin 3, NavierFreeSurfacePhaseSource.free_surface.phase.evaluate
      (entry free_surface.response.WAVES mode) point = ok (phases mode)) :
    (sourcePhaseBox phases).Contains (sitePhases point) := by
  intro mode phase
  simpa only [sourcePhaseBox, sitePhases, FreeSurfacePhaseEnclosure.Contains, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast] using
    (phaseValue_enclosed (entry free_surface.response.WAVES mode) point (phases mode) phase (phaseCalls mode))

private theorem evalReal_ofSamples (first middle last : ℚ) (theta : ℝ) :
    (Quadratic.ofSamples first middle last).evalReal theta = interpolate first middle last theta := by
  simp [Quadratic.ofSamples, Quadratic.evalReal, interpolate]
  ring

/-- Bound the real Cartesian curl difference throughout the matched cell.
The lower endpoint is witnessed at a rational time on that same cell clock. -/
theorem matched_cell_enclosure {candidate control : Receipt}
    {candidateAdmitted : AdmittedParameters candidate} {controlAdmitted : AdmittedParameters control}
    {depth : VorticityDepth} (candidateSamples : Samples candidate candidateAdmitted depth)
    (controlSamples : Samples control controlAdmitted depth)
    (sameParameters : candidate.operator.«parameters».bits = control.operator.«parameters».bits)
    (clock : CommonClock candidate control) (point : Array free_surface.phase.TurnCoordinate 2#usize)
    (phases : Fin 3 → free_surface.phase.PhaseEnclosure)
    (phaseCalls : ∀ mode : Fin 3, NavierFreeSurfacePhaseSource.free_surface.phase.evaluate
      (entry free_surface.response.WAVES mode) point = ok (phases mode)) (axis : Fin 3) :
    Encloses (modalQuadratics candidateSamples.modes controlSamples.modes axis) (sourcePhaseBox phases)
      (fun theta => curlDifferenceAt candidateAdmitted controlAdmitted depth point theta axis) := by
  let coefficients := modalQuadratics candidateSamples.modes controlSamples.modes axis
  have difference_eq : (fun theta => curlDifferenceAt candidateAdmitted controlAdmitted depth point theta axis) =
      value coefficients (sitePhases point) := by
    funext theta
    rw [curl_difference_eq candidateSamples controlSamples sameParameters clock point theta axis]
    simp only [value, coefficients, modalQuadratics, evalReal_ofSamples, sitePhases]
  rw [difference_eq]
  exact encloses coefficients (sourcePhaseBox phases) (sitePhases point) (sourcePhaseBox_contains point phases phaseCalls)

/-- Source qualification from the six successful modal calls at the exact
binary64 node words, together with the three successful phase calls. -/
theorem successful_source_matched_cell_enclosure {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (depth : VorticityDepth) (depthAdmitted : CatalogueObservation.TimeWord.Admitted depth.bits.val)
    (candidateInput controlInput : Fin 3 → VorticityWords)
    (candidateModes controlModes : Fin 3 → Array VorticityMode 3#usize)
    (candidateCaptured : ∀ j, capture_words candidate depth (nodeTime j) = ok (.Ok (candidateInput j)))
    (controlCaptured : ∀ j, capture_words control depth (nodeTime j) = ok (.Ok (controlInput j)))
    (candidateEvaluated : ∀ j, kernel.evaluate (candidateInput j) = ok (.Ok (candidateModes j)))
    (controlEvaluated : ∀ j, kernel.evaluate (controlInput j) = ok (.Ok (controlModes j)))
    (sameParameters : candidate.operator.«parameters».bits = control.operator.«parameters».bits)
    (clock : CommonClock candidate control) (point : Array free_surface.phase.TurnCoordinate 2#usize)
    (phases : Fin 3 → free_surface.phase.PhaseEnclosure)
    (phaseCalls : ∀ mode : Fin 3, NavierFreeSurfacePhaseSource.free_surface.phase.evaluate
      (entry free_surface.response.WAVES mode) point = ok (phases mode)) (axis : Fin 3) :
    Encloses (modalQuadratics candidateModes controlModes axis) (sourcePhaseBox phases)
      (fun theta => curlDifferenceAt candidateAdmitted controlAdmitted depth point theta axis) :=
  matched_cell_enclosure
    (.ofNodeSource candidate candidateAdmitted depth candidateInput candidateModes depthAdmitted
      candidateCaptured candidateEvaluated)
    (.ofNodeSource control controlAdmitted depth controlInput controlModes depthAdmitted controlCaptured controlEvaluated)
    sameParameters clock point phases phaseCalls axis

end Navier.FreeSurfaceResponseCurl.TimePeak
