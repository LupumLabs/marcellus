import Navier.FreeSurfaceResponseResidualSource.PhysicalAssemblyInputs
import Navier.FreeSurfaceResponseResidualSource.LoadAssembly

/-! The original affine endpoint traction, including both Cartesian shear
components and both phases. Integer catalogue projections are kept separate
from multiplication by the original physical fundamental wavenumber. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.PhysicalLoad

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response.residual
open Navier.FreeSurfaceResponse
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeTraction
open ResidualAssemblyCore TraversalContext

def address (last : Bool) (mode : Fin 3) (phase : Fin 2) (component : Fin 3) : Fin 352 :=
  ⟨313+(if last then 18 else 0)+6*mode.val+2*component.val+phase.val, by
    have := mode.isLt
    have := phase.isLt
    have := component.isLt
    cases last <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩

theorem endpoint_word (receipt : Receipt) (last : Bool) (mode : Fin 3) (phase : Fin 2) (component : Fin 3) :
    LoadAssembly.endpointWord receipt last mode phase component = OriginalWords.originalWord receipt (address last mode phase component) := by
  cases last <;> fin_cases mode <;> fin_cases phase <;> fin_cases component <;> rfl

theorem endpoint_finite {receipt : Receipt} {inputs : assembly.Inputs} (context : SetupContext receipt inputs)
    (last : Bool) (mode : Fin 3) (phase : Fin 2) (component : Fin 3) :
    Navier.SourceProofs.Word.exponent (LoadAssembly.endpointWord receipt last mode phase component) < 2047 := by
  rw [endpoint_word]
  exact PhysicalInputs.original_words_finite context _

def endpoint (receipt : Receipt) (last : Bool) (mode : Fin 3) : OriginalLoad.Load where
  normal := WithLp.toLp 2 (fun phase => wordValue (LoadAssembly.endpointWord receipt last mode phase 0).val)
  shear := fun axis => WithLp.toLp 2 (fun phase => wordValue
    (LoadAssembly.endpointWord receipt last mode phase ⟨axis.val+1, by have := axis.isLt; omega⟩).val)

def coefficient (receipt : Receipt) (mode : Fin 3) (power : Fin 3) : OriginalLoad.Load where
  normal := WithLp.toLp 2 (fun phase => (LoadAssembly.affineLoad receipt mode phase power.val 0 : ℝ))
  shear := fun axis => WithLp.toLp 2 (fun phase =>
    (LoadAssembly.affineLoad receipt mode phase power.val ⟨axis.val+1, by have := axis.isLt; omega⟩ : ℝ))

theorem normal_path (receipt : Receipt) (mode : Fin 3) (theta : ℝ) :
    ResidualMoments.path (fun power => (coefficient receipt mode power).normal) theta =
      (OriginalLoad.affine (endpoint receipt false mode) (endpoint receipt true mode) theta).normal := by
  apply PiLp.ext
  intro phase
  simp [ResidualMoments.path, Fin.sum_univ_three, coefficient, OriginalLoad.affine,
    endpoint, LoadAssembly.affineLoad, ResidualWords.rationalWord_cast]
  ring

theorem shear_path (receipt : Receipt) (mode : Fin 3) (axis : Fin 2) (theta : ℝ) :
    ResidualMoments.path (fun power => (coefficient receipt mode power).shear axis) theta =
      (OriginalLoad.affine (endpoint receipt false mode) (endpoint receipt true mode) theta).shear axis := by
  apply PiLp.ext
  intro phase
  simp [ResidualMoments.path, Fin.sum_univ_three, coefficient, OriginalLoad.affine,
    endpoint, LoadAssembly.affineLoad, ResidualWords.rationalWord_cast]
  ring

def projected (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (power : Fin 3) (transverse : Bool) : ℚ :=
  LoadAssembly.affineLoad receipt mode phase power.val 1 * (LoadAssembly.direction mode transverse 0 : ℚ) +
    LoadAssembly.affineLoad receipt mode phase power.val 2 * (LoadAssembly.direction mode transverse 1 : ℚ)

def turned (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (power : Fin 3) : ℚ :=
  if phase.val = 0 then projected receipt mode (PoloidalAssembly.oppositePhase phase) power false
    else -projected receipt mode (PoloidalAssembly.oppositePhase phase) power false

theorem projected_value (receipt : Receipt) (inputs : assembly.Inputs) (mode : Fin 3) (phase : Fin 2)
    (power : Fin 3) (transverse : Bool) :
    LoadAssembly.projectedLoadValue receipt inputs mode phase power.val transverse =
      PhysicalInputs.basisScaleQ inputs * projected receipt mode phase power transverse := by
  unfold LoadAssembly.projectedLoadValue LoadAssembly.loadValue projected PhysicalInputs.basisScaleQ PhysicalInputs.scaleQ
  ring

theorem longitudinal_direction (mode : Fin 3) (axis : Fin 2) :
    (LoadAssembly.direction mode false axis : ℝ) = ((responseBand.frequency mode).wavevector axis : ℝ) := by
  fin_cases mode <;> fin_cases axis
  all_goals norm_num [LoadAssembly.direction, free_surface.response.WAVES, readAt, Array.make, catalogue_words]

theorem transverse_direction (mode : Fin 3) (axis : Fin 2) :
    (LoadAssembly.direction mode true axis : ℝ) =
      if axis.val = 0 then -((responseBand.frequency mode).wavevector 1 : ℝ)
      else ((responseBand.frequency mode).wavevector 0 : ℝ) := by
  fin_cases mode <;> fin_cases axis
  all_goals norm_num [LoadAssembly.direction, free_surface.response.WAVES, readAt, Array.make, catalogue_words]

theorem longitudinal (p : Parameters) (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (power : Fin 3) :
    longitudinalShear p (responseBand.frequency mode) (coefficient receipt mode power).shear phase =
      p.fundamental * (projected receipt mode phase power false : ℝ) := by
  simp [longitudinalShear, wave, Fin.sum_univ_two, coefficient, projected, longitudinal_direction]
  ring

theorem transverse (p : Parameters) (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (power : Fin 3) :
    transverseShear p (responseBand.frequency mode) (coefficient receipt mode power).shear phase =
      p.fundamental * (projected receipt mode phase power true : ℝ) := by
  simp [transverseShear, perpendicular, wave, Fin.sum_univ_two, coefficient, projected, transverse_direction]
  ring

theorem turned_longitudinal (p : Parameters) (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (power : Fin 3) :
    phaseTurn (longitudinalShear p (responseBand.frequency mode) (coefficient receipt mode power).shear) phase =
      p.fundamental * (turned receipt mode phase power : ℝ) := by
  fin_cases phase <;> norm_num [phaseTurn_apply, turned, PoloidalAssembly.oppositePhase, longitudinal]

end
end Navier.FreeSurfaceResponseResidualSource.PhysicalLoad
