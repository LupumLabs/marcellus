import Navier.FreeSurfaceResponseVerticalEnstrophy.Semantics
import Navier.FreeSurfaceResponseDetail.Polynomial

/-! The six rows selected by `Receipt::capture(mode, phase, 0, Kinematic)`.
The exact local time word and original time polynomial determine each sampled
shape amplitude. The physical interpretation is at the receipt's own order. -/

open Aeneas Aeneas.Std Result

namespace Navier.FreeSurfaceResponseVerticalEnstrophy

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSource Capture
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev Rows := Fin 3 → Fin 2 → RowWords

abbrev AdmittedParameters (receipt : Receipt) :=
  Admission.AdmittedPrefix receipt.operator.«parameters».bits 6

def originalParameters (receipt : Receipt) (admitted : AdmittedParameters receipt) : Parameters :=
  (Admission.originalWords receipt.operator.«parameters».bits admitted).parameters

def capturedRows (receipt : Receipt) : Rows :=
  fun mode phase => Capture.captured receipt mode phase 0#usize .Kinematic

theorem receipt_capture (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) :
    NavierFreeSurfaceResponseSource.free_surface.response.words.Receipt.capture receipt
      (Capture.finiteWord mode (by decide)) (Capture.finiteWord phase (by decide))
      0#usize .Kinematic = ok (some (capturedRows receipt mode phase)) := by
  apply Capture.receipt_call
  · cases receipt.method <;> decide
  · trivial

theorem captured_order (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) :
    (entry (capturedRows receipt mode phase).order (1 : Fin 2)).val =
      receipt.operator.order.transverse.val := rfl

theorem captured_parameters (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) :
    (capturedRows receipt mode phase).«parameters» = receipt.operator.«parameters».bits := rfl

theorem captured_temporal (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) :
    (capturedRows receipt mode phase).temporal.stages.val = Capture.stageCount receipt.method := by
  cases method : receipt.method <;> simp [capturedRows, Capture.captured, Capture.descriptor, method]
  all_goals rfl

theorem same_base_fields (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) :
    let base := capturedRows receipt 0 0
    let row := capturedRows receipt mode phase
    row.«parameters» = base.«parameters» ∧ row.order = base.order ∧ row.temporal = base.temporal :=
  ⟨rfl, rfl, rfl⟩

theorem captured_frequency (receipt : Receipt) (mode : Fin 3) (phase axis : Fin 2) :
    (entry (capturedRows receipt mode phase).integer_wave axis).val = (responseBand.frequency mode).wavevector axis :=
  Data.captured_wave receipt mode phase 0#usize .Kinematic axis

def integerWaveSquare (row : RowWords) : ℤ :=
  (entry row.integer_wave (0 : Fin 2)).val ^ 2 + (entry row.integer_wave (1 : Fin 2)).val ^ 2

theorem captured_waveSquare (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (mode : Fin 3) (phase : Fin 2) :
    let row := capturedRows receipt mode phase
    (originalParameters receipt admitted).waveSquare (responseBand.frequency mode) =
      wordValue (entry row.«parameters» (5 : Fin 6)).val ^ 2 * (integerWaveSquare row : ℝ) := by
  dsimp only
  simp only [integerWaveSquare, Int.cast_add, Int.cast_pow, captured_frequency,
    Parameters.waveSquare, FreeSurfaceModeFamily.waveSquare]
  rfl

theorem captured_depth (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (mode : Fin 3) (phase : Fin 2) :
    (originalParameters receipt admitted).physical.1.depth =
      wordValue (entry (capturedRows receipt mode phase).«parameters» (0 : Fin 6)).val := rfl

theorem captured_density (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (mode : Fin 3) (phase : Fin 2) :
    (originalParameters receipt admitted).physical.1.density =
      wordValue (entry (capturedRows receipt mode phase).«parameters» (1 : Fin 6)).val := rfl

/-- The shape amplitudes used at the sampled time, with the receipt's active prefix. -/
def amplitude (row : RowWords) (sector : Sector) (i : Fin 8) (theta : ℝ) : ℝ :=
  if i.val < (entry row.order sector.index).val then cellValue row sector i theta else 0

theorem cellValue_weights (row : RowWords) (sector : Sector) (i : Fin 8) (theta : ℝ) :
    cellValue row sector i theta =
      let old := decoded (sectorSource row sector) i
      let first := decoded (sectorStage row 0 sector) i
      let last := decoded (sectorStage row 1 sector) i
      if row.temporal.stages.val = 1 then (1 - theta) * old + theta * first
      else ((2 * (1 - 4 * theta + 3 * theta ^ 2)) * old +
        (9 * (theta - theta ^ 2)) * first + (3 * theta ^ 2 - theta) * last) / 2 := by
  by_cases euler : row.temporal.stages.val = 1
  all_goals simp [cellValue, sectorCoefficients, temporalCoefficients, euler,
    ResidualMoments.path, ResidualMoments.eulerCoefficients, ResidualMoments.radauCoefficients,
    Fin.sum_univ_three]
  all_goals ring

def sectorBasis : Sector → Fin 8 → ClampedPolynomial
  | .poloidal => poloidal
  | .transverse => transversePotential

def slopeProfile (sector : Sector) (rows : Rows) (theta : ℝ) : Profiles :=
  fun mode r => WithLp.toLp 2 (fun phase =>
    ∑ i : Fin 8, amplitude (rows mode phase) sector i theta * (sectorBasis sector i).profile.slope r)

theorem slopeProfile_continuous (sector : Sector) (rows : Rows) (theta : ℝ) (mode : Fin 3) :
    Continuous (slopeProfile sector rows theta mode) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro phase
  apply continuous_finsetSum
  intro index _
  exact (Polynomial.continuous _).const_mul _

theorem captured_elapsed (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (theta : U64) (positive : 0 < duration (capturedRows receipt mode phase)) :
    (wordValue receipt.duration.bits.val * wordValue theta.val) /
      duration (capturedRows receipt mode phase) = wordValue theta.val := by
  change duration (capturedRows receipt mode phase) * wordValue theta.val /
    duration (capturedRows receipt mode phase) = wordValue theta.val
  exact mul_div_cancel_left₀ _ positive.ne'

theorem captured_verticalEnstrophy_sum (receipt : Receipt) (admitted : AdmittedParameters receipt) (theta : U64) :
    let p := originalParameters receipt admitted
    let rows := capturedRows receipt
    let w := slopeProfile .poloidal rows (wordValue theta.val)
    let b := slopeProfile .transverse rows (wordValue theta.val)
    verticalEnstrophy p w b = ∑ mode, modeVerticalEnstrophy p mode (b mode) :=
  verticalEnstrophy_sum _ _ _ (slopeProfile_continuous _ _ _)

theorem captured_modal_kinetic_relation (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (mode : Fin 3) (theta : U64) :
    let p := originalParameters receipt admitted
    let rows := capturedRows receipt
    let row := rows mode 0
    let b := slopeProfile .transverse rows (wordValue theta.val)
    modeVerticalEnstrophy p mode (b mode) =
      wordValue (entry row.«parameters» (5 : Fin 6)).val ^ 2 * (integerWaveSquare row : ℝ) *
        modeTransverseKinetic p mode (b mode) /
          wordValue (entry row.«parameters» (1 : Fin 6)).val := by
  dsimp only
  rw [modeVerticalEnstrophy_eq, captured_waveSquare receipt admitted mode 0, captured_density receipt admitted mode 0]

end
end Navier.FreeSurfaceResponseVerticalEnstrophy
