import Navier.FreeSurfaceResponseSurfaceNormalSource.Reconstruction
import Navier.FreeSurfaceResponseSurfaceNormalSource.Evaluation
import Navier.FreeSurfaceResponseSurfaceNormalSource.CapturedWords

/-! Successful native-used exact endpoint terms and their conditional continuum
consumer. No continuum envelope is constructed by the finite source producer.
The same receipt, mode, real phase and declared load side fix every reference.
-/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseSurfaceNormalSource

namespace Navier.FreeSurfaceResponseSurfaceNormalSource.Producer

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily
open SharedArithmetic
open free_surface.response.surface_normal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem original_words_successful (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (side : SurfaceNormalSide) (output : Components)
    (actual : kernel.evaluate (CapturedWords.packet receipt mode phase side) = ok (.Ok output)) :
    PhysicalAssembly.Meaning (CapturedWords.packet receipt mode phase side) phase (CapturedWords.right side)
      (Evaluation.multiplier (CapturedWords.packet receipt mode phase side).mode) output := by
  obtain ⟨inputs, jets, inputCall, reconstructCall, assemblyCall⟩ :=
    Evaluation.successful _ output (by change mode.val < 3; exact mode.isLt) actual
  have chart := Admission.successful _ inputs inputCall
  have generated := Reconstruction.successful (CapturedWords.packet receipt mode phase side) inputs
    phase (by rfl) chart jets reconstructCall
  exact PhysicalAssembly.successful _ inputs _ phase (CapturedWords.right side) jets output chart generated assemblyCall

theorem multiplier_captured (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (side : SurfaceNormalSide) :
    ((Evaluation.multiplier (CapturedWords.packet receipt mode phase side).mode).val : ℝ) =
      FreeSurfaceModeFamily.waveSquare (responseBand.frequency mode) := by
  simp only [Evaluation.multiplier, CapturedWords.mode_val,
    FreeSurfaceModeFamily.waveSquare, catalogue_words]
  fin_cases mode <;> norm_num

/-- The identified reference term is the current exact bulk-readout denotation.
Original positive parameter-word admission is kept explicit, as in the existing
selected lanes. This does not assert bitwise equality with a floating readout. -/
theorem current_readout_successful (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (side : SurfaceNormalSide)
    (admitted : FreeSurfaceResponseSource.Admission.AdmittedPrefix receipt.operator.«parameters».bits 6)
    (output : Components)
    (actual : kernel.evaluate (CapturedWords.packet receipt mode phase side) = ok (.Ok output)) :
    let p := (FreeSurfaceResponseSource.Admission.originalWords receipt.operator.«parameters».bits admitted).parameters
    let theta := OriginalWords.endpointTheta (CapturedWords.right side)
    Quotients.signed output.reference_stress output.denominator =
      (FreeSurfaceResponseResidualSource.StoredPressureObservation.rawNormalStress p (responseBand.frequency mode) 1
        (fun other => receiptState (receiptPacket receipt mode other) theta)
        (fun other => receiptRate (receiptPacket receipt mode other) theta)) phase := by
  dsimp only
  have meaning := original_words_successful receipt mode phase side output actual
  rw [meaning.stress]
  let p := (FreeSurfaceResponseSource.Admission.originalWords receipt.operator.«parameters».bits admitted).parameters
  let row := receiptPacket receipt mode phase
  have q : OriginalWords.waveSquare row
      (Evaluation.multiplier (CapturedWords.packet receipt mode phase side).mode).val =
      p.waveSquare (responseBand.frequency mode) := by
    change ((Evaluation.multiplier (CapturedWords.packet receipt mode phase side).mode).val : ℝ) *
      p.fundamental ^ 2 = p.fundamental ^ 2 * FreeSurfaceModeFamily.waveSquare (responseBand.frequency mode)
    rw [multiplier_captured]
    ring
  have current := OriginalWords.current_readout_denotation p (responseBand.frequency mode) row
    (CapturedWords.right side) phase
  change OriginalWords.rowStress row
    (Evaluation.multiplier (CapturedWords.packet receipt mode phase side).mode).val
    (CapturedWords.right side) = _
  rw [OriginalWords.rowStress, q]
  exact current.symm

/-- The weak physical surface balance and physical height-energy premise use
the same original parameters, load side, height and reference as the successful
source call. The receipt supplies reference/history context, not a PDE bound. -/
theorem continuum_bounds_successful (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (side : SurfaceNormalSide)
    (admitted : FreeSurfaceResponseSource.Admission.AdmittedPrefix receipt.operator.«parameters».bits 6)
    (output : Components)
    (actual : kernel.evaluate (CapturedWords.packet receipt mode phase side) = ok (.Ok output))
    (physicalHeight physicalStress errorRoot : ℝ)
    (boundaryBalance : physicalStress =
      OriginalWords.normal (receiptPacket receipt mode phase) phase (CapturedWords.right side) -
        OriginalWords.rowRestoring (receiptPacket receipt mode phase)
          (Evaluation.multiplier (CapturedWords.packet receipt mode phase side).mode).val * physicalHeight)
    (rootNonnegative : 0 ≤ errorRoot)
    (heightEnergy : OriginalWords.rowRestoring (receiptPacket receipt mode phase)
      (Evaluation.multiplier (CapturedWords.packet receipt mode phase side).mode).val *
      (physicalHeight - OriginalWords.height (receiptPacket receipt mode phase) (CapturedWords.right side)) ^ 2 / 2 ≤
        errorRoot ^ 2) :
    let R := OriginalWords.rowRestoring (receiptPacket receipt mode phase)
      (Evaluation.multiplier (CapturedWords.packet receipt mode phase side).mode).val
    |physicalStress - Quotients.signed output.balance_center output.denominator| ≤ Real.sqrt (2 * R) * errorRoot ∧
      |physicalStress - Quotients.signed output.reference_stress output.denominator| ≤
        |Quotients.signed output.normal_defect output.denominator| + Real.sqrt (2 * R) * errorRoot ∧
      (let p := (FreeSurfaceResponseSource.Admission.originalWords receipt.operator.«parameters».bits admitted).parameters
       let theta := OriginalWords.endpointTheta (CapturedWords.right side)
       Quotients.signed output.reference_stress output.denominator =
        (FreeSurfaceResponseResidualSource.StoredPressureObservation.rawNormalStress p (responseBand.frequency mode) 1
          (fun other => receiptState (receiptPacket receipt mode other) theta)
          (fun other => receiptRate (receiptPacket receipt mode other) theta)) phase) := by
  dsimp only
  have meaning := original_words_successful receipt mode phase side output actual
  refine ⟨?_, ?_, current_readout_successful receipt mode phase side admitted output actual⟩
  · rw [meaning.center]
    exact SurfaceNormalBalance.balance_center_bound _ _ _ _ _ _ boundaryBalance
      meaning.restoring_positive rootNonnegative heightEnergy
  · rw [meaning.stress, meaning.defect]
    exact SurfaceNormalBalance.bulk_reference_bound _ _ _ _ _ _ _ boundaryBalance
      meaning.restoring_positive rootNonnegative heightEnergy

/-- A nonzero original normal defect cannot be relabeled as the current
diagnostic residual: the latter has its opposite sign, after signed cancellation. -/
theorem nonzero_sign_successful (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (side : SurfaceNormalSide) (output : Components)
    (actual : kernel.evaluate (CapturedWords.packet receipt mode phase side) = ok (.Ok output))
    (nonzero : OriginalWords.rowDefect (receiptPacket receipt mode phase)
      (Evaluation.multiplier (CapturedWords.packet receipt mode phase side).mode).val phase (CapturedWords.right side) ≠ 0) :
    let diagnostic := OriginalWords.rowStress (receiptPacket receipt mode phase)
      (Evaluation.multiplier (CapturedWords.packet receipt mode phase side).mode).val (CapturedWords.right side) +
      OriginalWords.rowRestoring (receiptPacket receipt mode phase)
        (Evaluation.multiplier (CapturedWords.packet receipt mode phase side).mode).val *
        OriginalWords.height (receiptPacket receipt mode phase) (CapturedWords.right side) -
      OriginalWords.normal (receiptPacket receipt mode phase) phase (CapturedWords.right side)
    diagnostic = -Quotients.signed output.normal_defect output.denominator ∧
      diagnostic ≠ Quotients.signed output.normal_defect output.denominator := by
  dsimp only
  have meaning := original_words_successful receipt mode phase side output actual
  rw [meaning.defect, OriginalWords.row_diagnostic_sign]
  refine ⟨rfl, ?_⟩
  intro same
  apply nonzero
  dsimp only [CapturedWords.packet] at nonzero same ⊢
  linarith

end
end Navier.FreeSurfaceResponseSurfaceNormalSource.Producer
