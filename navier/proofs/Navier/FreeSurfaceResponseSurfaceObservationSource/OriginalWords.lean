import Navier.FreeSurfaceResponse.CatalogueObservation
import Navier.FreeSurfaceResponseDetail.Observation

/-! The observation meaning uses the existing original-word temporal height
polynomial and current physical slope realization, at the exact declared local
time. It carries no continuum horizontal tail or point-normal assertion. -/

namespace Navier.FreeSurfaceResponseSurfaceObservationSource.OriginalWords

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.Semantics FreeSurfaceCellCertificate
open CatalogueObservation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev Rows := Fin 3 → Fin 2 → RowWords

def coefficients (rows : Rows) (theta : ℝ) : CatalogueObservation.Coefficients :=
  fun mode phase => heightValue (rows mode phase) theta

def fundamental (rows : Rows) : ℝ := wordValue (entry (rows 0 0).«parameters» ⟨5, by decide⟩).val

def receiptRows (receipt : Receipt) : Rows := receiptPacket receipt

def receiptCoefficients (receipt : Receipt) (theta : ℝ) : CatalogueObservation.Coefficients :=
  coefficients (receiptRows receipt) theta

theorem receipt_fundamental (receipt : Receipt)
    (admitted : FreeSurfaceResponseSource.Admission.AdmittedPrefix receipt.operator.«parameters».bits 6) :
    fundamental (receiptRows receipt) =
      (FreeSurfaceResponseSource.Admission.originalWords receipt.operator.«parameters».bits admitted).parameters.fundamental := by
  rfl

/-- The full-torus mean is the same existing physical readout functional in
metre coordinates; the source packet only supplies its temporal coefficients. -/
theorem physical_readout_contact (receipt : Receipt) (theta : ℝ)
    (admitted : FreeSurfaceResponseSource.Admission.AdmittedPrefix receipt.operator.«parameters».bits 6) :
    let p := (FreeSurfaceResponseSource.Admission.originalWords receipt.operator.«parameters».bits admitted).parameters
    normalizedMean p (fun x => normalZ
      (physicalSlope p (phases (receiptCoefficients receipt theta)) ![1,0] x)
      (physicalSlope p (phases (receiptCoefficients receipt theta)) ![0,1] x)) =
      meanNz (fundamental (receiptRows receipt)) (receiptCoefficients receipt theta) := by
  dsimp only
  rw [receipt_fundamental]
  exact physical_mean_contact _ _

end
end Navier.FreeSurfaceResponseSurfaceObservationSource.OriginalWords
