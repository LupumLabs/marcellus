import Navier.FreeSurfaceResponseSurfaceObservationSource.Funs
import Navier.FreeSurfaceResponseSurfaceObservationSource.OriginalWords

/-! The actual immutable receipt capture supplies all six original phase rows.
The native borrowing, authentication and budget lifecycle is a separate boundary.
-/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseSurfaceObservationSource

namespace Navier.FreeSurfaceResponseSurfaceObservationSource.CapturedWords

open Navier.FreeSurfaceResponseDetail
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.catalogue_observation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

def packet (receipt : Receipt) (time : CellLocalTime) (mask : HorizontalObservationMask) :
    CatalogueObservationWords where
  rows := Array.make 3#usize [
    Array.make 2#usize [receiptPacket receipt 0 0, receiptPacket receipt 0 1],
    Array.make 2#usize [receiptPacket receipt 1 0, receiptPacket receipt 1 1],
    Array.make 2#usize [receiptPacket receipt 2 0, receiptPacket receipt 2 1]]
  time := time
  mask := mask

def rows (words : CatalogueObservationWords) : OriginalWords.Rows :=
  fun mode phase => entry (entry words.rows ⟨mode.val, mode.isLt⟩) ⟨phase.val, phase.isLt⟩

def selected (mask : HorizontalObservationMask) : Navier.FreeSurfaceResponse.CatalogueObservation.Mask :=
  fun mode => entry mask.retained ⟨mode.val, mode.isLt⟩

theorem row_captured (receipt : Receipt) (time : CellLocalTime) (mask : HorizontalObservationMask)
    (mode : Fin 3) (phase : Fin 2) :
    rows (packet receipt time mask) mode phase = receiptPacket receipt mode phase := by
  fin_cases mode <;> fin_cases phase <;> rfl

theorem rows_captured (receipt : Receipt) (time : CellLocalTime) (mask : HorizontalObservationMask) :
    rows (packet receipt time mask) = OriginalWords.receiptRows receipt := by
  funext mode phase
  exact row_captured receipt time mask mode phase

theorem original_capture (receipt : Receipt) (time : CellLocalTime) (mask : HorizontalObservationMask)
    (mode : Fin 3) (phase : Fin 2) :
    NavierFreeSurfaceResponseSource.free_surface.response.words.Receipt.capture receipt
      (Navier.FreeSurfaceResponseSource.Capture.finiteWord mode (by decide))
      (Navier.FreeSurfaceResponseSource.Capture.finiteWord phase (by decide)) 0#usize .Kinematic =
        ok (some (rows (packet receipt time mask) mode phase)) := by
  rw [row_captured]
  exact successor_capture receipt mode phase

theorem same_stages (receipt : Receipt) (time : CellLocalTime) (mask : HorizontalObservationMask)
    (mode : Fin 3) (phase : Fin 2) :
    (rows (packet receipt time mask) mode phase).temporal.stages =
      (rows (packet receipt time mask) 0 0).temporal.stages := by
  simp only [row_captured]
  rfl

end Navier.FreeSurfaceResponseSurfaceObservationSource.CapturedWords
