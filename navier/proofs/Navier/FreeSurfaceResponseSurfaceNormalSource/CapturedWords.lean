import Navier.FreeSurfaceResponseSurfaceNormalSource.Funs
import Navier.FreeSurfaceResponseSurfaceNormalSource.OriginalWords

/-! The new exact endpoint query retains the actual immutable receipt capture.
Public borrowing, budget and native floating-word correspondence are separate
boundaries; the pure producer consumes the complete captured original row.
-/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseSurfaceNormalSource

namespace Navier.FreeSurfaceResponseSurfaceNormalSource.CapturedWords

open Navier.FreeSurfaceResponseDetail
open free_surface.response.surface_normal

set_option autoImplicit false
set_option warningAsError true

def right : SurfaceNormalSide → Bool
  | .StartRight => false
  | .EndLeft => true

def packet (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (side : SurfaceNormalSide) : SurfaceNormalWords where
  row := receiptPacket receipt mode phase
  mode := Navier.FreeSurfaceResponseSource.Capture.finiteWord mode (by decide)
  phase := Navier.FreeSurfaceResponseSource.Capture.finiteWord phase (by decide)
  side := side

theorem mode_val (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (side : SurfaceNormalSide) : (packet receipt mode phase side).mode.val = mode.val := rfl

theorem phase_val (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (side : SurfaceNormalSide) : (packet receipt mode phase side).phase.val = phase.val := rfl

theorem original_capture (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (side : SurfaceNormalSide) :
    NavierFreeSurfaceResponseSource.free_surface.response.words.Receipt.capture receipt
      (packet receipt mode phase side).mode (packet receipt mode phase side).phase 0#usize .Kinematic =
        ok (some (packet receipt mode phase side).row) :=
  successor_capture receipt mode phase

end Navier.FreeSurfaceResponseSurfaceNormalSource.CapturedWords
