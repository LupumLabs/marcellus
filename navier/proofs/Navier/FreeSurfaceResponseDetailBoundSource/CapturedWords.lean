import Navier.FreeSurfaceResponseDetailBoundSource.Admission
import Navier.FreeSurfaceResponseDetailBoundSource.Evaluation

/-! The pure producer's words at an actual historical transfer and successor.
The original receipt capture and cumulative partition are retained verbatim. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseDetailBoundSource

namespace Navier.FreeSurfaceResponseDetailBoundSource.CapturedWords

open Navier.FreeSurfaceResponseDetail
open free_surface.response.observation_bound

set_option autoImplicit false
set_option warningAsError true

def packet (transfer : Transfer) (successor : Receipt) (mode : Fin 3) (phase : Fin 2)
    (depth : DetailDepth) : DetailPressureWords where
  transfer := Navier.FreeSurfaceResponseDetailSource.Capture.packet transfer mode phase
  successor := receiptPacket successor mode phase
  mode := Navier.FreeSurfaceResponseSource.Capture.finiteWord mode (by decide)
  phase := Navier.FreeSurfaceResponseSource.Capture.finiteWord phase (by decide)
  depth := depth

theorem mode_val (transfer : Transfer) (successor : Receipt) (mode : Fin 3) (phase : Fin 2)
    (depth : DetailDepth) : (packet transfer successor mode phase depth).mode.val = mode.val := rfl

theorem phase_val (transfer : Transfer) (successor : Receipt) (mode : Fin 3) (phase : Fin 2)
    (depth : DetailDepth) : (packet transfer successor mode phase depth).phase.val = phase.val := rfl

end Navier.FreeSurfaceResponseDetailBoundSource.CapturedWords
