import Navier.CameraOmissionSource.Types

open Aeneas Aeneas.Std Result

namespace NavierCameraOmissionSource

def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} (value : Option T) :
    Result (core.ops.control_flow.ControlFlow (Option core.convert.Infallible) T) :=
  ok (match value with | some item => .Continue item | none => .Break none)

def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
    (T : Type) (value : Option core.convert.Infallible) : Result (Option T) :=
  match value with
  | none => ok none
  | some impossible => nomatch impossible

end NavierCameraOmissionSource
