import Navier.Evidence.Imports
import Navier.Semantics.FreeSurfacePhasePath
import Navier.Semantics.FreeSurfaceTimeCertificate

/-! The physical estimates must also apply to data supplied independently of a capture. -/

run_cmd Lean.Elab.Command.liftCoreM do
  Navier.Evidence.checkImports "Free-surface phase and time estimates"
    [`Aeneas, `Navier.FreeSurfaceSource, `Navier.ArithmeticSource, `Navier.Source]
