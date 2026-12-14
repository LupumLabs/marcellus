import Navier.Evidence.Imports
import Navier.Arithmetic.Bits
import Navier.Arithmetic.Limbs
import Navier.Arithmetic.LimbOperations

/-! The word laws use Aeneas arrays but require neither extracted implementation. -/

run_cmd Lean.Elab.Command.liftCoreM do
  Navier.Evidence.checkImports "Shared limb arithmetic" [`Navier.Source, `Navier.ArithmeticSource]
