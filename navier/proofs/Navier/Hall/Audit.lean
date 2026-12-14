import Navier.Evidence.Imports
import Navier.Hall.Exact

/-! The physical radius result must replay independently of the extracted checker. -/

run_cmd Lean.Elab.Command.liftCoreM do
  Navier.Evidence.checkImports "Hall radius"
    [`Aeneas, `NavierHomPolyCapture, `Navier.HomPolyCapture, `Navier.CyclicTail.Capture]

namespace Navier.Analysis.Hall.Witness

set_option autoImplicit false
set_option maxRecDepth 4096

-- Reusing the lower degree polynomial for both gains loses the first mode.
example : {row 1 with b := (row 1).a}.valid = false := by decide +kernel

-- Natural subtraction cannot silently turn a negative lower bound into a valid zero.
example : (Gain.Bounds.valid ⟨3, 4, 6, 1⟩) = false := by decide +kernel

-- The zero speed is excluded from the live sample set.
example : (row 0).valid = false := by decide +kernel

end Navier.Analysis.Hall.Witness
