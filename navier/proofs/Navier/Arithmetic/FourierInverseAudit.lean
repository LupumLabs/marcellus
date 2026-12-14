import Navier.Arithmetic.FourierStencilBounds
import Navier.Arithmetic.FourierStencilReplay
import Navier.Evidence.Imports
import Navier.SteadyInverseMeaning

/-! The exact finite scan and its meaning must build without any extracted kernel. -/

run_cmd Lean.Elab.Command.liftCoreM do
  Navier.Evidence.checkImports "Finite Fourier inverse"
    [`Aeneas, `Navier.HomPolyCapture, `Navier.FiniteFourierInverseReplay, `Navier.SteadyInverseCapture]

/-- info: 'Navier.FourierStencil.check_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierStencil.check_eq

/-- info: 'Navier.FourierStencil.entries_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierStencil.entries_cap

open Navier.FourierStencil

-- At a cube corner only inward shifts survive. Rows stay in cyclic order.
#guard (generate 0).map Prod.fst == [0, 3, 4, 5, 75, 76, 77, 15, 16, 17]

-- Opposite unit waves straddle the deleted origin. Neither column includes it.
#guard generate 183 == [(183, 259200), (109, 129600), (256, 129600), (168, 129600), (195, -129600)]
#guard generate 186 == [(186, 259200), (115, 129600), (262, 129600), (174, -129600), (201, 129600)]

-- The capacity bound is attained.
#guard (generate 93).length == 19
#guard ((List.finRange 372).map fun j => (generate j).length).sum == 4164
