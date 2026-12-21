import Navier.Evidence.Federation
import Navier.Evidence.Fourier
import Navier.Evidence.Hall
import Navier.Evidence.Peak
import Navier.Evidence.Shear

/-! Shared premise schemas and checked reductions across the selected inventories. -/

namespace Navier.Evidence

open Lean Elab Command Obligations
open Navier.CyclicTail.Lattice.Relaxation

set_option autoImplicit false

def reviewedCatalogue : MetaM Catalogue :=
  catalogue [⟨`fourier, Fourier.claims, Fourier.definitions⟩, ⟨`peak, Peak.claims, Peak.definitions⟩,
    ⟨`hall, Hall.claims, Hall.definitions⟩,
    ⟨`shear, Shear.claims, Shear.definitions⟩]
    [⟨``shear_metric_strict, `bound, ``shear_metric_strict_of_core⟩]

/--
info: fourier: 25 claims, 11 definitions
peak: 28 claims, 16 definitions
hall: 11 claims, 24 definitions
shear: 60 claims, 86 definitions
coarseGrid: 9 claims, 9 occurrences across 2 collections
strictContraction: 19 claims, 19 occurrences across 2 collections
terminalCap: 4 claims, 4 occurrences across 2 collections
Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict_of_core omits Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict.bound
Total: 124 claims, 307 occurrences, 211 labels
-/
#guard_msgs (info, whitespace := lax) in
run_cmd liftTermElabM do
  logInfo (← reviewedCatalogue).summary

end Navier.Evidence
