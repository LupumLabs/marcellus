import Navier.HangingFaceFlux.WordLattice.Split
import Navier.HangingFaceFlux.WordLattice.Model
import Navier.HangingFaceFlux.WordLattice.Admission
import Navier.HangingFaceFlux.WordLattice.Optimum
import Navier.HangingFaceFlux.WordLattice.Budget
import Navier.HangingFaceFlux.WordLattice.Drift
import Navier.HangingFaceFlux.WordLattice.Controls
import Navier.HangingFaceFlux.WordLattice.GuardLast
import Navier.HangingFaceFlux.WordLattice.Threshold

/-! Plain `ℤ` and `ℚ` models of the RT₀ patch verifier and of the episode amounts,
for the descent of the exact rational repair laws to the word lattice, and `ℕ` models of the
guard decision. The models are not bound to the captured kernels. Modules: `Split` (W1, W2),
`Model`, `Admission` (W3), `Optimum` (W4), `Budget` (W5), `Drift` (W6), `Controls` (witnesses),
`GuardLast` (W8), `Threshold` (W9). Ledger: `WordLattice/README.adoc`. -/
