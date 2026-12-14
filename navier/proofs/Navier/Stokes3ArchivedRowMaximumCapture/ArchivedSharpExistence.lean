import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedExistence
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPrices

/-! The two verified archived cap records close the terminal-radius theorem. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation Navier.Stokes3Analytic.Reference
open Lattice FinitePath ArchivedCorrection

/-- The same nonlinear mild solution has the checked radius at the exact archived endpoint. -/
theorem exists_with_verified_terminal_radius :
    ∃ u, Solution u ∧ normRho 0 fixtureLengths (u (1 / 16) - endpoint) ≤ 145 / 10 ^ 6 :=
  exists_with_terminal_radius ArchivedResidual.first_caps_verified ArchivedResidual.second_caps_verified

end NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence.exists_with_verified_terminal_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence.exists_with_verified_terminal_radius
