import Navier.Stokes3Analytic.SchurSparse
import Navier.Stokes3Analytic.CentreRecord

/-! The steady-centre coercivity certificate (`candidate_N24_rational_sines`, 499
sine rows; cutoff `12`, `alpha = 7/20`, `H* = 5`, `d = 47/10`, the binary64 producer witnesses)
replayed in the kernel by `verifySparse` of `SchurSparse.lean`.

The record is `centreData` of `CentreRecord.lean`, which pins its SHA256.

The rows are the translated sine rows `v sin(kappa x)`, phases removed, sorted by `l`:
`centre_coercive_of` is about `sineRows` in that frame and order. Its identification with the
phased centre is translation invariance of the energy form, not proved here; the order does not
change the field.

Status. `centre_gates` is decided in the kernel (about 110 s, 26 GB). The two sector decisions
are not kernel checked: the kernel's cosine run was stopped after 36 CPU minutes at 90 GB.
`centre_coercive_of` takes `centreData.sectorOk .cosine = true` and `.sine = true` as hypotheses;
`centre_coercive_of_fast` takes the same decisions of the native checker,
`centreData.sectorOkFast .cosine = true` and `.sine = true`, equal by `sectorOk_eq_fast`. Those
two hypotheses are discharged by the recorded execution of the compiled checker `schurcheck`
(`manifests/centre-energy.json`, both `true`, about 8 s and 118 MB each). The sector checks
use the same pattern as the compiled defect check for `h_defect`.
The trusted base of these two hypotheses adds the pinned Lean compiler, the C compiler and the
runtime to the kernel; no axiom or `native_decide` closes them. The kernel route stays preferred
wherever it fits, as for the datum. -/

namespace Navier.Stokes3Analytic.SchurSparse.Centre

open Bilinear Lattice Energy EnergyBasis SchurReplay SchurSparse

set_option maxHeartbeats 0
set_option maxRecDepth 4096

/-- The gates: scalars, representatives, rows, roots, completeness, low representatives and the
classified candidates. -/
theorem centre_gates : centreData.gatesOk = true := by decide +kernel

/-- Coercivity of the translated centre at `nu = 1/20` and `7/20` from the two sector decisions,
which this file does not run (see the module docstring). -/
theorem centre_coercive_of (hc : centreData.sectorOk .cosine = true)
    (hs : centreData.sectorOk .sine = true) : Coercive (1 / 20) fixtureLengths fixtureLattice
    (sineRows centreData.toSchur.l centreData.toSchur.v) (7 / 20) := by
  have h := verifySparse_sound centreData (by rw [verifySparse, centre_gates, hc, hs]; rfl)
  have hν : ((centreData.ν : ℚ) : ℝ) = 1 / 20 := by norm_num [centreData]
  have hα : ((centreData.α : ℚ) : ℝ) = 7 / 20 := by norm_num [centreData]
  rwa [hν, hα] at h

/-- `centre_coercive_of` with the hypotheses of the native checker (`sectorOk_eq_fast`). -/
theorem centre_coercive_of_fast (hc : centreData.sectorOkFast .cosine = true)
    (hs : centreData.sectorOkFast .sine = true) : Coercive (1 / 20) fixtureLengths fixtureLattice
    (sineRows centreData.toSchur.l centreData.toSchur.v) (7 / 20) :=
  centre_coercive_of ((centreData.sectorOk_eq_fast _).trans hc)
    ((centreData.sectorOk_eq_fast _).trans hs)

end Navier.Stokes3Analytic.SchurSparse.Centre

/-- info: 'Navier.Stokes3Analytic.SchurSparse.Centre.centre_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.Centre.centre_gates

/-- info: 'Navier.Stokes3Analytic.SchurSparse.Centre.centre_coercive_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.Centre.centre_coercive_of

/-- info: 'Navier.Stokes3Analytic.SchurSparse.Centre.centre_coercive_of_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.Centre.centre_coercive_of_fast
