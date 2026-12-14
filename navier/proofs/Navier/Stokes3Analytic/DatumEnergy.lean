import Navier.Stokes3Analytic.SchurSparse
import Navier.Stokes3Analytic.DatumRecord

/-! The datum `U` coercivity certificate (`tests/stokes3/terminal_energy.rs`: cutoff `12`,
`alpha = 7/20`, `H* = 5`, `d = 47/10`, the binary64 producer witnesses with cushion `1/128`)
replayed in the kernel by `verifySparse` of `SchurSparse.lean`.

The record is `datumData` of `DatumRecord.lean`, which pins its SHA256.

The rows are the translated sine rows `v sin(kappa x)`, phases removed, sorted by `l`:
`datum_coercive` is about `sineRows` in that frame and order. Its identification with the phased
centre is translation invariance of the energy form, not proved here; the order does not change
the field. -/

namespace Navier.Stokes3Analytic.SchurSparse.Datum

open Bilinear Lattice Energy EnergyBasis SchurReplay SchurSparse

set_option maxHeartbeats 0
set_option maxRecDepth 4096

/-- The gates: scalars, representatives, rows, roots, completeness, low representatives and the
classified candidates. -/
theorem datum_gates : datumData.gatesOk = true := by decide +kernel

/-- Every cosine row of the residual is dominated. -/
theorem datum_cosine : datumData.sectorOk .cosine = true := by decide +kernel

/-- Every sine row of the residual is dominated. -/
theorem datum_sine : datumData.sectorOk .sine = true := by decide +kernel

/-- The native cosine check agrees: the kernel decision through `sectorOk_eq_fast`. -/
theorem datum_cosine_fast : datumData.sectorOkFast .cosine = true := by
  rw [← SparseData.sectorOk_eq_fast]; exact datum_cosine

/-- The native sine check agrees. -/
theorem datum_sine_fast : datumData.sectorOkFast .sine = true := by
  rw [← SparseData.sectorOk_eq_fast]; exact datum_sine

/-- The native gates agree. -/
theorem datum_gates_fast : datumData.gatesOkFast = true := by
  rw [← SparseData.gatesOk_eq_fast]; exact datum_gates

/-- The junction of the three kernel decisions. -/
theorem datum_verified : verifySparse datumData = true := by
  rw [verifySparse, datum_gates, datum_cosine, datum_sine]
  rfl

/-- The energy form of the translated datum `U` at `nu = 1/20` is coercive at `7/20` on the
admissible fields of the fixture lattice: `Q(w) ≥ (7/20) energy w`. -/
theorem datum_coercive : Coercive (1 / 20) fixtureLengths fixtureLattice
    (sineRows datumData.toSchur.l datumData.toSchur.v) (7 / 20) := by
  have h := verifySparse_sound datumData datum_verified
  have hν : ((datumData.ν : ℚ) : ℝ) = 1 / 20 := by norm_num [datumData]
  have hα : ((datumData.α : ℚ) : ℝ) = 7 / 20 := by norm_num [datumData]
  rwa [hν, hα] at h

end Navier.Stokes3Analytic.SchurSparse.Datum

/-- info: 'Navier.Stokes3Analytic.SchurSparse.Datum.datum_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.Datum.datum_gates

/-- info: 'Navier.Stokes3Analytic.SchurSparse.Datum.datum_cosine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.Datum.datum_cosine

/-- info: 'Navier.Stokes3Analytic.SchurSparse.Datum.datum_sine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.Datum.datum_sine

/-- info: 'Navier.Stokes3Analytic.SchurSparse.Datum.datum_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.Datum.datum_verified

/-- info: 'Navier.Stokes3Analytic.SchurSparse.Datum.datum_coercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.Datum.datum_coercive
