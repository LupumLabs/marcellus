import Navier.Stokes3Analytic.TubeVerdict

/-! The admission check of the record's rows, without Mathlib.

`rowOk l`: `l ∈ Λ_K` (`inK`, `7 ∣ adj K l`) and `|kappa_l| ≤ 32`, decided as
`piHi^2 |n(l)|^2 ≤ (15 · 32)^2` from `kappa = (pi/15) n` and `pi < piHi`. `rowsOk R`: every row
of `R`. `FixtureDatum.lean` proves that it gives the support of the curve on `Λ_K` and the
frequency bound `N_v = 32` of the rows. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open SchurReplay (piHi)

/-- Row `l` lies in `Λ_K` and has `|kappa_l| ≤ 32`. -/
def rowOk (l : Z3) : Bool := inK l && decide (piHi ^ 2 * (nn l : Rat) ≤ 230400)

/-- Every row of the record passes `rowOk`. -/
def rowsOk (R : BRecord) : Bool := (List.range R.R).all fun r => rowOk (R.row r)

end Navier.Stokes3Analytic.BernsteinDefect

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.rowsOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.rowsOk

#guard Navier.Stokes3Analytic.BernsteinDefect.rowOk (3, -13, 11)
#guard !Navier.Stokes3Analytic.BernsteinDefect.rowOk (1, 0, 0)
#guard !Navier.Stokes3Analytic.BernsteinDefect.rowOk (7, 14, 0)
