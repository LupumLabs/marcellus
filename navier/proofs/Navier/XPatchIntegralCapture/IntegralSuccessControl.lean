import Navier.XPatchCallerAssemblyCapture.IntegralSuccess

open Aeneas Aeneas.Std
open NavierXPatchIntegralCapture.cartesian.stokes3.stress.patch (TurnSpan3)
open Navier.XPatchIntegralCapture

-- A half-turn over seven cells skips phase evaluation for the second mode.
example :
    let span : TurnSpan3 := ⟨1#u32, 2#u32⟩
    let modes := IntegralControl.band 7#usize
    modes + IntegralPrefix.phaseModes span modes = 5 ∧ 2 * IntegralPrefix.phaseModes span modes = 4 := by
  decide
