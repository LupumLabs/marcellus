import Navier.Analysis.ShearColumnExteriorFlow

/-!
# First vertical sector for both quadratures and drift

The second harmonic has sine and cosine amplitudes b and c.
The constant vertical speed d enters both the transport and the source.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

open Set Complex

set_option autoImplicit false
noncomputable section

def advection (a b c d s : ℝ) (f : ℤ → ℂ) (j : ℤ) :=
  I * ((-↑(a * Real.exp (-s))) * (f (j-1) + f (j+1)) +
    (-I * ↑(b * Real.exp (-4*s))) * (f (j-2) - f (j+2)) +
    ↑(c * Real.exp (-4*s)) * (f (j-2) + f (j+2)) + ↑d * f j)

/-- Velocity coefficient before multiplication by the base gradient. -/
def forcing (a b c d s : ℝ) (j : ℤ) : ℂ :=
  (-↑(a * Real.exp (-s))) * ((if j = 1 then 1 else 0) + (if j = -1 then 1 else 0)) +
    (-I * ↑(b * Real.exp (-4*s))) * ((if j = 2 then 1 else 0) - (if j = -2 then 1 else 0)) +
    ↑(c * Real.exp (-4*s)) * ((if j = 2 then 1 else 0) + (if j = -2 then 1 else 0)) +
    ↑d * (if j = 0 then 1 else 0)

structure Evolution (a b c d T : ℝ) (f : ℝ → Sector) : Prop where
  state : ContinuousOn f (Icc 0 T)
  row : ∀ s ∈ Ioo 0 T, ∃ w : Sector, HasDerivAt f w s ∧
    ∀ j : ℤ, w j = -((j : ℂ)^2 + 1) * f s j - advection a b c d s (f s) j -
      6 * forcing a b c d s j

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased
