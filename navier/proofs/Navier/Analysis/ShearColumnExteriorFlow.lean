import Navier.Analysis.ShearColumnGalerkinBox
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The full first vertical Fourier sector

The scalar disturbance is real. Its vertical frequency +1 determines
the frequency -1, and the other sectors cannot reach the observation.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll

open Pair Set Complex
open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

abbrev Sector := lp (fun _ : ℤ => ℂ) 2

def advection (a b s : ℝ) (f : ℤ → ℂ) (j : ℤ) :=
  I * ((-↑(a * Real.exp (-s))) * (f (j-1) + f (j+1)) +
    (-I * ↑(b * Real.exp (-4*s))) * (f (j-2) - f (j+2)))

structure Evolution (a b T : ℝ) (f : ℝ → Sector) : Prop where
  state : ContinuousOn f (Icc 0 T)
  row : ∀ s ∈ Ioo 0 T, ∃ w : Sector, HasDerivAt f w s ∧
    ∀ j : ℤ, w j = -((j : ℂ)^2 + 1) * f s j - advection a b s (f s) j -
      6 * (velocity a b s).z (j,0)

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll
