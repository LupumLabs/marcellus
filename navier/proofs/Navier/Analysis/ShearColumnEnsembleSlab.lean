import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# A constant direction for a two-point moment path

The sine coefficients are s and r. The signed cosine coefficients are
±A(c,d) and the two vertical velocities are ±b. Only the first moments
and total scalar energy are evolved. These equations do not prescribe
a physical trajectory for either atom.
-/

namespace Navier.Shear.Nonlinear.Column.Ensemble

open Set

set_option autoImplicit false
noncomputable section

structure Slab (s r A : ℝ → ℝ) (b c d l u : ℝ) : Prop where
  unit : c ^ 2 + d ^ 2 = 1
  continuous : ContinuousOn s (Icc l u) ∧ ContinuousOn r (Icc l u) ∧ ContinuousOn A (Icc l u)
  rates : ∀ t ∈ Ioo l u, HasDerivAt s (-s t + 6 + b * A t * c) t ∧
    HasDerivAt r (-2 * r t + b * A t * d) t ∧
    HasDerivAt A (-(c ^ 2 + 2 * d ^ 2) * A t - b * (c * s t + d * r t)) t

end
end Navier.Shear.Nonlinear.Column.Ensemble
