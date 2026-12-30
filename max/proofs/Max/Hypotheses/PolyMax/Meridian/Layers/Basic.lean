import Max.Hypotheses.PolyMax.Meridian.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Complex coordinates and signed moments in the meridian

The axial coordinate is the real part. The axial coefficients include
the sign of the displacement and the sign from expanding at a finite
center. At infinity the coefficients are ordinary moments.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Layers

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

def forceC (a q : Fin n → ℝ) (z : ℂ) : ℂ :=
  Complex.mk (force a q (z.re,z.im)).1 (force a q (z.re,z.im)).2

def axialMoment (a q : Fin n → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  ∑ i, q i * ((x - a i) / |x - a i| ^ 3) * (-(x - a i)⁻¹) ^ k

def moment (a q : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i, q i * (a i) ^ k

end
end Max.Hypotheses.PolyMax.Meridian.Layers
