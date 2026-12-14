import Max.Hypotheses.Electrostatics.KernelJetsCubicLayers

/-! # Invariant quartic and sextic profiles

The variables are squared height `t` and horizontal harmonic `r = Cubic.R u`.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Cubic.Orbit

set_option autoImplicit false
noncomputable section

abbrev Signs := Bool × Bool × Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> norm_num [sign]

def signedSum (P : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  ∑ s : Signs, P (sign s.1 * x + sign s.2.1 * y + sign s.2.2 * z)

/- The second, fourth and sixth moments of the signed sum as polynomials
in the squared arguments. -/
def m₂ (x y z : ℝ) := x + y + z

def m₄ (x y z : ℝ) := m₂ x y z ^ 2 + 4 * (x * y + x * z + y * z)

def m₆ (x y z : ℝ) :=
  m₂ x y z ^ 3 + 12 * m₂ x y z * (x * y + x * z + y * z) + 48 * x * y * z

def Q₄ (x y z : ℝ) := 35 * m₄ x y z - 30 * m₂ x y z + 3

def Q₆ (x y z : ℝ) :=
  (231 * m₆ x y z - 315 * m₄ x y z + 105 * m₂ x y z - 5) / 2

theorem signed_four (x y z : ℝ) :
    signedSum P₄ x y z = Q₄ (x ^ 2) (y ^ 2) (z ^ 2) := by
  simp [signedSum, Signs, Fintype.sum_prod_type, sign, P₄, Q₄, m₄, m₂]
  ring

theorem signed_six (x y z : ℝ) :
    signedSum P₆ x y z = Q₆ (x ^ 2) (y ^ 2) (z ^ 2) := by
  simp [signedSum, Signs, Fintype.sum_prod_type, sign, P₆, Q₆, m₆, m₄, m₂]
  ring

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Cubic.Orbit

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

def symFour (A B t r : ℝ) := A * ((35 * t ^ 2 - 30 * t + 3) / 8) + B * r

def symSix (C D t r : ℝ) :=
  C * ((231 * t ^ 3 - 315 * t ^ 2 + 105 * t - 5) / 16) + D * (11 * t - 1) * r

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
