import Max.Hypotheses.PolyMax.Resolution.HeightApolloniusCross
import Max.Hypotheses.PolyMax.Discriminant.Matrix

/-! # Polynomial equations in spatial coordinates

The equivalence uses the physical Euclidean coordinates. Only the
ambient pair of zero conditions is imposed here.
-/
namespace Max.Hypotheses.PolyMax.Diagonal.JointPolynomial

open Resolution.HeightApolloniusJet MvPolynomial Set

set_option autoImplicit false
noncomputable section

def vec : Point ≃L[ℝ] Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

def locus (P Q : Poly) := {x : Space | eval (vec.symm x) P = 0 ∧ eval (vec.symm x) Q = 0}

end
end Max.Hypotheses.PolyMax.Diagonal.JointPolynomial
