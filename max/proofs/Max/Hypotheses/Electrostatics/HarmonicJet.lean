import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Max.Hypotheses.Electrostatics.HarmonicJetSign
import Max.Hypotheses.Electrostatics.HarmonicJetTerm

/-! # Adjacent-plane critical points

The grid consists of nondegenerate critical points of the polynomial.
It excludes the origin. No source realization is assumed here.
-/

namespace Max.Hypotheses.Electrostatics.HarmonicJet

set_option autoImplicit false
noncomputable section

open Complex Matrix

variable {p q : ℕ}

theorem root_critical (hp : 2 ≤ p) (hq : 2 ≤ q) (hadj : p + 1 = q ∨ q + 1 = p)
    (i : Label p q) : fderiv ℝ (potential p q) (root p q i) = 0 := by
  ext v
  rw [fderiv_potential, (root_spec hp hq hadj i).2.1, zero_dotProduct]
  rfl

theorem root_fderiv_bijective (hp : 2 ≤ p) (hq : 2 ≤ q) (hadj : p + 1 = q ∨ q + 1 = p)
    (i : Label p q) : Function.Bijective (fderiv ℝ (grad p q) (root p q i)) := by
  have h : IsUnit (hessian p q (root p q i)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (root_spec hp hq hadj i).2.2)
  have e : ⇑(fderiv ℝ (grad p q) (root p q i)) = (hessian p q (root p q i)).mulVec :=
    funext (fderiv_grad _ _ _)
  rw [e]
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr h, Matrix.mulVec_surjective_iff_isUnit.mpr h⟩

end
end Max.Hypotheses.Electrostatics.HarmonicJet
