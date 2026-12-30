import Max.Hypotheses.PolyMax.Energy.Basic
import Max.Hypotheses.PolyMax.Splitting.Coulomb
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The two scalar potentials for the tilt

The weighted energy is defined even at a physical equilibrium. Its
logarithmic version makes sense on the punctured domain of the level map.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

private theorem pair (away : ∀ i, x ≠ p i) (v : Space) :
    ⟪field p q x, jacobian p q x v⟫ = ⟪jacobian p q x (field p q x), v⟫ := by
  rw [← fderiv_field away]
  exact (symmetric_fderiv_field away q _ _).symm

theorem tilted_gradient (q : Fin n → ℝ) (a : Space) (away : ∀ i, x ≠ p i) :
    HasGradientAt (fun y => Real.exp (2 * ⟪a,y⟫) * ((1/2 : ℝ) * ‖field p q y‖ ^ 2))
      (Real.exp (2 * ⟪a,x⟫) • tilted p q a x) x := by
  have h : HasFDerivAt (fun y => ⟪a,y⟫) (innerSL ℝ a) x := (innerSL ℝ a).hasFDerivAt
  have hf := (hasStrictFDerivAt_field (q := q) away).hasFDerivAt
  have d := (h.const_mul 2).exp.mul (hf.norm_sq.const_mul (1/2))
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert d using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp [tilted, pair away, two_smul]
  ring

theorem level_gradient (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0) :
    HasGradientAt (fun y => -Real.log ‖field p q y‖) (level p q x) x := by
  have hf := (hasStrictFDerivAt_field (q := q) away).hasFDerivAt
  have d := (hf.norm_sq.log (pow_ne_zero _ (norm_ne_zero_iff.mpr nz))).const_mul (-1/2)
  have f : (fun y => -Real.log ‖field p q y‖) =
      (fun y => (-1/2 : ℝ) * Real.log (‖field p q y‖ ^ 2)) := by
    funext y
    rw [Real.log_pow]
    push_cast
    ring
  rw [f]
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert d using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp [level, pair away, two_smul]
  ring

end
end Max.Hypotheses.PolyMax.Energy
