import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.Electrostatics.CoulombDerivative

/-! # Tilting the squared field norm

Away from the sites this vector field is the gradient of
exp(2⟪a,x⟫) ‖F(x)‖² / 2 divided by the positive exponential.
The tilt does not change the derivative at a physical equilibrium.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

def tilted (p : Fin n → Space) (q : Fin n → ℝ) (a x : Space) : Space :=
  jacobian p q x (field p q x) + ‖field p q x‖ ^ 2 • a

theorem tilted_zero (a : Space) (hx : Equilibrium p q x) : tilted p q a x = 0 := by
  simp [tilted, hx.2]

/-- Off the physical locus, vanishing is a single level equation in the tilt. -/
def level (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Space :=
  -(‖field p q x‖ ^ 2)⁻¹ • jacobian p q x (field p q x)

def domain (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Prop :=
  (∀ i, x ≠ p i) ∧ field p q x ≠ 0

/-- A fiber excludes the physical equilibria and the poles. -/
def fiber (p : Fin n → Space) (q : Fin n → ℝ) (a : Space) : Set Space :=
  {x | (∀ i, x ≠ p i) ∧ field p q x ≠ 0 ∧ level p q x = a}

def RegularLevel (p : Fin n → Space) (q : Fin n → ℝ) (a : Space) : Prop :=
  ∀ x ∈ fiber p q a, Function.Bijective (fderiv ℝ (level p q) x)

theorem tilted_eq (a : Space) (nz : field p q x ≠ 0) :
    tilted p q a x = ‖field p q x‖ ^ 2 • (a - level p q x) := by
  rw [tilted, level, neg_smul, sub_neg_eq_add, smul_add,
    smul_inv_smul₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr nz)), add_comm]

theorem tilted_zero_iff {a : Space} (nz : field p q x ≠ 0) :
    tilted p q a x = 0 ↔ level p q x = a := by
  rw [tilted_eq a nz, smul_eq_zero, or_iff_right (pow_ne_zero _ (norm_ne_zero_iff.mpr nz)),
    sub_eq_zero, eq_comm]

end
end Max.Hypotheses.PolyMax.Energy
