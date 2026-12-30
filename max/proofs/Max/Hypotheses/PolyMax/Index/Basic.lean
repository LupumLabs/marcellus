import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.Electrostatics.CoulombDerivative

/-! # Orientations and the minority bound

Only full finite enumerations occur in the bound. The reduction from
arbitrary isolated equilibria is in `Index.Reduction`.
-/

namespace Max.Hypotheses.PolyMax.Index

open Electrostatics

set_option autoImplicit false
noncomputable section

/-- The difference of the indicators for positive and negative determinant. -/
def orientation (d : ℝ) : ℝ := (if 0 < d then 1 else 0) - (if d < 0 then 1 else 0)

variable {n : ℕ}

/-- The smaller of the two classes, with signs taken on the spatial
field derivatives. Equal classes give their common cardinality. -/
def minorityCount (p : Fin n → Space) (q : Fin n → ℝ) (s : Finset Space) : ℕ :=
  min (s.filter fun x => 0 < (fderiv ℝ (field p q) x).det).card
    (s.filter fun x => (fderiv ℝ (field p q) x).det < 0).card

/-- A bound on the smaller orientation class for full finite enumerations
of regular configurations with nonzero dipole. -/
def MinorityBound (B : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (p : Fin n → Space) (q : Fin n → ℝ),
    Function.Injective p → (∀ i, q i ≠ 0) → (∑ i, q i • p i) ≠ 0 →
    ∀ s : Finset Space, (∀ x, x ∈ s ↔ Equilibrium p q x) →
      (∀ x ∈ s, Nondegenerate p q x) → minorityCount p q s ≤ B n

end
end Max.Hypotheses.PolyMax.Index
