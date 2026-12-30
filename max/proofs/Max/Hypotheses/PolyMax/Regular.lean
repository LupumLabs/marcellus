import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.Electrostatics.CoulombDerivative

/-! # Regular counting and one-site regularization

This statement module needs only the physical field and its derivative.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics

set_option autoImplicit false

/-- Count only regular roots. Other zeros need not be regular. -/
def RegularBound (B : ℕ → ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    (p : I → Space) (q : I → ℝ) (x : J → Space),
    Function.Injective p → (∀ i, q i ≠ 0) → Function.Injective x →
    (∀ j, Nondegenerate p q (x j)) → Fintype.card J ≤ B (Fintype.card I)

def RegularPolynomialMaxwell : Prop := ∃ C d : ℕ, RegularBound (fun n => C * n ^ d)

/-- The counting consequence of the one-site splitting argument.
The injection need not match each old root to a nearby new root. -/
def OneSiteRegularization : Prop :=
  ∀ {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ), Function.Injective p →
    (∀ i, q i ≠ 0) → ∀ (j : Fin n) (δ : ℝ), 0 < δ →
    ∃ p' : Fin n → Space, Function.Injective p' ∧ dist (p' j) (p j) < δ ∧
      (∀ i, i ≠ j → p' i = p i) ∧
      ∃ y : isolatedLocus p q → Space, Function.Injective y ∧ ∀ a, Nondegenerate p' q (y a)

end Max.Hypotheses.PolyMax
