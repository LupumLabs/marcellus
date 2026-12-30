import Max.Hypotheses.PolyMax.Energy.Basic
import Max.Hypotheses.PolyMax.Index.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Signed fiber and volume questions

This module needs no counting theorem. Both bounds imply the same
isolated count after adding the site count. See `Energy.Reduction`.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics MeasureTheory

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- Use on a finite fiber. The balance theorem proves finiteness. -/
def signedFiber (p : Fin n → Space) (q : Fin n → ℝ) (a : Space) : ℝ :=
  ∑ᶠ x ∈ fiber p q a, Index.orientation (fderiv ℝ (level p q) x).det

/-- A single signed fiber bound. Its input contains no zero enumeration
and no lower bound on the determinant or on site separation. -/
def FiberBound (B : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (p : Fin n → Space) (q : Fin n → ℝ),
    Function.Injective p → (∀ i, q i ≠ 0) → (∑ i, q i • p i) ≠ 0 →
    (∀ x, Equilibrium p q x → Nondegenerate p q x) →
    ∃ a : Space, a ≠ 0 ∧ RegularLevel p q a ∧ (fiber p q a).Finite ∧
      signedFiber p q a ≤ B n

/-- The logarithmic gradient in bounded target coordinates. -/
def angles (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Space :=
  WithLp.toLp 2 (fun i => Real.arctan (level p q x i))

/-- The signed volume of bounded level coordinates. No level choice,
fiber enumeration or point separation appears in the bound. -/
def AreaBound (B : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (p : Fin n → Space) (q : Fin n → ℝ),
    Function.Injective p → (∀ i, q i ≠ 0) → (∑ i, q i • p i) ≠ 0 →
    (∀ x, Equilibrium p q x → Nondegenerate p q x) →
    (∫ x in {x | domain p q x}, (fderiv ℝ (angles p q) x).det) ≤ Real.pi ^ 3 * B n

end
end Max.Hypotheses.PolyMax.Energy
