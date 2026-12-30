import Max.Hypotheses.Electrostatics.Coulomb
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Polynomial Maxwell in three dimensions

Test the bound on finite subsets so an infinite locus cannot satisfy it
by the convention for the natural cardinality of an infinite set.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Isolation is relative to all equilibria, including nonisolated ones. -/
def isolatedLocus {ι : Type*} [Fintype ι] (p : ι → Space) (q : ι → ℝ) : Set Space :=
  {x | Equilibrium p q x ∧ ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x}

/-- Test any site-count bound on finite sets of isolated roots. -/
def IsolatedBound (B : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (p : Fin n → Space) (q : Fin n → ℝ),
    Function.Injective p → (∀ i, q i ≠ 0) →
    ∀ S : Finset Space, (↑S : Set Space) ⊆ isolatedLocus p q → S.card ≤ B n

/-- The open signed problem. The constants must work for all site counts,
positions and nonzero strengths. -/
def PolynomialMaxwell : Prop :=
  ∃ C d : ℕ, IsolatedBound (fun n => C * n ^ d)

end
end Max.Hypotheses.PolyMax
