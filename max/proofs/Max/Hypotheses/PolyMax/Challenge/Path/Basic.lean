import Max.Hypotheses.PolyMax.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Parameter space for varying a Maxwell configuration -/

namespace Max.Hypotheses.PolyMax.Challenge.Path

set_option autoImplicit false

abbrev P (n : ℕ) := (Fin n → Space) × (Fin n → ℝ)

/-- Maximal affine rank works on both sides of the four-site threshold.
The path is allowed to pass through singular equilibria. -/
structure Good {n : ℕ} (z : P n) : Prop where
  injective : Function.Injective z.1
  active : ∀ i, z.2 i ≠ 0
  mass : ∑ i, z.2 i ≠ 0
  span : affineSpan ℝ (Set.range z.1) = ⊤ ∨ AffineIndependent ℝ z.1

end Max.Hypotheses.PolyMax.Challenge.Path
