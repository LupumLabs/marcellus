import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.Electrostatics.Kelvin
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Data.Set.Card

/-! # Polynomial Maxwell in the potential formulation

Local statement of the polynomial variant in Formal Conjectures,
Arxiv.2607.27197. The Hessian acts on ordered pairs of directions.
No finiteness convention or genericity condition is implicit.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics Set
open scoped Gradient

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

abbrev potential (q : Fin n → ℝ) (a : Fin n → Space) := Kelvin.potential a q

def HasNondegenerateHessianAt (V : Space → ℝ) (x : Space) : Prop :=
  ∀ v ≠ 0, ∃ w, iteratedFDeriv ℝ 2 V x ![v, w] ≠ 0

def equilibria (q : Fin n → ℝ) (a : Fin n → Space) : Set Space :=
  {x | x ∉ range a ∧ ∇ (potential q a) x = 0}

def nondegenerateEquilibria (q : Fin n → ℝ) (a : Fin n → Space) : Set Space :=
  {x ∈ equilibria q a | HasNondegenerateHessianAt (potential q a) x}

/-- Count the whole set when every equilibrium is nondegenerate. -/
def Bound (B : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → Space),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    (equilibria q a).encard ≤ B n

def PolynomialBound : Prop := ∃ C d : ℕ, Bound (fun n => C * n ^ d)

end
end Max.Hypotheses.PolyMax.Challenge
