import Max.Hypotheses.PolyMax.Regular

/-! # Counting with multiplicatively independent distances -/

namespace Max.Hypotheses.PolyMax

open Electrostatics

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {x : Space} {S : Set ℝ}

def distanceMonomial (p : ι → Space) (a : ι → ℕ) (x : Space) : ℝ :=
  ∏ i, dist x (p i) ^ a i

/-- No two different distance monomials have a ratio in the prescribed set.
At an equilibrium all distances are strictly positive. -/
def DistanceIndependent (S : Set ℝ) (p : ι → Space) (x : Space) : Prop :=
  ∀ a b : ι → ℕ, ∀ c ∈ S, distanceMonomial p a x = c * distanceMonomial p b x → a = b

theorem DistanceIndependent.injective (h : DistanceIndependent S p x) (one : 1 ∈ S) :
    Function.Injective (fun i => dist x (p i)) := by
  classical
  let e (i j : ι) : ℕ := if j = i then 1 else 0
  have val (i : ι) : distanceMonomial p (e i) x = dist x (p i) := by
    simp [distanceMonomial, e, Finset.prod_ite_eq']
  intro i j eq
  have hh := congrFun (h (e i) (e j) 1 one (by rw [val, val, one_mul]; exact eq)) i
  by_contra ne
  simp [e,ne] at hh

/-- Test configurations with all roots regular and, for at least three
sites, independent distances at every root. Two sites can force a fixed ratio. -/
def IndependentBound (S : Set ℝ) (B : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (p : Fin n → Space) (q : Fin n → ℝ),
    Function.Injective p → (∀ i, q i ≠ 0) →
    (∀ x, Equilibrium p q x → Nondegenerate p q x ∧ (3 ≤ n → DistanceIndependent S p x)) →
    ∀ T : Finset Space, (∀ x ∈ T, Equilibrium p q x) → T.card ≤ B n

end
end Max.Hypotheses.PolyMax
