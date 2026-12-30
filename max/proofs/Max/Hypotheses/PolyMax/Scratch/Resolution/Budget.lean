import Max.Hypotheses.PolyMax.Scratch.Resolution.Component
import Max.Hypotheses.PolyMax.Scratch.Resolution.Rank
import Max.Hypotheses.PolyMax.Scratch.Resolution.Strahler

/-! # Root counts from the branching of physical components

A terminal separation hypothesis and a bound on the weighted rank of
the actual component forest suffice. No separate arity estimate occurs
in the weighted theorem. The unweighted variant uses a uniform arity
bound and gives a binomial sum. Both estimates allow a prescribed
superset U of the roots, including the whole approximate core model.

The remaining geometric issue is control of rank as the number of
sites grows. Neither separation nor a small rank is assumed for a
fixed array outside the hypotheses of the individual theorems.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.Budget

open Electrostatics Component Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ} (active : ∃ i, q i ≠ 0)
variable (U : Set Space) (J : ℕ)

/-- Every retained child is a node at the next level. -/
theorem closed : Strahler.Closed (nodes p active U) (children p active U) :=
  fun _ _ _ _ h => ((edge p active U).mp h).1

/-- Maximum of the downstream ranks over the initial components. -/
def height (fee : ℕ → ℕ) :=
  (nodes p active U 0).sup (Tree.rank fee (children p active U) J 0)

/-- Weighted rank using the full depth to fix the base at every level. -/
def balance := height p active U J (Nat.clog (J+2))

/-- Occupied rank keeps only the components containing physical roots. -/
def occupied := balance p active {x | Equilibrium p q x} J

/-- Number of terminal nodes, before invoking separation of roots. -/
theorem leaves : (nodes p active U J).card ≤
    (nodes p active U 0).card * ((J+1)^2)^balance p active U J :=
  Rank.forest (covers p active U) J fun _ h => Finset.le_sup
    (f := Tree.rank (Nat.clog (J+2)) (children p active U) J 0) h

/-- Absolute constant, arbitrary fanout, and an arbitrary number of precision doublings. -/
theorem weighted :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ}
      (active : ∃ i, q i ≠ 0) (U : Set Space) (J : ℕ), {x | Equilibrium p q x} ⊆ U →
      InjOn (connectedComponentIn (smallField p q (tau J))) {x | Equilibrium p q x} →
      {x | Equilibrium p q x}.encard ≤ ↑(C*n * ((J+1)^2)^balance p active U J : ℕ) := by
  obtain ⟨C,count⟩ := initial
  refine ⟨C,?_⟩
  intro n _ p q active U J hx sep
  exact (terminal p active U hx sep).trans (ENat.coe_le_coe.mpr
    ((leaves p active U J).trans (Nat.mul_le_mul_right _ (count p active U))))

/-- With bounded arity, only the nonpreferred children need to be charged. -/
theorem binomial :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ}
      (active : ∃ i, q i ≠ 0) (U : Set Space) (J k : ℕ), {x | Equilibrium p q x} ⊆ U →
      InjOn (connectedComponentIn (smallField p q (tau J))) {x | Equilibrium p q x} →
      Strahler.Arity (nodes p active U) (children p active U) J k →
      {x | Equilibrium p q x}.encard ≤
        ↑(C*n * Strahler.volume k J (height p active U J Strahler.fee) : ℕ) := by
  obtain ⟨C,count⟩ := initial
  refine ⟨C,?_⟩
  intro n _ p q active U J k hx sep cap
  have pop := Strahler.forest (covers p active U) (closed p active U) cap
    (r := height p active U J Strahler.fee)
    (fun _ h => Finset.le_sup (f := Tree.rank Strahler.fee (children p active U) J 0) h)
  exact (terminal p active U hx sep).trans
    (ENat.coe_le_coe.mpr (pop.trans (Nat.mul_le_mul_right _ (count p active U))))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.Budget
