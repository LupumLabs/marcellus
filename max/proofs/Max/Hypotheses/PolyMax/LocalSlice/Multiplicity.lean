import Max.Hypotheses.PolyMax.LocalSlice.Multiplicity.Weighted
import Max.Hypotheses.PolyMax.Squarefree

/-! # Parallel slices weighted by the squared Coulomb field orders

In one ball around a center of field order `k`, the sum of the squared
field orders of equilibria on any parallel slice is at most `k²`.
The proof uses arbitrarily fine triangular grids and linear moment tests.
The order here is the order of the full spatial field. No analytic
intersection multiplicity is assumed or defined.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics LocalSlice Finset

set_option autoImplicit false

universe a

/-- A finite nonempty family of centers admits a common radius and common
plane orientation for the weighted estimate. -/
theorem coulomb_weighted_slices {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → Space}
    (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0) (hx : ∀ i, Equilibrium p q (x i)) :
    ∃ (v w : Space) (δ : ℝ), LinearIndependent ℝ ![v, w] ∧ 0 < δ ∧
      ∀ i, ∃ H k, k < n ∧ Principal (field p q) (x i) H k ∧
        WeightedBound.{a} (field p q) (x i) v w δ k := by
  obtain ⟨v, w, ind, family⟩ := coulomb_transverse hp hq hx
  choose H k P lt h pot plane _ using family
  choose d hd count using fun i => weighted_bound.{a} (h i) (analyticAt_field (hx i).1 q)
    (pot i) (plane i)
  obtain ⟨j, _, small⟩ := exists_min_image univ d univ_nonempty
  exact ⟨v, w, d j, ind, hd j, fun i => ⟨H i, k i, lt i, h i,
    WeightedBound.mono (count i) (small i (mem_univ i))⟩⟩

/-- At an arbitrary Coulomb equilibrium, choose one ball and a direction of
slices. Every finite sample of distinct equilibria on any one slice has
total squared order bounded by the square of the center order, itself at
most `(n-1)²`. This includes nonisolated spatial equilibria. -/
theorem coulomb_local_weighted_bound {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {x : Space} (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0) (hx : Equilibrium p q x) :
    ∃ (v w : Space) (δ : ℝ) (H : Space → Space) (k : ℕ),
      LinearIndependent ℝ ![v, w] ∧ 0 < δ ∧ Principal (field p q) x H k ∧ k < n ∧
      ∀ {ι : Type a} [Fintype ι] (y : ι → Space) (c : Space),
        Function.Injective y → (∀ i, y i ∈ Metric.ball x δ) →
        (∀ i, y i - c ∈ Submodule.span ℝ {v, w}) → (∀ i, Equilibrium p q (y i)) →
        ∃ (G : ι → Space → Space) (j : ι → ℕ),
          (∀ i, Principal (field p q) (y i) (G i) (j i)) ∧
          (∑ i, j i ^ 2) ≤ k ^ 2 ∧ k ^ 2 ≤ (n - 1) ^ 2 := by
  obtain ⟨v, w, δ, ind, pos, family⟩ :=
    coulomb_weighted_slices.{a} (x := fun _ : Unit => x) hp hq (fun _ => hx)
  obtain ⟨H, k, lt, h, bound⟩ := family ()
  refine ⟨v, w, δ, H, k, ind, pos, h, lt, ?_⟩
  intro ι _ y c inj near parallel eq
  choose G j _ principal using fun i => exists_coulomb_principal hp hq (eq i)
  exact ⟨G, j, principal, bound.principal inj near parallel (fun i => ⟨_, principal i⟩),
    Nat.pow_le_pow_left (by omega) _⟩

end Max.Hypotheses.PolyMax
