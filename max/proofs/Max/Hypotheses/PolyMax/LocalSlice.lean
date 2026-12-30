import Max.Hypotheses.PolyMax.LocalSlice.Distinct
import Max.Hypotheses.PolyMax.Squarefree

/-! # A local count on all nearby parallel slices

Select any finite nonempty family of Coulomb equilibria. One direction of
parallel planes and one positive radius work at all the selected centers.
At a center of order `k`, every such plane meets the ball in at most `k²`
equilibria. Even critical points of the planar restriction satisfy the bound.

The radius is local to the configuration and the chosen centers. Counting
across different parallel planes is a separate problem.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics LocalSlice Finset

set_option autoImplicit false

/-- The local parallel-slice bound, with the actual order at each center. -/
theorem coulomb_slices {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → Space}
    (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0) (hx : ∀ i, Equilibrium p q (x i)) :
    ∃ (v w : Space) (δ : ℝ), LinearIndependent ℝ ![v, w] ∧ 0 < δ ∧
      ∀ i, ∃ H k, k < n ∧ Principal (field p q) (x i) H k ∧ ∀ c : Space,
        (critical (field p q) (x i) v w δ c).encard ≤ ↑(k ^ 2 : ℕ) := by
  obtain ⟨v, w, ind, family⟩ := coulomb_transverse hp hq hx
  choose H k P lt h pot plane _ using family
  choose d hd count using fun i => projected_bound (h i) (analyticAt_field (hx i).1 q)
    (pot i) (plane i)
  obtain ⟨j, _, small⟩ := exists_min_image univ d univ_nonempty
  refine ⟨v, w, d j, ind, hd j, fun i => ⟨H i, k i, lt i, h i, fun c => ?_⟩⟩
  refine (Set.encard_mono ?_).trans (count i c)
  exact fun _ hy => ⟨Metric.ball_subset_ball (small i (mem_univ i)) hy.1, hy.2⟩

/-- A single equilibrium, possibly nonisolated, admits one ball and one
direction of parallel planes with a bound depending only on the site count. -/
theorem coulomb_local_slice_bound {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {x : Space} (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0) (hx : Equilibrium p q x) :
    ∃ (v w : Space) (δ : ℝ), LinearIndependent ℝ ![v, w] ∧ 0 < δ ∧ ∀ c : Space,
      {y | y ∈ Metric.ball x δ ∧ y - c ∈ Submodule.span ℝ {v, w} ∧ Equilibrium p q y}.encard ≤
        ↑((n - 1) ^ 2 : ℕ) := by
  obtain ⟨v, w, δ, ind, pos, family⟩ := coulomb_slices (x := fun _ : Unit => x) hp hq (fun _ => hx)
  obtain ⟨H, k, lt, _, bound⟩ := family ()
  refine ⟨v, w, δ, ind, pos, fun c => ?_⟩
  have le : k ^ 2 ≤ (n - 1) ^ 2 := Nat.pow_le_pow_left (by omega) _
  refine (Set.encard_mono ?_).trans ((bound c).trans (by exact_mod_cast le))
  rintro y ⟨near, mem, eq⟩
  exact ⟨near, mem, by rw [eq.2, inner_zero_left], by rw [eq.2, inner_zero_left]⟩

end Max.Hypotheses.PolyMax
