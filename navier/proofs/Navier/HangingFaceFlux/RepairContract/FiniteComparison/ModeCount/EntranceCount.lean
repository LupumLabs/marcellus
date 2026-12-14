import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Inertia
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Finitely many linear equations cost at most their number in mode count.

On a finite-dimensional space the common kernel of `m` functionals has codimension at most `m`.
So if the base form dominates `c` times the reference form on every vector that satisfies `m`
linear equations, the pair has at most `m` strict modes below `c`. This is the step from
"impose `6 b_y + 4 b_x` entrance equations" to "the count is at most `6 b_y + 4 b_x`". Every
count statement carries `[FiniteDimensional ℝ V]`: on the infinite-dimensional `ℕ →₀ ℝ` the
mode count is zero although the shifted form is negative on a line
(`Controls.modeCount_infinite_dimensional_zero`). -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

noncomputable section

open Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The vectors satisfying every equation of a finite family of functionals. -/
def solutions {ι : Type*} (f : ι → V →ₗ[ℝ] ℝ) : Submodule ℝ V := ⨅ i, LinearMap.ker (f i)

theorem mem_solutions {ι : Type*} {f : ι → V →ₗ[ℝ] ℝ} {x : V} :
    x ∈ solutions f ↔ ∀ i, f i x = 0 := by
  simp [solutions, Submodule.mem_iInf]

/-- On a finite-dimensional space the common kernel of `m` functionals has codimension at most
`m`. -/
theorem finrank_le_finrank_solutions_add [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    (f : ι → V →ₗ[ℝ] ℝ) :
    finrank ℝ V ≤ finrank ℝ (solutions f) + Fintype.card ι := by
  have hker : LinearMap.ker (LinearMap.pi f) = solutions f := LinearMap.ker_pi f
  have hrn := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi f)
  have hrange : finrank ℝ (LinearMap.range (LinearMap.pi f)) ≤ Fintype.card ι := by
    have h := Submodule.finrank_le (LinearMap.range (LinearMap.pi f))
    rwa [Module.finrank_fintype_fun_eq_card] at h
  rw [hker] at hrn
  omega

/-- Entrance count. On a finite-dimensional space, if the base form dominates `c` times the
reference form on every solution of `m` linear equations, there are at most `m` strict modes
below `c`. -/
theorem modeCount_le_card_of_equations [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    {QB QR : QuadraticForm ℝ V} {c : ℝ} (f : ι → V →ₗ[ℝ] ℝ)
    (hgood : ∀ x, (∀ i, f i x = 0) → c * QR x ≤ QB x) :
    modeCount QB QR c ≤ Fintype.card ι := by
  have hJ := modeCount_add_finrank_le (QB := QB) (QR := QR) (c := c) (J := solutions f)
    fun x hx => hgood x (mem_solutions.mp hx)
  have hcodim := finrank_le_finrank_solutions_add f
  omega

/-- Two families of equations cost the sum of their sizes. On a finite-dimensional space, if the
base form dominates `c` times the reference form on the common solutions of `f` and `g`, there
are at most `|ι| + |κ|` strict modes below `c`. The count `6 b_y + 4 b_x` has this shape, one
family per axis. -/
theorem modeCount_le_card_add_card [FiniteDimensional ℝ V] {ι κ : Type*} [Fintype ι]
    [Fintype κ] {QB QR : QuadraticForm ℝ V} {c : ℝ} (f : ι → V →ₗ[ℝ] ℝ) (g : κ → V →ₗ[ℝ] ℝ)
    (hgood : ∀ x, (∀ i, f i x = 0) → (∀ k, g k x = 0) → c * QR x ≤ QB x) :
    modeCount QB QR c ≤ Fintype.card ι + Fintype.card κ := by
  have h := modeCount_le_card_of_equations (QB := QB) (QR := QR) (c := c)
    (Sum.elim f g) fun x hx => hgood x (fun i => hx (Sum.inl i)) fun k => hx (Sum.inr k)
  rwa [Fintype.card_sum] at h

/-- A threshold family from equation counts. On a finite-dimensional space, if for each `δ` in
`(0, 1)` some `r δ` equations make `(1 - δ) QR ≤ QB` on their solutions, the count at level
`1 - δ` is at most `r δ`. -/
theorem threshold_family_of_equations [FiniteDimensional ℝ V] {QB QR : QuadraticForm ℝ V}
    (r : ℝ → ℕ)
    (heq : ∀ δ, 0 < δ → δ < 1 → ∃ f : Fin (r δ) → V →ₗ[ℝ] ℝ,
      ∀ x, (∀ i, f i x = 0) → (1 - δ) * QR x ≤ QB x) :
    ∀ δ, 0 < δ → δ < 1 → modeCount QB QR (1 - δ) ≤ r δ := by
  intro δ h0 h1
  obtain ⟨f, hf⟩ := heq δ h0 h1
  simpa using modeCount_le_card_of_equations f hf

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
