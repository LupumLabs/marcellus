import Max.Hypotheses.PolyMax.Challenge.Annulus.Fractional
import Max.Hypotheses.PolyMax.Annulus.Sample

/-! # Protecting a bounded sample on general-position integer grids -/

namespace Max.Hypotheses.PolyMax.Challenge

open Filter Topology Set
open Annulus.Distance

set_option autoImplicit false
noncomputable section

namespace Grid

open Annulus.Sample

variable {n m A D : ℕ} {b : Fin n → Fin 3 → ℤ} {q : Fin n → ℝ} {u : Fin m ↪ Fin n}

private theorem protect_grid (hn : 4 ≤ n) (gp : GeneralPosition (latticeSite ∘ b))
    (coords : ∀ i j, |(b i j : ℝ)| ≤ (n:ℝ)^A) (active : ∀ j, q (u j) ≠ 0)
    (spread : ∀ i j, |q i| ≤ (n:ℝ)^D * |q (u j)|) :
    let M := ((n:ℝ)^(A+D+1))^50
    Annulus.Controlled (latticeSite ∘ b) q u M ∧
    Annulus.Fractional.Geometry (latticeSite ∘ b) M := by
  have one : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have size : (n:ℝ) ≤ (n:ℝ)^(A+D+1) := le_self_pow₀ one (by omega)
  have grid (i j) : |(b i j:ℝ)| ≤ (n:ℝ)^(A+D+1) :=
    (coords i j).trans (pow_le_pow_right₀ one (by omega))
  exact ⟨controlled hn gp size grid active (fun i j =>
    (spread i j).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one (by omega)) (abs_nonneg _))),geometry hn gp size grid⟩

/-- For each requested rate, choose a bounded number of labels before
seeing any strengths. The spread condition only protects those labels. -/
theorem protect (A D : ℕ) {ε : ℝ} (pe : 0 < ε) :
    ∃ B : ℕ, ∀ᶠ n : ℕ in atTop, ∀ b : Fin n → Fin 3 → ℤ,
      ∃ m, 0 < m ∧ m ≤ B ∧ ∃ u : Fin m ↪ Fin n, ∀ q : Fin n → ℝ,
        Function.Injective b → GeneralPosition (latticeSite ∘ b) →
        (∀ i j, |(b i j : ℝ)| ≤ (n:ℝ)^A) → (∀ j, q (u j) ≠ 0) →
        (∀ i j, |q i| ≤ (n:ℝ)^D * |q (u j)|) →
        (isolatedLocus (latticeSite ∘ b) q).encard ≤ (⌊Real.exp (ε*n)⌋₊ : ℕ) := by
  obtain ⟨B,test⟩ := Annulus.Sample.protect ((A+D+1)*50) pe
  refine ⟨B,?_⟩
  filter_upwards [test,eventually_ge_atTop 4] with n upper hn b
  obtain ⟨m,pos,le,u,t⟩ := upper (latticeSite ∘ b)
  refine ⟨m,pos,le,u,?_⟩
  intro q inj gp coords active spread
  obtain ⟨h,g⟩ := protect_grid hn gp coords active spread
  exact t (latticeSite_injective.comp inj) h g (pow_mul _ _ _).ge

/-- Exponential counts require a biased distance cut in *every* sufficiently
large subsample of strong labels. The complex point can depend on the sample. -/
theorem bias (A D : ℕ) {ε : ℝ} (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {b : Fin n → Fin 3 → ℤ} {q : Fin n → ℝ}, Function.Injective b →
        GeneralPosition (latticeSite ∘ b) → (∀ i j, |(b i j : ℝ)| ≤ (n:ℝ)^A) →
        (⌊Real.exp (ε*n)⌋₊ : ℕ∞) < (isolatedLocus (latticeSite ∘ b) q).encard →
        ∀ {m : ℕ} (u : Fin m ↪ Fin n), 0 < m → (m:ℝ)⁻¹ ≤ δ →
          (∀ j, q (u j) ≠ 0) → (∀ i j, |q i| ≤ (n:ℝ)^D * |q (u j)|) →
          ∃ (x : Fin 3 → ℂ) (t : ℝ),
            let f := above (fun i => ‖Annulus.quad x (latticeSite (b i))‖) t
            δ < |average f - average (f ∘ u)| := by
  obtain ⟨δ,pd,test⟩ := accurate ((A+D+1)*50) pe
  refine ⟨δ,pd,?_⟩
  filter_upwards [test,eventually_ge_atTop 4]
    with n check hn b q inj gp coords many m u pos sz active spread
  obtain ⟨h,g⟩ := protect_grid hn gp coords active spread
  by_contra! small
  exact many.not_ge (check (latticeSite_injective.comp inj) pos h g (pow_mul _ _ _).ge sz
    (fun x t => le_of_not_gt (small x t)))

end Grid

end
end Max.Hypotheses.PolyMax.Challenge
