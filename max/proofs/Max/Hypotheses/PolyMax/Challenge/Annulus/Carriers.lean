import Max.Hypotheses.PolyMax.Challenge.Annulus.Grid
import Max.Hypotheses.PolyMax.Annulus.Carriers

/-! # Polynomial Maxwell for general-position grid sites on rational curves -/

namespace Max.Hypotheses.PolyMax.Challenge

open Filter Topology Set
open Annulus.Distance

set_option autoImplicit false
noncomputable section

open Annulus.Carriers

namespace Grid

variable {n A r d : ℕ} {b : Fin n → Fin 3 → ℤ} {q : Fin n → ℝ}

/-- Exponent for chart count r, chart degree d and grid height at most n^A.
Use at least n as the input scale. -/
def curveExponent (r d A : ℕ) := max 1 A * 50 * exponent r d

/-- All isolated roots for real strengths of either sign. The magnitude
ratio is bounded, with no lower bound on the absolute strength scale. -/
theorem on_curves (hn : 0 < n) (hb : Function.Injective b)
    (gp : GeneralPosition (latticeSite ∘ b)) (cover : Covered (latticeSite ∘ b) r d)
    (coords : ∀ i j, |(b i j : ℝ)| ≤ (n:ℝ)^A) (active : ∀ i, q i ≠ 0)
    (spread : ∀ i j, |q i| ≤ (n:ℝ)^A * |q j|) :
    (isolatedLocus (latticeSite ∘ b) q).encard ≤ (8^6 * n^curveExponent r d A : ℕ) := by
  by_cases four : 4 ≤ n
  · have one : (1:ℝ) ≤ n := by exact_mod_cast hn
    have large : (n:ℝ) ≤ (n:ℝ)^max 1 A := le_self_pow₀ one (by omega)
    have le : (n:ℝ)^A ≤ (n:ℝ)^max 1 A := pow_le_pow_right₀ one (le_max_right ..)
    have h := controlled (q := q) (u := Function.Embedding.refl _)
      four gp large (fun i j => (coords i j).trans le) active
      (fun i j => (spread i j).trans (mul_le_mul_of_nonneg_right le (abs_nonneg _)))
    refine le_trans (cover.power hn (latticeSite_injective.comp hb) h
      (A := max 1 A * 50) (pow_mul _ _ _).ge) ?_
    exact_mod_cast Nat.le_mul_of_pos_left _ (by positivity : 0 < (8:ℕ)^6)
  obtain ⟨fin,le⟩ := isolated_equilibria_finite (latticeSite ∘ b) q
  rw [Fintype.card_fin] at le
  exact encard_le_coe_iff_finite_ncard_le.mpr ⟨fin,le.trans
    ((Nat.pow_le_pow_right (by decide) (show 3+n ≤ 6 by omega)).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))⟩

/-- The restricted R3 integer target has a uniform pair of constants
for every fixed curve budget and height exponent. -/
theorem integer_curves (r d A : ℕ) :
    ∃ C e : ℕ, ∀ n : ℕ, 0 < n → ∀ (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
      Function.Injective b → (∀ j, p j ≠ 0) → GeneralPosition (latticeSite ∘ b) →
      Covered (latticeSite ∘ b) r d → (∀ i j, |(b i j : ℝ)| ≤ (n:ℝ)^A) →
      (∀ i, |(p i : ℝ)| ≤ (n:ℝ)^A) →
      (nondegenerateEquilibria (fun i => (p i : ℝ)) (latticeSite ∘ b)).encard ≤
        (C * n ^ e : ℕ) := by
  refine ⟨8^6,curveExponent r d A,?_⟩
  intro n hn p b hb hp gp cover coords strength
  refine (encard_mono (le_isolated _ (Subset.refl _))).trans
    (on_curves hn hb gp cover coords (fun i => Int.cast_ne_zero.mpr (hp i)) ?_)
  intro i j
  exact (strength i).trans (le_mul_of_one_le_right (by positivity)
    (by exact_mod_cast Int.one_le_abs (hp j)))

end Grid

end
end Max.Hypotheses.PolyMax.Challenge
