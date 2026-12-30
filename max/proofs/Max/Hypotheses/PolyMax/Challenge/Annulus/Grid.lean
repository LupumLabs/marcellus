import Max.Hypotheses.PolyMax.Challenge.Annulus.Position
import Max.Hypotheses.PolyMax.Annulus.Integer
import Max.Hypotheses.PolyMax.Annulus
import Max.Hypotheses.PolyMax.Challenge.Bound

/-! # Subexponential counts on general-position grids

The grid height controls geometry, while the charge condition is
relative and applies even to nonintegral strengths. The selected-label
rate is subexponential for log H = o(n^(1/3)) and n-m = o(n). -/

namespace Max.Hypotheses.PolyMax.Challenge

open Filter Topology Set
open Annulus.Distance

set_option autoImplicit false
noncomputable section

namespace Grid

variable {n : ℕ} {b : Fin n → Fin 3 → ℤ} {q : Fin n → ℝ} {H : ℝ}

theorem margin (hn : 4 ≤ n) (gp : GeneralPosition (latticeSite ∘ b))
    (hH : 2 ≤ H) (coords : ∀ i j, |(b i j : ℝ)| ≤ H) :
    Margin (latticeSite ∘ b) (H^50) :=
  fun s hs => Annulus.Integer.margin_list hH coords hs (gp.lifted hn s hs)

private theorem site_bound (hH : 2 ≤ H) (coords : ∀ i j, |(b i j : ℝ)| ≤ H)
    (i : Fin n) : ‖(latticeSite ∘ b) i‖ ≤ H^50 :=
  (Annulus.Integer.site_norm hH coords i).trans
    (pow_le_pow_right₀ (by linarith) (by decide))

/-- The same height bound applies to an arbitrary spatial grid and a
selected set of real strengths comparable with the largest. -/
theorem controlled {m : ℕ} {u : Fin m ↪ Fin n}
    (hn : 4 ≤ n) (gp : GeneralPosition (latticeSite ∘ b)) (size : (n:ℝ) ≤ H)
    (coords : ∀ i j, |(b i j : ℝ)| ≤ H) (active : ∀ j, q (u j) ≠ 0)
    (spread : ∀ i j, |q i| ≤ H * |q (u j)|) :
    Annulus.Controlled (latticeSite ∘ b) q u (H^50) := by
  have hH : 2 ≤ H := (by exact_mod_cast (show 2 ≤ n by omega) : (2:ℝ) ≤ n).trans size
  have le : H ≤ H^50 := le_self_pow₀ (by linarith) (by decide)
  exact ⟨hH.trans le,size.trans le,site_bound hH coords,
    fun j => (margin hn gp hH coords).marked _, active,
    fun i j => (spread i j).trans (mul_le_mul_of_nonneg_right le (abs_nonneg _))⟩

/-- The real growth estimate, with the unused signs shown explicitly. -/
theorem rate :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ} {b : Fin n → Fin 3 → ℤ} {q : Fin n → ℝ}
      {u : Fin m ↪ Fin n} {H : ℝ}, 4 ≤ n → 0 < m → Function.Injective b →
      GeneralPosition (latticeSite ∘ b) → (n:ℝ) ≤ H → (∀ i j, |(b i j : ℝ)| ≤ H) →
      (∀ j, q (u j) ≠ 0) → (∀ i j, |q i| ≤ H * |q (u j)|) →
      ((isolatedLocus (latticeSite ∘ b) q).ncard : ℝ) ≤
        2^(n-m) * Real.exp (C * (m:ℝ)^((2:ℝ)/3) * Real.log H) := by
  obtain ⟨C,pos,cmp⟩ := Annulus.selected
  refine ⟨50*C,by positivity,?_⟩
  intro n m b q u H hn hm hb gp size coords active spread
  have le := cmp hm (latticeSite_injective.comp hb) (controlled hn gp size coords active spread)
  refine le.trans_eq ?_
  rw [Real.log_pow]; push_cast
  congr 2; ring

/-- R3 counts the nondegenerate subset even when the entire system is singular. -/
theorem lattice_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {b : Fin n → Fin 3 → ℤ} {p : Fin n → ℤ}
      {H : ℝ}, 4 ≤ n → Function.Injective b → (∀ j, p j ≠ 0) →
      GeneralPosition (latticeSite ∘ b) → (n:ℝ) ≤ H → (∀ i j, |(b i j : ℝ)| ≤ H) →
      (∀ i, |(p i : ℝ)| ≤ H) →
      (nondegenerateEquilibria (fun i => (p i : ℝ)) (latticeSite ∘ b)).encard ≤
        (⌊Real.exp (C * (n:ℝ)^((2:ℝ)/3) * Real.log H)⌋₊ : ℕ) := by
  obtain ⟨C,pos,cmp⟩ := rate
  refine ⟨C,pos,?_⟩
  intro n b p H hn hb hp gp size coords charge
  have spread (i j) : |(p i:ℝ)| ≤ H * |(p j:ℝ)| :=
    (charge i).trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans size)
      (by exact_mod_cast Int.one_le_abs (hp j)))
  have le := cmp (q := fun i => (p i : ℝ)) (u := Function.Embedding.refl _)
    hn (by omega) hb gp size coords (fun i => Int.cast_ne_zero.mpr (hp i)) spread
  rw [tsub_self,pow_zero,one_mul] at le
  exact (encard_mono (le_isolated _ (Subset.refl _))).trans
    (encard_le_coe_iff_finite_ncard_le.mpr ⟨(isolated_equilibria_finite _ _).1,Nat.le_floor le⟩)

end Grid

end
end Max.Hypotheses.PolyMax.Challenge
