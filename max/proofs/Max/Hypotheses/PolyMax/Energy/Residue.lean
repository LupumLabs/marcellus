import Max.Hypotheses.PolyMax.Energy.Residue.Limits

/-! # Flux at charge sites and pairwise interaction identities

At a site, `Kelvin.potential p q (p i)` sums the other charges only.
The diagonal term of this finite sum vanishes by totalized division.
The singular integral is justified by the finite-part limit.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics MeasureTheory Filter Topology
open scoped Real

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem root_at_site (hp : Function.Injective p) {i : Fin n} (hi : q i ≠ 0) :
    Integrable (fun y => RootTest.density p q y / dist (p i) y) ∧
    (∫ y, RootTest.density p q y / dist (p i) y) =
      4 * π * Kelvin.potential p (fun j => √|q j|) (p i) := by
  apply (root_law hp ⟨i, hi⟩).of_finite_part
  have t := (potential_finite_part hp (fun j => √|q j|) i).sub (root_finite_part hp hi)
  simp only [sub_zero] at t
  exact t.congr fun _ => sub_sub_sub_cancel_right _ _ _

theorem ratio_at_site [NeZero n] (hp : Function.Injective p) (hq : ∀ i, 0 < q i) (i : Fin n) :
    Integrable (fun y => fluxDensity p q y / dist (p i) y) ∧
    (∫ y, fluxDensity p q y / dist (p i) y) =
      4 * π * (Kelvin.potential p (fun _ => 1) (p i) + Kelvin.potential p q (p i) / q i) := by
  apply (ratio_law hp hq).of_finite_part
  have t := (potential_finite_part hp (fun _ => 1) i).sub (ratio_finite_part hp (hq i))
  rw [sub_neg_eq_add] at t
  exact t.congr fun _ => sub_sub_sub_cancel_right _ _ _

private theorem pair {g : Space → ℝ} {a : Fin n → ℝ} (w : Fin n → ℝ)
    (site : ∀ i, Integrable (fun y => g y / dist (p i) y) ∧
      (∫ y, g y / dist (p i) y) = 4 * π * a i) :
    Integrable (fun y => Kelvin.potential p w y * g y) ∧
    (∫ y, Kelvin.potential p w y * g y) = 4 * π * ∑ i, w i * a i := by
  have eq : (fun y => Kelvin.potential p w y * g y) =
      fun y => ∑ i, w i * (g y / dist (p i) y) := by
    funext y
    rw [Kelvin.potential, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [dist_comm, div_mul_eq_mul_div, mul_div_assoc]
  rw [eq]
  have i (j) := (site j).1.const_mul (w j)
  refine ⟨integrable_finsetSum _ fun j _ => i j, ?_⟩
  rw [integral_finsetSum _ (fun j _ => i j), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, (site j).2, mul_left_comm]

theorem root_pair (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    Integrable (fun y => Kelvin.potential p (fun j => √|q j|) y * RootTest.density p q y) ∧
    (∫ y, Kelvin.potential p (fun j => √|q j|) y * RootTest.density p q y) =
      4 * π * ∑ i, √|q i| * Kelvin.potential p (fun j => √|q j|) (p i) :=
  pair _ fun i => root_at_site hp (hq i)

private theorem reciprocity (p : Fin n → Space) (q : Fin n → ℝ) :
    (∑ i, q i * Kelvin.potential p (fun _ => 1) (p i)) =
      ∑ i, Kelvin.potential p q (p i) := by
  simp only [Kelvin.potential, Finset.mul_sum, ← mul_div_assoc, mul_one]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [dist_comm]

theorem ratio_pair [NeZero n] (hp : Function.Injective p) (hq : ∀ i, 0 < q i) :
    Integrable (fun y => Kelvin.potential p q y * fluxDensity p q y) ∧
    (∫ y, Kelvin.potential p q y * fluxDensity p q y) =
      8 * π * ∑ i, Kelvin.potential p q (p i) := by
  obtain ⟨hi, eq⟩ := pair q (ratio_at_site hp hq)
  refine ⟨hi, eq.trans ?_⟩
  simp_rw [mul_add, mul_div_cancel₀ _ (hq _).ne']
  rw [Finset.sum_add_distrib, reciprocity]
  ring

end
end Max.Hypotheses.PolyMax.Energy
