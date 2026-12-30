import Max.Hypotheses.PolyMax.Packing.Flux.Positive
import Max.Hypotheses.PolyMax.Planar.Geometry

/-! # Linear packing for coplanar positive charges

The normal eigenvalue is the total inverse-cube weight, even at a
degenerate equilibrium. It converts the derivative bound to the
geometric weight r²/D² with no loss.
-/

namespace Max.Hypotheses.PolyMax.Packing

open Electrostatics Energy
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

theorem normal_eigenvalue (pos : ∀ i, 0 < q i) (plane : Coplanar ℝ (Set.range p))
    (eq : Equilibrium p q x) :
    ∃ v : Space, ‖v‖ = 1 ∧ fderiv ℝ (field p q) x v = (∑ i, weight p q x i) • v := by
  obtain ⟨v, hv, c, h⟩ := Planar.normal plane
  have total : 0 < ∑ i, weight p q x i := Finset.sum_pos
    (fun i _ => div_pos (pos i) (pow_pos (dist_pos.mpr (eq.1 i)) _)) Finset.univ_nonempty
  have cv : ⟪v, x⟫ = c := by
    have z := congrArg (fun y => ⟪v, y⟫) eq.2
    simp only [field, inner_sum, real_inner_smul_right, inner_sub_right,
      h _ (Set.mem_range_self _), ← Finset.sum_mul, inner_zero_right] at z
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left total.ne')
  refine ⟨v, hv, ?_⟩
  rw [fderiv_field eq.1, jacobian_apply, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm, inner_sub_right, cv, h _ (Set.mem_range_self _),
    sub_self, mul_zero, zero_smul, sub_zero]
  rfl

theorem weight_sum_le_derivative (pos : ∀ i, 0 < q i) (plane : Coplanar ℝ (Set.range p))
    (eq : Equilibrium p q x) :
    (∑ i, weight p q x i) ≤ ‖fderiv ℝ (field p q) x‖ := by
  obtain ⟨v, hv, ev⟩ := normal_eigenvalue pos plane eq
  have b := (fderiv ℝ (field p q) x).le_opNorm v
  rw [ev, norm_smul, hv, mul_one, mul_one] at b
  exact (le_abs_self _).trans b

theorem Selection.coplanar {Z : Finset Space} {r : Space → ℝ}
    (sel : Selection p q Z r) (hp : Function.Injective p) (pos : ∀ i, 0 < q i)
    (plane : Coplanar ℝ (Set.range p)) :
    ∑ x ∈ Z, r x ^ 2 / lengthSq p q x ≤ 2^21 * ((n:ℝ) - 1) := by
  refine le_trans (Finset.sum_le_sum fun x hx => ?_) (sel.positive_derivatives hp pos)
  rw [lengthSq, div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (weight_sum_le_derivative pos plane (sel.root x hx)) (sq_nonneg _))
    (potential_pos pos (sel.root x hx).1).le

end
end Max.Hypotheses.PolyMax.Packing
