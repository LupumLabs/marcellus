import Navier.CyclicTail.Parity

/-! A drift radius controls the energy under rescaling and bounded perturbation. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

def perturbed (ν a : ℝ) (E : Lattice →L[ℝ] Lattice) : Lattice →L[ℝ] Lattice :=
  ν • ContinuousLinearMap.id ℝ Lattice + (a / 6) • drift + E

@[simp] theorem perturbed_unit : perturbed 1 6 0 = operator := by
  simp [perturbed, drift]

theorem perturbed_floor_of_radius {q : ℝ}
    (radius : ∀ x : Lattice, |⟪drift x, x⟫_ℝ| ≤ q * ‖x‖ ^ 2)
    (ν a : ℝ) (E : Lattice →L[ℝ] Lattice) (x : Lattice) :
    (ν - q / 6 * |a| - ‖E‖) * ‖x‖ ^ 2 ≤ ⟪perturbed ν a E x, x⟫_ℝ := by
  have db := mul_le_mul_of_nonneg_left (radius x) (abs_nonneg (a / 6))
  rw [← abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at db
  have eb := (abs_real_inner_le_norm (E x) x).trans
    (mul_le_mul_of_nonneg_right (E.le_opNorm x) (norm_nonneg x))
  change _ ≤ ⟪ν • x + (a / 6) • drift x + E x, x⟫_ℝ
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  linarith only [(abs_le.mp db).1, (abs_le.mp eb).1]

end

end Navier.CyclicTail.Lattice
