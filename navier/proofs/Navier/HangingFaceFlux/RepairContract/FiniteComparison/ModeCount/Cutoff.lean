import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! A diagonal cutoff of a solution with cutoff-free load has energy controlled by the
cutoff differences along the matrix couplings. This is the discrete IMS identity. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

variable {α : Type*} [Fintype α]

/-- Discrete IMS identity for a symmetric matrix and a diagonal cutoff. -/
theorem ims_identity {K : Matrix α α ℝ} (hK : K.IsSymm) (χ u : α → ℝ) :
    (χ * u) ⬝ᵥ (K *ᵥ (χ * u)) - u ⬝ᵥ (K *ᵥ (χ ^ 2 * u)) =
      -(1 / 2) * ∑ a, ∑ b, K a b * (χ a - χ b) ^ 2 * u a * u b := by
  have hswap : ∑ a, ∑ b, K a b * χ b ^ 2 * u a * u b =
      ∑ a, ∑ b, K a b * χ a ^ 2 * u a * u b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hK.apply a b]
    ring
  have hleft : (χ * u) ⬝ᵥ (K *ᵥ (χ * u)) = ∑ a, ∑ b, K a b * χ a * χ b * u a * u b := by
    simp only [dotProduct, Matrix.mulVec, Pi.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hright : u ⬝ᵥ (K *ᵥ (χ ^ 2 * u)) = ∑ a, ∑ b, K a b * χ b ^ 2 * u a * u b := by
    simp only [dotProduct, Matrix.mulVec, Pi.mul_apply, Pi.pow_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hexpand : ∑ a, ∑ b, K a b * (χ a - χ b) ^ 2 * u a * u b =
      ∑ a, ∑ b, K a b * χ a ^ 2 * u a * u b - 2 * ∑ a, ∑ b, K a b * χ a * χ b * u a * u b +
        ∑ a, ∑ b, K a b * χ b ^ 2 * u a * u b := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hleft, hright, hexpand]
  linear_combination (-1 / 2 : ℝ) * hswap

/-- If the load vanishes wherever the cutoff is active, the cutoff solution has energy at most
half the absolute coupling sum weighted by squared cutoff differences. -/
theorem cutoff_energy_le {K : Matrix α α ℝ} (hK : K.IsSymm) {χ u f : α → ℝ}
    (hsolve : K *ᵥ u = f) (hload : ∀ a, χ a * f a = 0) :
    (χ * u) ⬝ᵥ (K *ᵥ (χ * u)) ≤
      1 / 2 * ∑ a, ∑ b, |K a b| * (χ a - χ b) ^ 2 * |u a| * |u b| := by
  have hzero : u ⬝ᵥ (K *ᵥ (χ ^ 2 * u)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.eq, hsolve]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply]
    linear_combination (χ a * u a) * hload a
  have h := ims_identity hK χ u
  rw [hzero, sub_zero] at h
  rw [h]
  have hterm (a b : α) : -(K a b * (χ a - χ b) ^ 2 * u a * u b) ≤
      |K a b| * (χ a - χ b) ^ 2 * |u a| * |u b| := by
    have habs : |K a b * (χ a - χ b) ^ 2 * u a * u b| =
        |K a b| * (χ a - χ b) ^ 2 * |u a| * |u b| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (χ a - χ b))]
    rw [← habs]
    exact neg_le_abs _
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hterm a b
  simp only [Finset.sum_neg_distrib] at hsum
  linarith

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
