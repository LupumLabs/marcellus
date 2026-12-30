import Max.Hypotheses.PolyMax.Bidegree.Divided.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The Jacobian matrix in sum coordinates -/

namespace Max.Hypotheses.PolyMax.Bidegree

set_option autoImplicit false

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem jacobian_mulVec_eq (F : Point α β → α ⊕ β → ℝ) (z : Point α β)
    (v : α ⊕ β → ℝ) :
    (jacobian F z).mulVec v =
      fderiv ℝ F z ((fun i => v (.inl i)), (fun i => v (.inr i))) := by
  have expand : (∑ j, v j • direction j) =
      ((fun i => v (.inl i)), (fun i => v (.inr i))) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, direction, Pi.single_apply]
  rw [← expand, map_sum]
  funext i
  simp only [Matrix.mulVec, dotProduct, jacobian_apply, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

theorem jacobian_mulVec (F : Point α β → α ⊕ β → ℝ) (z w : Point α β) :
    (jacobian F z).mulVec (Sum.elim w.1 w.2) = fderiv ℝ F z w :=
  jacobian_mulVec_eq _ _ _

theorem det_jacobian_ne_zero {F : Point α β → α ⊕ β → ℝ} {z : Point α β}
    (simple : Function.Bijective (fderiv ℝ F z)) : (jacobian F z).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v h
  rw [jacobian_mulVec_eq, jacobian_mulVec_eq] at h
  have eq := simple.1 h
  funext j
  cases j with
  | inl i => exact congrFun (congrArg Prod.fst eq) i
  | inr i => exact congrFun (congrArg Prod.snd eq) i

end Max.Hypotheses.PolyMax.Bidegree
