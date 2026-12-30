import Max.Hypotheses.PolyMax.Balance.Lattice.Field
import Max.Hypotheses.PolyMax.Balance.Lattice.Windows
import Max.Hypotheses.Electrostatics.CoulombDerivative

/-! # The derivative perpendicular to the common bisector

The monopole vanishes and the row has no transverse displacement.
The two reflected pairs cancel all mixed entries in the normal row.
-/

namespace Max.Hypotheses.PolyMax.Balance.Lattice

open Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

private theorem normal_row {ι : Type} [Fintype ι] (p : ι → Space) (q : ι → ℝ)
    (x v : Space) (off : ∀ i, x ≠ p i) (zero : ∑ i, weight p q x i = 0) :
    fderiv ℝ (field p q) x v 0 = -∑ i, (3 * weight p q x i / dist x (p i) ^ 2 *
      ⟪x - p i,v⟫) * (x 0 - p i 0) := by
  rw [fderiv_field off,jacobian_apply,sum_coord]
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Finset.sum_sub_distrib]
  change (∑ i, weight p q x i * v 0) - _ = _
  rw [← Finset.sum_mul,zero,zero_mul,zero_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h := dist_pos.mpr (off i)
  unfold weight
  field_simp

variable {m : ℕ} {s : ℝ} {z u : ℝ × ℝ}

theorem normal (hs : 0 < s) (hz : z.2 ≠ 0) (hit : target m s z = u) (v : Space) :
    fderiv ℝ (field (sites m s) (charges m s u)) (point s z) v 0 =
    slope s u z * v 0 := by
  have h₁ {i : Fin 4} (h : i = 0 ∨ i = 1) :
      dist (point s z) (sites m s (.inl i)) ^ 2 = 3 * near s z ^ 2 := by
    rw [show sites m s (.inl i) = background i from rfl,dist_near s z h,
      mul_pow,Real.sq_sqrt (by norm_num)]
  have h₂ {i : Fin 4} (h : i = 2 ∨ i = 3) :
      dist (point s z) (sites m s (.inl i)) ^ 2 = 12 * far s z ^ 2 := by
    rw [show sites m s (.inl i) = background i from rfl,dist_far s z h,
      mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  rw [normal_row _ _ _ _ (away m hs hz) ((total_eq m hs u z).trans (totals_zero hit).1),
    Fintype.sum_sum_type,Fin.sum_univ_four]
  simp only [near_weight _ _ _ _ (Or.inl rfl),near_weight _ _ _ _ (Or.inr rfl),
    far_weight _ _ _ _ (Or.inl rfl),far_weight _ _ _ _ (Or.inr rfl),
    h₁ (Or.inl rfl),h₁ (Or.inr rfl),h₂ (Or.inl rfl),h₂ (Or.inr rfl)]
  norm_num [sites,point,background,PiLp.inner_apply,Fin.sum_univ_three]
  unfold a b slope
  have d := near_pos s z
  have e := far_pos s z
  field_simp
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

end
end Max.Hypotheses.PolyMax.Balance.Lattice
