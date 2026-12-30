import Max.Hypotheses.PolyMax.Diagonal.RayClusterJac
import Max.Hypotheses.PolyMax.Diagonal.JointTailPivot

/-! # Near-monopole cancellation at an arbitrary unpaid observation

Use a small singular value instead of assuming the observation
critical. The upper bound for the entire Jacobian keeps this loss
separate from the field error due to the spread of the sources.
-/
namespace Max.Hypotheses.PolyMax.Diagonal.RayPruneSectionForce

open Electrostatics Resolution.SplitScale RaySplit RayDipoleInside RayEuler
open NormedSpace Finset

set_option autoImplicit false
noncomputable section

variable {n M : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x c : Space} {s : Finset (Fin n)}

theorem total (h : Layout p x c s) (q : Fin n → ℝ) :
    dist x c * Conditioned.slope p q x ≤ load q s / dist x c^2 + dist x c * grade p q c s := by
  rw [Conditioned.slope,← sum_add_sum_compl s,mul_add,load,sum_div,grade]
  apply add_le_add
  · rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have rp := h.pos
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_left (by positivity) (pow_pos rp 3)
      (pow_le_pow_left₀ rp.le (h.least j) 3)).trans_eq (by field_simp)
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  refine sum_le_sum fun j hj => (RayDipoleBounds.compare h q j hj).trans ?_
  linarith only [RayEuler.nonneg (q j) c (p j)]

theorem direction (bad : ¬ Gain p q x M) :
    ∃ v, ‖v‖ = 1 ∧ 2^M * ‖fderiv ℝ (field p q) x v‖ ≤ Conditioned.slope p q x := by
  unfold Gain at bad
  push Not at bad
  obtain ⟨v,lt⟩ := bad
  have nz : v ≠ 0 := by
    rintro rfl
    simp at lt
  refine ⟨normalize v,norm_normalize nz,?_⟩
  rw [NormedSpace.normalize,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_eq_div,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr nz)]
  exact lt.le

theorem cancel (h : Layout p x c s) (bad : ¬ Gain p q x M) :
    |net q s| / dist x c ^ 2 ≤ 24 * (moment p q c s / dist x c ^ 3) +
      dist x c * grade p q c s + dist x c * Conditioned.slope p q x / 2^M := by
  obtain ⟨v,hv,small⟩ := direction bad
  let w := dist x c • v
  have lo : ‖w‖ ≤ dist x c := by simp [w,hv,norm_smul,abs_of_pos h.pos]
  have err : ‖fderiv ℝ (field p q) x w‖ ≤ dist x c * Conditioned.slope p q x / 2^M := by
    simp only [w,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos h.pos,
      le_div_iff₀ (show (0:ℝ) < 2^M by positivity)]
    linarith only [mul_le_mul_of_nonneg_left small h.pos.le]
  have add := norm_le_norm_sub_add (slope p q x w s) (fderiv ℝ (field p q) x w)
  rw [RayDipoleBounds.jac h,sub_add_cancel_left,norm_neg,← RayDipoleBounds.jac h] at add
  apply (RayClusterJac.lower h.pos (net q s) hv).trans
  apply (norm_le_norm_sub_add _ (slope p q x w s)).trans
  rw [norm_sub_rev]
  exact (add_le_add (variation h q lo)
    (add.trans (add_le_add (RayDipoleBounds.outer h q lo) err))).trans_eq (by ring)

theorem norm (h : Layout p x c s) (q : Fin n → ℝ) :
    dist x c * ‖fderiv ℝ (field p q) x‖ ≤ 4 * (|net q s| / dist x c ^ 2) +
      24 * (moment p q c s / dist x c ^ 3) + dist x c * grade p q c s := by
  have np := RayDipoleInside.nonneg p q c s
  have gp := grade_nonneg p q c s
  have rp := h.pos
  rw [mul_comm,← le_div_iff₀ rp]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v unit
  rw [le_div_iff₀ rp,mul_comm,← Real.norm_of_nonneg rp.le,← norm_smul,← map_smul,
    RayDipoleBounds.jac h,Real.norm_of_nonneg rp.le]
  have low : ‖dist x c • v‖ ≤ dist x c := by
    simp [norm_smul,abs_of_pos rp,unit]
  exact (norm_add_le ..).trans (add_le_add (angular h q low) (RayDipoleBounds.outer h q low))

end
end Max.Hypotheses.PolyMax.Diagonal.RayPruneSectionForce
