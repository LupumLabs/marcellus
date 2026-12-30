import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleBounds
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayNormal

/-! # A singular derivative cannot be dominated by a single monopole

Collapse an arbitrary group at a nearest source. The remaining mass
and first absolute moment must account for the whole derivative at a
critical point, since the collapsed derivative has smallest gain at
least a quarter of its largest. The sign and size of the combined
charge can be arbitrary, including zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterJac

open Electrostatics RayDipoleInside RaySplit RayCrossover RayEuler RayDipoleKernel
open Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s : Finset (Fin n)}
  {x c u v : Space} {e : ℝ}

theorem expand (hu : ‖u‖ = 1) (v : Space) : ‖v‖ ≤ ‖tilt u v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [tilt,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hu,mul_one,sq_abs,
    real_inner_smul_right,real_inner_comm v u]
  nlinarith [sq_nonneg ⟪u,v⟫]

theorem lower (rp : 0 < dist x c) (q : ℝ) (hv : ‖v‖ = 1) :
    |q| / dist x c ^ 2 ≤ ‖jac q x c (dist x c • v)‖ := by
  have a := unit (z := x-c) (by rwa [← dist_eq_norm])
  rw [jac,decompose,norm_smul,Real.norm_eq_abs,abs_div,← dist_eq_norm,
    abs_of_pos (show 0 < dist x c ^ 3 by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (expand a _) (by positivity))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp,hv,mul_one]
  exact le_of_eq (by field_simp)

theorem cancellation (crit : Discriminant.critical p q x) (h : Layout p x c s) :
    |net q s| / dist x c ^ 2 ≤ 24 * (moment p q c s / dist x c ^ 3) +
      dist x c * grade p q c s := by
  obtain ⟨a,ha,za⟩ := RayNormal.exists_axis crit
  let w := dist x c • a
  have low : ‖w‖ ≤ dist x c := by
    simp only [w,norm_smul,Real.norm_eq_abs,abs_of_pos h.pos,ha,mul_one,le_refl]
  have zero : slope p q x w s = -slope p q x w sᶜ := by
    rw [eq_neg_iff_add_eq_zero,← RayDipoleBounds.jac h]
    simp only [w,map_smul,za,smul_zero]
  apply (lower h.pos _ ha).trans
  refine (norm_le_norm_sub_add _ (slope p q x w s)).trans (add_le_add ?_ ?_)
  · rw [norm_sub_rev]
    exact variation h q low
  rw [zero,norm_neg]
  exact RayDipoleBounds.outer h q low

theorem variation_bound (crit : Discriminant.critical p q x) (h : Layout p x c s) :
    dist x c * ‖fderiv ℝ (field p q) x‖ ≤ 120 * (moment p q c s / dist x c ^ 3) +
      5 * (dist x c * grade p q c s) := by
  have mp := nonneg p q c s
  have gp := grade_nonneg p q c s
  have rp := h.pos
  rw [mul_comm,← le_div_iff₀ rp]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro a one
  rw [le_div_iff₀ rp,mul_comm,← Real.norm_of_nonneg rp.le,← norm_smul,← map_smul,
    RayDipoleBounds.jac h,Real.norm_of_nonneg rp.le]
  have low : ‖dist x c • a‖ ≤ dist x c := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp,one,mul_one]
  apply (norm_add_le ..).trans
  linarith only [cancellation crit h,angular h q low,RayDipoleBounds.outer h q low]

theorem bound (crit : Discriminant.critical p q x) (h : Layout p x c s)
    (all : ∀ j, tail (dist x c) (dist c (p j)) ≤ e) :
    dist x c * ‖fderiv ℝ (field p q) x‖ ≤
      1920 * e * (load q s / dist x c ^ 2) + 5 * (dist x c * grade p q c s) := by
  apply (variation_bound crit h).trans
  apply add_le_add_left
  rw [moment,load,sum_div,sum_div,mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  have d := near_rate h.pos dist_nonneg (h.near j hj) (all j)
  have rp := h.pos
  field_simp
  linarith only [mul_le_mul_of_nonneg_left d (abs_nonneg (q j))]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterJac
