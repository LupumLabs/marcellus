import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEuler

/-! # Sizes of the inner and outer terms

The inner cost uses the absolute charge divided by the square of
the gap. The outer cost uses 8192 times the gap times the inverse-cube
weight at the centre. Both costs are comparable to the scaled unsigned
slope at the observation. For an outer source the estimated vector is
the actual change of field, so a large constant term is harmless.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMagnitudes

open RayEuler
set_option autoImplicit false
noncomputable section

variable {x p c : Space}

theorem inner (q : ℝ) (rp : 0 < dist x c) (least : dist x c ≤ dist x p)
    (near : dist c p ≤ 4 * dist x c) :
    ‖force q x p‖ ≤ |q| / dist x c ^ 2 ∧
      |q| / dist x c ^ 2 ≤ 65536 * (dist x c * mass q x p) := by
  have dx := rp.trans_le least
  have off := dist_pos.mp dx
  refine ⟨?_,?_⟩
  · rw [force,Conditioned.WeakSite.norm_source _ (sub_ne_zero.mpr off),← dist_eq_norm]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_left₀ rp.le least _)
  have a : dist x p ≤ 5*dist x c := by linarith [dist_triangle x c p]
  have le : dist x p ^ 3 ≤ 65536 * dist x c ^ 3 := by
    linarith only [pow_le_pow_left₀ dx.le a 3,pow_pos rp 3]
  rw [mass,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left le (abs_nonneg q)).trans_eq (by ring)

theorem compare (q : ℝ) (xp : x ≠ p) (cp : c ≠ p)
    (low : dist c p ≤ 2*dist x p) : mass q x p ≤ 8 * mass q c p := by
  have dx := dist_pos.mpr xp
  have dc := dist_pos.mpr cp
  rw [mass,mass,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dc.le low 3)
    (abs_nonneg q)).trans_eq (by ring)

theorem outer (q : ℝ) (rp : 0 < dist x c) (far : 4 * dist x c < dist c p) :
    ‖force q x p - force q c p‖ ≤ dist x c * (8192 * mass q c p) ∧
      dist x c * (8192 * mass q c p) ≤ 65536 * (dist x c * mass q x p) := by
  have close : dist x c ≤ dist x p / 2 := by
    linarith [dist_triangle c x p,dist_comm x c]
  have dx : 0 < dist x p := by linarith
  have xp := dist_pos.mp dx
  have cp := dist_pos.mp (show 0 < dist c p by linarith)
  have lo := compare q xp cp (by linarith [dist_triangle c x p,dist_comm x c])
  have hi := compare q cp xp (by linarith [dist_triangle x c p])
  refine ⟨?_,by linarith only [mul_le_mul_of_nonneg_left hi rp.le]⟩
  have rem := taylor q xp close
  rw [norm_sub_rev] at rem
  have b := norm_le xp q (x-c)
  rw [← dist_eq_norm] at b
  have le : 512 * (dist x c / dist x p) ≤ 512 := by
    exact mul_le_of_le_one_right (by norm_num) ((div_le_one dx).mpr (by linarith))
  have m := mul_nonneg (nonneg q x p) rp.le
  linarith only [rem,b,norm_le_norm_sub_add (force q x p - force q c p) (jac q x p (x-c)),
    mul_le_mul_of_nonneg_left le m,mul_le_mul_of_nonneg_left lo rp.le,m]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMagnitudes
