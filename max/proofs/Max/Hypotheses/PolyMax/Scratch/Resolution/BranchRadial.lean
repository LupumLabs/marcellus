import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchAngle

/-! # Quantitative variation of the mixed source moment

Working within the comparison radius changes a source distance by
at most ε times its original value. After scaling back to that distance,
the fourth inverse power costs at most 30ε. Combining radial and angular
errors gives a total at most 1024ε times the unsigned inverse fourth
moment, bounded in turn by the slope divided by the nearest distance.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchRadial

open Electrostatics Conditioned NormedSpace SplitScale BranchCone BranchMoment BranchAngle

set_option autoImplicit false
noncomputable section

variable {n L d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x y e v w : Space} {ε : ℝ}

private theorem power {a b : ℝ} (pa : 0 < a) (pb : 0 < b) (pe : 0 ≤ ε)
    (ratio : a ≤ 2*b) (close : |a-b| ≤ ε*a) : |(a/b)^4-1| ≤ 30*ε := by
  let r := a/b
  have pos : 0 < r := div_pos pa pb
  have high : r ≤ 2 := (div_le_iff₀ pb).mpr ratio
  have dif : |r-1| ≤ 2*ε := by
    rw [show r-1 = (a-b)/b by unfold r; field_simp,abs_div,abs_of_pos pb,div_le_iff₀ pb]
    linarith only [close,mul_le_mul_of_nonneg_left ratio pe]
  have sq : r^2 ≤ 4 := by nlinarith
  rw [show (a/b)^4-1 = (r-1)*(r+1)*(r^2+1) by change r^4-1 = _; ring,
    abs_mul,abs_mul,abs_of_pos (by positivity : 0 < r+1),
    abs_of_pos (by positivity : 0 < r^2+1)]
  have a3 : r+1 ≤ 3 := by linarith
  have a5 : r^2+1 ≤ 5 := by linarith
  exact (mul_le_mul (mul_le_mul dif a3 (by positivity) (by positivity)) a5
    (by positivity) (by positivity)).trans_eq (by ring)

private theorem scalar {a b c D E : ℝ} (pa : 0 < a) (pb : 0 < b) (pe : 0 ≤ ε)
    (ratio : a ≤ 2*b) (close : |a-b| ≤ ε*a) (bd : |D| ≤ 24) (dif : |D-E| ≤ 256*ε) :
    |c/b^4*D - c/a^4*E| ≤ |c|/a^4 * (1024*ε) := by
  have h := power pa pb pe ratio close
  have joint : |((a/b)^4-1)*D + (D-E)| ≤ 1024*ε := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith only [mul_le_mul h bd (abs_nonneg _) (by positivity),dif,pe]
  rw [show c/b^4*D-c/a^4*E = c/a^4 * (((a/b)^4-1)*D + (D-E)) by field_simp; ring,
    abs_mul,abs_div,abs_of_pos (by positivity : 0 < a^4)]
  exact mul_le_mul_of_nonneg_left joint (by positivity)

theorem near (off : ∀ i, x ≠ p i) (hy : dist x y ≤ reach p x (L+d)) (i : Fin n) :
    dist x y ≤ width d * dist x (p i) := by
  have a := nearest p x i
  have b := gap_pos off
  apply hy.trans
  rw [reach,width,inv_mul_eq_div,pow_add]
  apply (div_le_div_of_nonneg_right a (by positivity)).trans
  apply div_le_div_of_nonneg_left dist_nonneg (by positivity)
  have le : (1:ℝ) ≤ 262144*2^L := by
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := L)]
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) le

theorem term (off : ∀ i, x ≠ p i) (hy : dist x y ≤ reach p x (L+d)) (unit : ‖e‖ = 1)
    (hv : Forward e d v) (hw : Forward e d w) (i : Fin n) :
    |q i / dist y (p i)^4 * angular (normalize (y-p i)) (normalize v) (normalize w) -
      q i / dist x (p i)^4 * angular (normalize (x-p i)) e e| ≤
      |q i| / dist x (p i)^4 * (1024 * width d) := by
  have rp := reach_pos off (L+d)
  have close : dist x y ≤ 2 * reach p x (L+d) := by linarith
  have oy := off_near off close
  have dr := near off hy i
  have pos := dist_pos.mpr (oy i)
  have r : dist x (p i) ≤ 2 * dist y (p i) := by
    linarith only [pos,ratio off (centre off (L+d)) close i]
  have a := norm_normalize (sub_ne_zero.mpr (oy i))
  have b := norm_normalize (nonzero hv)
  have c := norm_normalize (nonzero hw)
  have rayle : ‖y-p i-(x-p i)‖ ≤ width d * ‖x-p i‖ := by
    rw [sub_sub_sub_cancel_right,← dist_eq_norm,← dist_eq_norm,dist_comm y x]
    exact dr
  exact scalar (dist_pos.mpr (off i)) pos (positive d).le r
    ((abs_dist_sub_le _ _ _).trans dr) (bounded a b c)
    (BranchAngle.change a b c (norm_normalize (sub_ne_zero.mpr (off i))) unit unit
      (ray (sub_ne_zero.mpr (oy i)) (sub_ne_zero.mpr (off i)) rayle)
      (direction unit hv) (direction unit hw))

theorem variation (off : ∀ i, x ≠ p i) (hy : dist x y ≤ reach p x (L+d)) (unit : ‖e‖ = 1)
    (hv : Forward e d v) (hw : Forward e d w) :
    gap p x * |moment p q y (normalize v) (normalize w) - moment p q x e e| ≤
      slope p q x * (1024 * width d) := by
  have he := positive d
  have hp := gap_pos off
  rw [moment,moment,← Finset.sum_sub_distrib,Conditioned.slope,Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hp.le).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have di := dist_pos.mpr (off i)
  exact (mul_le_mul (nearest p x i) (term (q := q) off hy unit hv hw i)
    (abs_nonneg _) di.le).trans_eq (by field_simp)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchRadial
