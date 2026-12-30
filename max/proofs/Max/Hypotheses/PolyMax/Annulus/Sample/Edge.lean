import Max.Hypotheses.PolyMax.Annulus.Fractional.Edge

/-! # A sign test with the denominator removed -/

namespace Max.Hypotheses.PolyMax.Annulus.Sample

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Fractional

def level (x : ℂ) := Real.log (‖x‖^2)

def peak (x y : ℂ) := Real.log (max (‖x‖^2) (‖y‖^2))

/-- At power one the two signs have an exact quadratic average. -/
def fee (a T : ℝ) := if a = 1 then 0 else Real.exp (-a * Real.log T)

theorem fee_nonneg (a T : ℝ) : 0 ≤ fee a T := by
  unfold fee
  split <;> positivity

theorem peak_ratio (x : ℂ) {y : ℂ} (ny : y ≠ 0) :
    Real.log (max 1 (‖x/y‖^2)) = peak x y - level y := by
  have p := pow_pos (norm_pos_iff.mpr ny) 2
  have id : max 1 (‖x/y‖^2) = max (‖x‖^2) (‖y‖^2) / ‖y‖^2 := by
    rw [norm_div,div_pow,← max_div_div_right p.le,div_self p.ne',max_comm]
  rw [id,Real.log_div (p.trans_le (le_max_right ..)).ne' p.ne']
  rfl

theorem pair {a T : ℝ} (x : ℂ) {y : ℂ} (ny : y ≠ 0) (ha : 0 < a) (hT : 0 < T) :
    factor (x/y)^a + factor (-(x/y))^a ≤
      Real.exp (a * (peak x y - level y) + (fee a T + T*gap (x^2) (y^2))) := by
  rw [← peak_ratio x ny]
  by_cases one : a = 1
  · subst a
    rw [Real.rpow_one,Real.rpow_one,one_mul]
    refine le_trans ?_ (Real.exp_le_exp.mpr (le_add_of_nonneg_right
      (add_nonneg (fee_nonneg ..) (mul_nonneg hT.le (gap_nonneg ..)))))
    rw [Real.exp_log (zero_lt_one.trans_le (le_max_left ..))]
    have eq (z : ℂ) : factor z + factor (-z) = (1+‖z‖^2)/2 := by
      rw [factor,factor,← sub_eq_add_neg,Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,
        Complex.normSq_add,Complex.normSq_sub,Complex.normSq_one]
      ring
    rw [eq]
    linarith only [le_max_left 1 (‖x/y‖^2),le_max_right 1 (‖x/y‖^2)]
  simpa only [fee,if_neg one] using edge_peak (x := x) ny ha hT

private theorem mean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    max (x^2) (y^2) * Real.exp (-(2*(|x^2-y^2| / max (x^2) (y^2)))) ≤
      ((x+y)/2)^2 := by
  let M := max (x^2) (y^2)
  let b := 1 - |x^2-y^2| / M / 2
  have pm : 0 < M := (sq_pos_of_pos hx).trans_le (le_max_left ..)
  have he : |x^2-y^2| ≤ M := abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (sq_nonneg _)).trans (le_max_left ..),
      (sub_le_self _ (sq_nonneg _)).trans (le_max_right ..)⟩
  have lo : 1/2 ≤ b := by unfold b; linarith only [(div_le_one pm).mpr he]
  have hi : b ≤ 1 := by unfold b; exact sub_le_self _ (by positivity)
  have log := Real.one_sub_inv_le_log_of_pos (show 0 < b by linarith)
  have le : -(|x^2-y^2| / M) ≤ Real.log b := by
    refine le_trans ?_ log
    rw [show -(|x^2-y^2| / M) = 2*b-2 by unfold b; ring]
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ (by linarith : 0 < b)]
    nlinarith
  have eq : M * b = (x^2+y^2)/2 := by
    unfold b
    rw [mul_sub,mul_one,← mul_div_assoc,mul_div_cancel₀ _ pm.ne']
    rcases le_total (x^2) (y^2) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),show M = _ from max_eq_right h]; ring
    rw [abs_of_nonneg (sub_nonneg.mpr h),show M = _ from max_eq_left h]; ring
  have le' : M * b ≤ max x y * ((x+y)/2) := by
    rw [eq]
    nlinarith [mul_le_mul_of_nonneg_right (le_max_left x y) hx.le,
      mul_le_mul_of_nonneg_right (le_max_right x y) hy.le]
  have id : (max x y)^2 = M := by
    rcases le_total x y with h|h
    · rw [max_eq_right h]; exact (max_eq_right (pow_le_pow_left₀ hx.le h _)).symm
    rw [max_eq_left h]; exact (max_eq_left (pow_le_pow_left₀ hy.le h _)).symm
  have hb : 0 ≤ b := by linarith
  have cmp := pow_le_pow_left₀ (mul_nonneg pm.le hb) le' 2
  rw [mul_pow,mul_pow,id,sq M,mul_assoc] at cmp
  have bound := le_of_mul_le_mul_left cmp pm
  refine le_trans (mul_le_mul_of_nonneg_left ?_ pm.le) bound
  rw [← Real.exp_log (pow_pos (by linarith : 0 < b) 2),Real.exp_le_exp,Real.log_pow]
  push_cast
  change -(2 * (|x^2-y^2| / M)) ≤ _
  linarith

/-- On the positive sheet the loss is bounded by relative change,
even at an edge with one arbitrarily deep endpoint. -/
theorem real_edge {a x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) :
    Real.exp (a * (peak x y - level y - 2 * gap ((x:ℂ)^2) ((y:ℂ)^2))) ≤
      factor ((x:ℂ)/y)^a := by
  have ny : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [← peak_ratio _ ny,mul_comm a,Real.exp_mul,sub_eq_add_neg,Real.exp_add,
    Real.exp_log (zero_lt_one.trans_le (le_max_left ..))]
  apply Real.rpow_le_rpow (by positivity) _ ha.le
  rw [gap,factor,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_sub,
    ← Complex.ofReal_div,← Complex.ofReal_one,← Complex.ofReal_add]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1+x/y),
    abs_of_pos (div_pos hx hy),abs_of_nonneg (sq_nonneg x),abs_of_nonneg (sq_nonneg y)]
  rw [div_pow,show max 1 (x^2/y^2) = max (x^2) (y^2) / y^2 by
    rw [← max_div_div_right (sq_nonneg y),div_self (by positivity : y^2 ≠ 0),max_comm]]
  have h := mean hx hy
  field_simp
  rw [mul_div_assoc (2:ℝ)]
  linarith only [h]

end
end Max.Hypotheses.PolyMax.Annulus.Sample
