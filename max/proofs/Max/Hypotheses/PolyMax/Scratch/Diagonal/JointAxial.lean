import Max.Hypotheses.PolyMax.Cauchy.Positive

/-! # Positive two-site checks for vanishing signed moments

Place two charges on opposite rays, at distances one and r.
The inverse-square relation makes the origin a regular equilibrium
for every r > 0. Exact distance identities test each proposed gauge.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAxial

open Electrostatics

set_option autoImplicit false
noncomputable section

def e : Space := !₂[1,0,0]
def p (r : ℝ) : Fin 2 → Space := ![e,(-r) • e]
def q (r : ℝ) : Fin 2 → ℝ := ![1,r^2]

variable {r : ℝ}

theorem unit : ‖e‖ = 1 := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
  norm_num [e]
  rfl

theorem left (r : ℝ) : dist 0 (p r 0) = 1 := by
  rw [dist_zero_left]
  exact unit

theorem right (hr : 0 < r) : dist 0 (p r 1) = r := by
  rw [dist_zero_left]
  change ‖(-r) • e‖ = r
  rw [norm_smul,unit,mul_one,Real.norm_eq_abs,abs_neg,abs_of_pos hr]

theorem apart (hr : 0 < r) : dist (p r 0) (p r 1) = 1+r := by
  have eq : p r 0 - p r 1 = (1+r) • e := by
    change e - (-r) • e = _
    rw [neg_smul,sub_neg_eq_add,add_smul,one_smul]
  rw [dist_eq_norm,eq,norm_smul,unit,mul_one,Real.norm_eq_abs,abs_of_pos (by positivity)]

theorem root (hr : 0 < r) : Nondegenerate (p r) (q r) 0 := by
  have nz := norm_ne_zero_iff.mp (unit ▸ one_ne_zero : ‖e‖ ≠ 0)
  apply Cauchy.positive_nondegenerate (b := ![1,-r]) (o := 0) (u := e)
    (fun i => by fin_cases i <;> simp [p,Axial.point]) nz
    (fun i => by fin_cases i <;> simp [q]
                 positivity)
  constructor
  · intro i
    apply dist_pos.mp
    fin_cases i
    · exact lt_of_lt_of_eq zero_lt_one (left r).symm
    · exact lt_of_lt_of_eq hr (right hr).symm
  rw [field,Fin.sum_univ_two,weight,weight,left,right hr]
  change ((1:ℝ) / 1^3) • (0-e) + (r^2/r^3) • (0-(-r) • e) = 0
  rw [one_pow,div_one,one_smul,zero_sub,zero_sub,neg_smul,neg_neg,smul_smul]
  rw [show r^2/r^3*r = 1 by field_simp,one_smul,neg_add_cancel]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAxial
