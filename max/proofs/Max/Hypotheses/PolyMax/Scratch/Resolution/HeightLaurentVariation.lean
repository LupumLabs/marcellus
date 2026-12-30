import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentIsolation

/-! # Controlling the variation of a divided difference

For an exterior source, the error in the field divided by the axial
parameter is controlled by the variation of the secant anchored at
the centre. This avoids dividing a uniform Taylor error by the
smallest radius in a long annulus.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentVariation

open BranchFlatMoment BranchFlatCost BranchFlatKernel BranchFlatSeries
open HeightMomentRadial HeightMomentKernel Conditioned.InvCube

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {z : ι → ℝ} {r : ℝ} {u : Space}

private theorem tail {x : ℝ} (lt : |x| < 1) :
    HasSum (fun j => coeff (j+2) * x^(j+1)) (shift x - 3/2) := by
  by_cases zero : x = 0
  · subst x
    simp [origin]
  have eq : shift x - 3/2 = (value x - truncation 2 x)/x := by
    rw [first_two,shift,if_neg zero]
    field_simp
    ring
  rw [eq]
  have h := (tail_abs 2 lt).div_const x
  simpa only [pow_succ,← mul_assoc,mul_div_cancel_right₀ _ zero] using h

theorem shift_cost (box : UnitBox v) (hz : Cost v z (9*r)) (rp : 0 < r) (tiny : 32*r ≤ 1) :
    Cost v (fun i => shift (z i) - 3/2) (288*r) := by
  have term (j : ℕ) : Cost v (fun i => coeff (j+2) * (z i)^(j+1))
      (coeff (j+2) * (9*r)^(j+1)) := by
    simpa only [abs_of_pos (coeff_pos _)] using (hz.pow (j+1)).scale (coeff (j+2))
  have lt : 9*r < 1 := by linarith
  have pos : 0 < 9*r := by positivity
  have center := tail (x := 9*r) (by rw [abs_of_pos pos]; exact lt)
  refine (series term (fun i => tail ((hz.point box i).trans_lt lt)) center).mono ?_
  let a : Unit → Space := fun _ => 0
  have unit : UnitBox a := by intro i j; simp [a]
  have price := (tail_cost 2 unit ((constant (9*r) a).mono (abs_of_pos pos).le) rp.le tiny).point
    unit ()
  rw [first_two] at price
  have eq := identity (9*r)
  apply le_of_mul_le_mul_right _ pos
  linarith only [eq,(abs_le.mp price).2]

theorem variation (box : UnitBox v) (unit : ‖u‖ = 1) (rp : 0 < r) (tiny : 32*r ≤ 1)
    (j k : Fin 3) :
    Cost v (fun i => entry u (v i) r j k - entry u 0 r j k) (1024*r) := by
  have hz := arg_cost v unit rp.le tiny
  have val : Cost v (fun i => value (arg u (v i) r) - 1) (144*r) := by
    simpa only [truncation,Finset.sum_range_one,coeff,pow_zero,mul_one,
      Ring.multichoose_zero_right,one_mul,pow_one,show (18:ℝ)*r*8 = 144*r by ring]
      using tail_cost 1 box hz rp.le tiny
  have sh := shift_cost box hz rp tiny
  have full := HeightMomentRadial.second box (hz.mono (by linarith))
  have d := val.scale (if j = k then 1 else 0)
  have a := sh.scale (2*u k)
  have b := ((coord v k).scale r).mul full
  refine ((d.sub ((a.add b).scale (u j))).mono ?_).congr ?_
  · have diag : |if j = k then (1:ℝ) else 0| ≤ 1 := by split <;> norm_num
    have first := mul_le_mul_of_nonneg_right diag (by positivity : 0 ≤ 144*r)
    have last := mul_le_of_le_one_left (add_nonneg a.pos b.pos) (coordinate unit.le j)
    have mid := mul_le_mul_of_nonneg_right (coordinate unit.le k)
      (by positivity : (0:ℝ) ≤ 576*r)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos rp] at last ⊢
    linarith only [first,last,mid,rp]
  intro i
  rw [anchor,entry]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentVariation
