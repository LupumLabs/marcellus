import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticTensor
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatKernel

/-! # The cubic coefficient of the inverse-square field

The scalar expansion of the inverse cube gives a fourth-order
remainder in the signed moment norm. Multiplication by u+r w then
identifies exactly the vector atom used in the quartic plane theorem.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticKernel

open Finset Conditioned.InvCube BranchFlatMoment BranchFlatCost BranchFlatSeries
open BranchFlatKernel BranchQuarticTensor
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {u : Space} {r : ℝ}

theorem four (x : ℝ) : truncation 4 x = 1 + 3/2*x + 15/8*x^2 + 35/16*x^3 := by
  have c : coeff 3 = 35/16 := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (3/2 : ℝ) 3
    simp only [ascPochhammer_succ_right,Polynomial.smeval_mul,Polynomial.smeval_add,
      Polynomial.smeval_natCast] at h
    norm_num [Nat.factorial,Polynomial.smeval_X,nsmul_eq_mul] at h
    unfold coeff
    linarith
  rw [truncation,sum_range_succ,c,← truncation,first_three]

private def residual (u w : Space) (r : ℝ) :=
  value (arg u w r) - 1 + 3*r*⟪u,w⟫ - r^2*((15/2)*⟪u,w⟫^2 - (3/2)*‖w‖^2)

private def cubic (u w : Space) :=
  (15/2)*⟪u,w⟫*‖w‖^2 - (35/2)*⟪u,w⟫^3

private theorem third (box : UnitBox v) (unit : ‖u‖ = 1) (hr : 0 ≤ r) (tiny : 32*r ≤ 1) :
    Cost v (fun i => residual u (v i) r - r^3*cubic u (v i)) (900000*r^4) := by
  have a := tail_cost 4 box (arg_cost v unit hr tiny) hr tiny
  have x := inner_cost v unit.le
  have y := norm_cost v
  have b := (y.pow 2).scale (15/8*r^4)
  have c := ((x.pow 2).mul y).scale (105/4*r^4)
  have d := (x.mul (y.pow 2)).scale (105/8*r^5)
  have e := (y.pow 3).scale (35/16*r^6)
  refine (((((a.add b).sub c).sub d).sub e).mono ?_).congr ?_
  · rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    linarith only [pow_nonneg hr 4,mul_le_mul_of_nonneg_right tiny (pow_nonneg hr 4),
      mul_le_mul_of_nonneg_right tiny (pow_nonneg hr 5)]
  intro i
  rw [four,residual,cubic,arg]
  ring

private theorem second (box : UnitBox v) (unit : ‖u‖ = 1) (hr : 0 ≤ r) (tiny : 32*r ≤ 1) :
    Cost v (fun i => residual u (v i) r) (65536*r^3) := by
  have x := inner_cost v unit.le
  have a := (x.mul (norm_cost v)).scale (15/2*r^3)
  have b := (x.pow 3).scale (35/2*r^3)
  refine (((third box unit hr tiny).add (a.sub b)).mono ?_).congr ?_
  · rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    linarith only [pow_nonneg hr 3,mul_le_mul_of_nonneg_right tiny (pow_nonneg hr 3)]
  intro i
  unfold cubic
  ring

theorem remainder (box : UnitBox v) (unit : ‖u‖ = 1) (hr : 0 ≤ r) (tiny : 32*r ≤ 1)
    (j : Fin 3) :
    Cost v (fun i => value (arg u (v i) r) * (u j + r * v i j) - u j -
      r * linear u (v i) j - r^2 * quad u (v i) j - r^3 * atom u (v i) j) (2^20*r^4) := by
  have a := (third box unit hr tiny).scale (u j)
  have b := ((second box unit hr tiny).mul (coord v j)).scale r
  refine ((a.add b).mono ?_).congr ?_
  · rw [abs_of_nonneg hr]
    linarith only [mul_le_mul_of_nonneg_right (coordinate unit.le j) (pow_nonneg hr 4),
      pow_nonneg hr 4]
  intro i
  simp only [residual,cubic,linear,quad,atom,PiLp.sub_apply,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticKernel
