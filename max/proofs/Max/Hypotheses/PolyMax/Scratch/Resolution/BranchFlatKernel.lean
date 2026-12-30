import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatSeries

/-! # Moment bounds for the quadratic expansion of a single source

Use a signed measure on any finite unit-box sample w. For a unit
vector u and 0 ≤ r ≤ 1/32 expand (u+r w)/‖u+r w‖³ through order two.
Each coordinate of the remaining operator has cost at most 65536 r³.
The bound is independent of the sample size and of all separations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatKernel

open Finset Conditioned.InvCube BranchFlatMoment BranchFlatCost BranchFlatSeries
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {u : Space} {r : ℝ}

/-- Argument of the inverse-cube series. -/
def arg (u w : Space) (r : ℝ) := -2*r*⟪u,w⟫ - r^2*‖w‖^2

/-- Linear coefficient of the vector kernel. -/
def linear (u w : Space) := w - (3*⟪u,w⟫) • u

/-- Quadratic coefficient of the vector kernel. -/
def quad (u w : Space) := ((15/2)*⟪u,w⟫^2 - (3/2)*‖w‖^2) • u - (3*⟪u,w⟫) • w

theorem coordinate (unit : ‖u‖ ≤ 1) (j : Fin 3) : |u j| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le u j).trans unit

theorem inner_cost (v : ι → Space) (unit : ‖u‖ ≤ 1) :
    Cost v (fun i => ⟪u,v i⟫) 3 := by
  have h (j : Fin 3) : Cost v (fun i => u j * v i j) 1 :=
    ((coord v j).scale (u j)).mono (by simpa using coordinate unit j)
  simpa only [PiLp.inner_apply,Real.inner_apply,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,mul_one] using total h

theorem norm_cost (v : ι → Space) : Cost v (fun i => ‖v i‖^2) 3 := by
  simpa only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one] using total (fun j => power v j 2)

theorem arg_cost (v : ι → Space) (unit : ‖u‖ = 1) (hr : 0 ≤ r) (tiny : 32*r ≤ 1) :
    Cost v (fun i => arg u (v i) r) (9*r) := by
  apply (((inner_cost v unit.le).scale (-2*r)).sub ((norm_cost v).scale (r^2))).mono
  rw [abs_of_nonpos (by linarith : -2*r ≤ 0),abs_of_nonneg (sq_nonneg r)]
  nlinarith

private theorem first (box : UnitBox v) (unit : ‖u‖ = 1) (hr : 0 ≤ r) (tiny : 32*r ≤ 1) :
    Cost v (fun i => value (arg u (v i) r) - 1 + 3*r*⟪u,v i⟫) (2600*r^2) := by
  have a := tail_cost 2 box (arg_cost v unit hr tiny) hr tiny
  have b := (norm_cost v).scale (3/2*r^2)
  refine ((a.sub b).mono ?_).congr ?_
  · rw [abs_of_nonneg (by positivity)]
    linarith only [sq_nonneg r]
  intro i
  rw [first_two,arg]
  ring

private theorem second (box : UnitBox v) (unit : ‖u‖ = 1) (hr : 0 ≤ r) (tiny : 32*r ≤ 1) :
    Cost v (fun i => value (arg u (v i) r) - 1 + 3*r*⟪u,v i⟫ -
      r^2*((15/2)*⟪u,v i⟫^2 - (3/2)*‖v i‖^2)) (47000*r^3) := by
  have a := tail_cost 3 box (arg_cost v unit hr tiny) hr tiny
  have b := ((inner_cost v unit.le).mul (norm_cost v)).scale (15/2*r^3)
  have d := ((norm_cost v).pow 2).scale (15/8*r^4)
  refine (((a.add b).add d).mono ?_).congr ?_
  · rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    have le := mul_le_mul_of_nonneg_right tiny (pow_nonneg hr 3)
    linarith only [le,pow_nonneg hr 3]
  intro i
  rw [first_three,arg]
  ring

/-- The residual after subtracting the actual linear and quadratic coefficients. -/
theorem remainder (box : UnitBox v) (unit : ‖u‖ = 1) (hr : 0 ≤ r) (tiny : 32*r ≤ 1)
    (j : Fin 3) :
    Cost v (fun i => value (arg u (v i) r) * (u j + r * v i j) - u j -
      r * linear u (v i) j - r^2 * quad u (v i) j) (65536*r^3) := by
  have a := (second box unit hr tiny).scale (u j)
  have b := ((first box unit hr tiny).mul (coord v j)).scale r
  refine ((a.add b).mono ?_).congr ?_
  · rw [abs_of_nonneg hr]
    linarith only [mul_le_mul_of_nonneg_right (coordinate unit.le j) (pow_nonneg hr 3),
      pow_nonneg hr 3]
  intro i
  simp only [linear,quad,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem value_eq (unit : ‖u‖ = 1) (w : Space) (r : ℝ) :
    value (arg u w r) = 1 / ‖u + r • w‖^3 := by
  have eq : 1 - arg u w r = ‖u + r • w‖^2 := by
    rw [arg,norm_add_sq_real,unit,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_right]
    ring
  rw [value,eq,Real.sqrt_sq (norm_nonneg _)]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatKernel
