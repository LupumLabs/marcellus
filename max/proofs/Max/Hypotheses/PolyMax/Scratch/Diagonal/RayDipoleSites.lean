import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleTest

/-! # Four distinct physical sites with a degenerating opposite pair

Use two unit-circle poles a(3,−4,0)/5 ± u(4,3,0)/5 with charges −1,+1.
Their separation is 2u. The two axial poles have different radii and
cancel their Jacobians at the origin while supplying a small axial field.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleSites

open Electrostatics RaySplit

set_option autoImplicit false
noncomputable section

def sites (a u : ℝ) : Fin 4 → Space :=
  ![!₂[(3*a+4*u)/5,(-4*a+3*u)/5,0],
    !₂[(3*a-4*u)/5,(-4*a-3*u)/5,0],
    !₂[0,0,-8],!₂[0,0,-16]]

def charges (u : ℝ) : Fin 4 → ℝ := ![-1,1,-u/128,u/16]

def radii : Fin 4 → ℝ := ![1,1,8,16]

structure Shape (a u : ℝ) : Prop where
  a_pos : 0 < a
  u_pos : 0 < u
  circle : a^2 + u^2 = 1

variable {a u : ℝ}

theorem live (h : Shape a u) (i : Fin 4) : charges u i ≠ 0 := by
  have := h.u_pos
  fin_cases i <;> norm_num [charges] <;> positivity

theorem nonneutral (h : Shape a u) : (∑ i, charges u i) ≠ 0 := by
  rw [Fin.sum_univ_four]
  change (-1:ℝ)+1+ -u/128+u/16 ≠ 0
  linarith only [h.u_pos]

theorem norm (h : Shape a u) (i : Fin 4) : ‖sites a u i‖ = radii i := by
  have nn : 0 ≤ radii i := by fin_cases i <;> norm_num [radii]
  apply (sq_eq_sq₀ (norm_nonneg _) nn).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  fin_cases i <;> norm_num [sites,radii,Matrix.cons_val_two,div_pow,sq_abs] <;>
    linear_combination h.circle

theorem length (h : Shape a u) (i : Fin 4) : dist 0 (sites a u i) = radii i := by
  rw [dist_zero_left,norm h]

theorem first (h : Shape a u) (i : Fin 4) : 1 ≤ dist 0 (sites a u i) := by
  rw [length h]
  fin_cases i <;> norm_num [radii]

theorem away (h : Shape a u) (i : Fin 4) : (0:Space) ≠ sites a u i :=
  dist_pos.mp (zero_lt_one.trans_le (first h i))

theorem separation (h : Shape a u) : dist (sites a u 0) (sites a u 1) = 2*u := by
  have := h.u_pos
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  norm_num [sites,Matrix.cons_val_two]
  ring

theorem injective (h : Shape a u) : Function.Injective (sites a u) := by
  intro i j eq
  have same := congrArg Norm.norm eq
  rw [norm h,norm h] at same
  have ne : sites a u 0 ≠ sites a u 1 := dist_pos.mp (by
    rw [separation h]
    exact mul_pos (by norm_num) h.u_pos)
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim | norm_num [radii] at same

theorem distance (h : Shape a u) (j : Fin 4) :
    radii j - 1 ≤ dist (sites a u 0) (sites a u j) := by
  have le := dist_triangle (0:Space) (sites a u 0) (sites a u j)
  rw [length h,length h] at le
  rw [sub_le_iff_le_add,add_comm]
  exact le

theorem layout (h : Shape a u) : Layout (sites a u) 0 (sites a u 0) {0,1} := by
  refine ⟨dist_pos.mpr (away h 0),?_,?_,?_⟩
  · intro i
    rw [length h]
    exact first h i
  · intro j hj
    rw [length h,show radii 0 = 1 from rfl]
    rcases Finset.mem_insert.mp hj with rfl|m
    · norm_num
    rw [Finset.mem_singleton.mp m,separation h]
    nlinarith only [h.circle,sq_nonneg a]
  intro j hj
  have low := distance h j
  rw [length h]
  fin_cases j <;> simp at hj
  · change 4*1 < _
    change 8-1 ≤ _ at low
    linarith only [low]
  change 4*1 < _
  change 16-1 ≤ _ at low
  linarith only [low]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleSites
