import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplaySites

/-! # The full three-dimensional derivative on the test axis

The demanded charge is a single real function. At every point of
the tested interval, the physical derivative at a fixed charge is
diagonal with the entries below. The central critical point has one
zero eigenvalue and two transverse eigenvalues of opposite signs.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayAxis

open Electrostatics ReplaySites

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def background (s : ℝ) := (1/4)/(s+1/2)^2 + 6*s/radius s^3

def demand (s : ℝ) := (1-s)^2 * background s

def base (s u : ℝ) := u/(1-s)^3 + (1/4)/(s+1/2)^3

def axial (s u : ℝ) := -2 * base s u + 6/radius s^3 - 18*s^2/radius s^5

def side (s u : ℝ) := base s u + 6/radius s^3 - 18/radius s^5

def normal (s u : ℝ) := base s u + 6/radius s^3

variable {s : ℝ}

theorem force (h : Inside s) (u : ℝ) :
    field p (q u) (point s) = point (background s - u/(1-s)^2) := by
  have a : 0 < 1-s := sub_pos.mpr h.2
  have b : 0 < s+1/2 := by linarith [h.1]
  have d := radius_pos s
  rw [field,Fin.sum_univ_four]
  simp only [weight,distance h]
  ext i
  fin_cases i <;> norm_num [point,p,q,gaps,background]
  field_simp
  ring

theorem root (h : Inside s) : Equilibrium p (q (demand s)) (point s) := by
  have ne : 1-s ≠ 0 := (sub_pos.mpr h.2).ne'
  refine ⟨off h,?_⟩
  rw [force h,demand,mul_div_cancel_left₀ _ (pow_ne_zero _ ne),sub_self,zero]

theorem derivative (h : Inside s) (u : ℝ) (v : Space) :
    jacobian p (q u) (point s) v =
      !₂[axial s u * v 0,side s u * v 1,normal s u * v 2] := by
  have a : 0 < 1-s := sub_pos.mpr h.2
  have b : 0 < s+1/2 := by linarith [h.1]
  have d := radius_pos s
  rw [jacobian_apply,Fin.sum_univ_four]
  simp only [distance h]
  ext i
  fin_cases i <;> norm_num [point,p,q,gaps,axial,side,normal,base,PiLp.inner_apply,
    Fin.sum_univ_three] <;> field_simp <;> ring!

theorem center : demand 0 = 1 ∧ axial 0 1 = 0 ∧ side 0 1 = -9 ∧ normal 0 1 = 9 := by
  norm_num [demand,background,radius,axial,side,normal,base]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayAxis
