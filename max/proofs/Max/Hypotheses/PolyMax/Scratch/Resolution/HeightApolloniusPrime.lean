import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBisector
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! # A prime factor for a distinguished distance class

In a transverse direction the normalized squared distance has a
positive constant and a positive quadratic term, with no linear term.
Any other numerator it divides has the same leading coefficient,
because both have the same nonzero constant and degree at most two.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPrime

open HeightApolloniusCurve Polynomial
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {v u w : Space}

theorem zero_eval (u : Space) (hv : v ≠ 0) : (den v u).eval 0 ≠ 0 := by
  rw [den_eval,zero_smul,add_zero]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr hv)

theorem live (u : Space) (hv : v ≠ 0) : den v u ≠ 0 :=
  fun e => zero_eval u hv (by rw [e,eval_zero])

theorem even (h : ⟪u,v⟫ = 0) :
    den v u = C (‖v‖^2) + C (‖u‖^2)*X^2 := by
  apply Polynomial.funext
  intro t
  rw [den_eval,norm_add_sq_real,real_inner_smul_right,real_inner_comm u v,h]
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem degree (hu : u ≠ 0) (h : ⟪u,v⟫ = 0) : (den v u).natDegree = 2 := by
  have d : (C (‖u‖^2) * (X:ℝ[X])^2).natDegree = 2 := by
    rw [natDegree_C_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hu)),natDegree_X_pow]
  rw [even h,natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_C,d]; decide),d]

theorem prime (hv : v ≠ 0) (hu : u ≠ 0) (h : ⟪u,v⟫ = 0) : Prime (den v u) := by
  refine Irreducible.prime (irreducible_of_degree_le_three_of_not_isRoot
    (by rw [degree hu h]; decide) ?_)
  intro t
  rw [IsRoot,even h,eval_add,eval_mul,eval_C,eval_C,eval_pow,eval_X]
  have vp := norm_pos_iff.mpr hv
  exact ne_of_gt (by positivity)

theorem leading (hv : v ≠ 0) (hu : u ≠ 0) (h : ⟪u,v⟫ = 0)
    (d : den v u ∣ den v w) : ‖u‖^2 = ‖w‖^2 := by
  obtain ⟨f,eq⟩ := d
  have fn : f ≠ 0 := fun z => live w hv (by rw [eq,z,mul_zero])
  have le := den_degree v w
  rw [eq,natDegree_mul (live u hv) fn,degree hu h] at le
  have deg := eq_C_of_natDegree_eq_zero (show f.natDegree = 0 by omega)
  rw [deg] at eq
  have e := congrArg (Polynomial.eval 0) eq
  rw [eval_mul,eval_C,den_eval,den_eval,zero_smul,zero_smul,add_zero] at e
  have one : f.coeff 0 = 1 := mul_left_cancel₀
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)) (by rw [← e,mul_one])
  rw [one,map_one,mul_one] at eq
  have a := congrArg (Polynomial.eval 1) eq
  have b := congrArg (Polynomial.eval (-1)) eq
  rw [den_eval,den_eval,one_smul,one_smul,norm_add_sq_real,norm_add_sq_real] at a
  rw [den_eval,den_eval,neg_one_smul,neg_one_smul,← sub_eq_add_neg,← sub_eq_add_neg,
    norm_sub_sq_real,norm_sub_sq_real] at b
  linarith only [a,b]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPrime
