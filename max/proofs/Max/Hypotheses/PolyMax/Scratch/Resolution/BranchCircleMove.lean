import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleInverse

/-! # Physical field derivative for a moving array and observation

The observer term is the usual fixed-charge spatial derivative.
Each other term uses the observer fixed at its reference location,
with an independent signed displacement and charge velocity.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleMove

open Electrostatics BranchCircleInverse Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x a v w : Space}
  {y : ℝ → Space}

def atom (a : Space) (c : ℝ) (x w b : Space) (f : ℝ) :=
  f / dist x a ^ 3 * ⟪w,x-a⟫ - c / dist x a ^ 3 * ⟪w,b⟫ +
    3*c / dist x a ^ 5 * ⟪x-a,b⟫ * ⟪w,x-a⟫

def motion (p : Fin n → Space) (q : Fin n → ℝ) (x w : Space) (v : Data n) :=
  ∑ i, atom (p i) (q i) x w (v.1 i) (v.2 i)

private theorem single (off : x ≠ a) (eq : y 0 = x) (dy : HasDerivAt y v 0)
    (c : ℝ) (w b : Space) (f : ℝ) :
    HasDerivAt (fun s => (c + s*f) / dist (y s) (a+s • b) ^ 3 * ⟪w,y s-(a+s • b)⟫)
      ((c / dist x a ^ 3 * ⟪w,v⟫ - 3*c / dist x a ^ 5 * ⟪x-a,v⟫ * ⟪w,x-a⟫) +
        atom a c x w b f) 0 := by
  have d : HasDerivAt (fun s : ℝ => y s-(a+s • b)) (v-b) 0 := by
    simpa only [one_smul] using! dy.fun_sub (((hasDerivAt_id' 0).smul_const b).const_add a)
  have g : HasDerivAt (fun s => dist (y s) (a+s • b)) (⟪x-a,v-b⟫ / dist x a) 0 := by
    have h := d.norm_sq.sqrt (by
      simpa only [eq,zero_smul,add_zero] using
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr off)))
    simp only [eq,zero_smul,add_zero,← dist_eq_norm,Real.sqrt_sq dist_nonneg] at h
    exact h.congr_deriv (by rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)])
  have hc := ((hasDerivAt_id' (0:ℝ)).mul_const f).const_add c
  have pos := (dist_ne_zero.mpr off)
  have h := (hc.fun_div (g.fun_pow 3) (by
    simpa only [eq,zero_smul,add_zero] using
      (pow_ne_zero 3 pos))).fun_mul ((hasDerivAt_const 0 w).inner ℝ d)
  apply h.congr_deriv
  simp only [eq,zero_smul,add_zero,zero_mul,one_mul,inner_zero_left,atom,
    inner_sub_right]
  norm_num
  field_simp
  ring

theorem derivative (off : ∀ i, x ≠ p i) (eq : y 0 = x) (dy : HasDerivAt y v 0)
    (q : Fin n → ℝ) (w : Space) (d : Data n) :
    HasDerivAt (fun s : ℝ => ⟪w,field (p+s • d.1) (q+s • d.2) (y s)⟫)
      (⟪w,fderiv ℝ (field p q) x v⟫ + motion p q x w d) 0 := by
  simp only [field,inner_sum,real_inner_smul_right,weight,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  have h := HasDerivAt.fun_sum (u := univ) fun i _ => single (off i) eq dy (q i) w (d.1 i) (d.2 i)
  simp only [sum_add_distrib] at h
  exact h.congr_deriv (by
    rw [fderiv_field off,jacobian_apply,inner_sum]
    simp only [inner_sub_right,real_inner_smul_right,motion])

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleMove
