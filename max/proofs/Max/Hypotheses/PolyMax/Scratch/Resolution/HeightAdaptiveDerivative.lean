import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveOrder

/-! # The exact coefficients of the inverse radius on a line

Set Yₖ(v) = Aₖ(⟪v,e⟫/‖v‖) / ‖v‖^(k+1), with e a unit vector.
Differentiation along e gives (k+1) Yₖ₊₁. The three-term recurrence
lets us differentiate the field at arbitrary order without assuming
a power series bound or convergence beyond the nearest pole.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDerivative

open HeightAdaptiveOrder
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def term (k : ℕ) (e v : Space) := poly k (⟪v,e⟫/‖v‖) / ‖v‖^(k+1)

theorem first (e v : Space) : term 1 e v = -⟪v,e⟫/‖v‖^3 := by
  simp only [term,poly,div_eq_mul_inv,← inv_pow]
  ring

theorem recurrence (k : ℕ) (e v : Space) :
    term (k+2) e v =
      -((2*(k:ℝ)+3)*(⟪v,e⟫*term (k+1) e v) + (k+1:ℝ)*term k e v) /
        (((k:ℝ)+2)*‖v‖^2) := by
  by_cases h : v = 0
  · simp [h,term]
  have pos := norm_pos_iff.mpr h
  simp only [term,poly,pow_succ]
  field_simp

private theorem step {a b f z r k : ℝ} (p : 0 < r) (hk : 0 ≤ k)
    (eq : f = -((2*k+3)*(z*b) + (k+1)*a) / ((k+2)*r)) :
    (-((2*k+3)*(1*b + z*((k+2)*f)) + (k+1)*((k+1)*b)) * ((k+2)*r) -
      -((2*k+3)*(z*b) + (k+1)*a) * ((k+2)*(2*z))) / ((k+2)*r)^2 =
    (k+3)*(-((2*(k+1)+3)*(z*f) + (k+1+1)*b) / ((k+1+2)*r)) := by
  rw [eq]
  field_simp
  ring

variable {v : ℝ → Space} {e : Space} {t : ℝ}

theorem norm_derivative (dv : HasDerivAt v e t) (off : v t ≠ 0) :
    HasDerivAt (fun s => ‖v s‖) (⟪v t,e⟫ / ‖v t‖) t := by
  have pos := norm_pos_iff.mpr off
  have h := dv.norm_sq.sqrt (pow_ne_zero 2 pos.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  exact h.congr_deriv (by field_simp)

theorem derivative (dv : HasDerivAt v e t) (off : v t ≠ 0) (unit : ‖e‖ = 1) (k : ℕ) :
    HasDerivAt (fun s => term k e (v s)) (((k:ℝ)+1)*term (k+1) e (v t)) t := by
  have pos := norm_pos_iff.mpr off
  have dz : HasDerivAt (fun s => ⟪v s,e⟫) 1 t := by
    simpa only [inner_zero_right,real_inner_self_eq_norm_sq,unit,one_pow,zero_add]
      using dv.inner ℝ (hasDerivAt_const t e)
  have dr := norm_derivative dv off
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [show 0+1 = (1:ℕ) by rfl,first,Nat.cast_zero,zero_add,one_mul]
    simp only [term,poly,zero_add,pow_one,one_div]
    exact (dr.inv pos.ne').congr_deriv (by field_simp)
  | one =>
    simp only [first,Nat.cast_one]
    exact (dz.neg.div (dr.pow 3) (pow_ne_zero _ pos.ne')).congr_deriv (by
      rw [recurrence 0,first,term,poly]
      norm_num
      field_simp)
  | more k h g =>
    let A := (2*(k:ℝ)+3)
    let B := (k:ℝ)+1
    let C := (k:ℝ)+2
    have dc := (dv.norm_sq.const_mul C)
    have nz : C * ‖v t‖^2 ≠ 0 := by unfold C; positivity
    have dh := ((((dz.mul g).const_mul A).add (h.const_mul B)).neg.div dc nz)
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at dh ⊢
    rw [show (fun s => term (k+2) e (v s)) = _ from funext (fun s => recurrence k e (v s))]
    exact dh.congr_deriv (by
      rw [recurrence (k+1),Nat.cast_add,Nat.cast_one]
      simp only [A,B,C,Pi.mul_apply,Pi.add_apply,Pi.neg_apply]
      convert step (sq_pos_of_pos pos) (Nat.cast_nonneg k) (recurrence k e (v t)) using 1 <;>
        ring)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDerivative
