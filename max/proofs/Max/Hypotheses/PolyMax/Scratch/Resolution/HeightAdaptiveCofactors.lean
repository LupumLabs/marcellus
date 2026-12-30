import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveConic

/-! # The first three coefficients recover the component moments

Only three powers of the conic parameter enter. The second coefficient
supplies the trace correction because the third frame coordinate squared
is one minus the squared modulus of the two-dimensional coordinate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveCofactors

open Complex Angular Polynomial HeightAdaptiveConic Finset
open scoped RealInnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

variable (F : Frame) (y b : Space)

def quadratic : ℂ[X] :=
  C (base F y) + C (2*(⟪F.w,y⟫:ℂ))*X - C (conj (base F y))*X^2

theorem evaluate (ζ : ℂ) : (quadratic F y).eval ζ =
    ((1+‖ζ‖^2:ℝ):ℂ)*(direction F ζ).coord y := by
  rw [← project]
  simp only [quadratic,eval_sub,eval_add,eval_C,eval_mul,eval_X,eval_pow]
  ring

theorem zero (k : ℕ) : ((quadratic F y)^k).coeff 0 = base F y ^ k := by
  rw [coeff_zero_eq_eval_zero,eval_pow]
  simp [quadratic]

theorem step (k j : ℕ) : (quadratic F y^(k+1)).coeff (j+1) =
    base F y * (quadratic F y^k).coeff (j+1) +
    2*(⟪F.w,y⟫:ℂ) * (quadratic F y^k).coeff j -
    if 2 ≤ j+1 then conj (base F y) * (quadratic F y^k).coeff (j+1-2) else 0 := by
  rw [pow_succ',show ∀ p : ℂ[X], quadratic F y * p =
    C (base F y)*p + C (2*(⟪F.w,y⟫:ℂ))*p*X - C (conj (base F y))*p*X^2 from
      fun p => by unfold quadratic; ring]
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_mul_X,coeff_mul_X_pow']

theorem one (k : ℕ) : (quadratic F y^(k+1)).coeff 1 =
    2*((k:ℂ)+1)*(⟪F.w,y⟫:ℂ)*base F y^k := by
  induction k with
  | zero => simp [quadratic,coeff_mul_X_pow']
  | succ k h =>
    rw [step F y (k+1) 0,zero,h]
    norm_num
    ring

theorem two (k : ℕ) : (quadratic F y^(k+1)).coeff 2 =
    ((k:ℂ)+1)*(-(conj (base F y))*base F y^k +
      2*k*(⟪F.w,y⟫:ℂ)^2*base F y^(k-1)) := by
  induction k with
  | zero => simp [quadratic,coeff_mul_X_pow']
  | succ k h =>
    rw [step F y (k+1) 1,one,h,show 1+1 = 2 from rfl,if_pos (by decide),
      show 2-2 = 0 from rfl,zero]
    cases k <;> norm_num [pow_succ] <;> ring

def component (k : ℕ) :=
  (2*(k:ℂ)+1)*⟪b,y⟫*base F y^k - k*base F b*base F y^(k-1)

def combine (k : ℕ) (P : ℂ[X]) :=
  ((k:ℂ)+1)*(2*k+1)*conj (base F b)*P.coeff 0 +
    (2*k+1)*⟪F.w,b⟫*P.coeff 1 - base F b*P.coeff 2

theorem dot :
    2*(⟪b,y⟫:ℂ) = conj (base F b)*base F y + base F b*conj (base F y) +
      2*⟪F.w,b⟫*⟪F.w,y⟫ := by
  conv => lhs; rw [← resolve F b]
  simp only [combination,inner_add_left,real_inner_smul_left,base]
  apply Complex.ext <;> simp <;> ring

theorem shell (unit : ‖y‖ = 1) : conj (base F y)*base F y + (⟪F.w,y⟫:ℂ)^2 = 1 := by
  have h := dot F y y
  rw [real_inner_self_eq_norm_sq,unit,one_pow,ofReal_one] at h
  linear_combination -h/2

theorem recover (unit : ‖y‖ = 1) (k : ℕ) :
    2*((k:ℂ)+1)*component F y b k = combine F b k (quadratic F y^(k+1)) := by
  rw [component,combine,zero,one,two]
  cases k with
  | zero =>
    norm_num
    linear_combination dot F y b
  | succ k =>
    rw [Nat.succ_sub_one,Nat.cast_succ,pow_succ _ (k+1),pow_succ _ k]
    linear_combination
      ((k:ℂ)+2)*(2*(k+1)+1)*base F y^k*base F y*(dot F y b) +
      2*((k:ℂ)+2)*(k+1)*base F b*base F y^k*(shell F y unit)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveCofactors
