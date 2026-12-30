import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveCofactors

/-! # Cauchy bound on three coefficients of the null conic

On the circle of radius 1/√(k+1) the norm growth (1+|ζ|²)^(k+1)
costs at most three. Extracting either of the first two nonconstant
coefficients therefore costs at most 3(k+1).
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveCauchy

open Complex Angular Polynomial HeightAdaptiveConic HeightAdaptiveCofactors Finset
open scoped RealInnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {M : ℝ} {k : ℕ} {P : ℂ[X]}

theorem scaling (P : ℂ[X]) (s : ℂ) (j : ℕ) :
    (P.comp (C s * X)).coeff j = P.coeff j * s^j := by
  induction P using Polynomial.induction_on' with
  | add p q a b => rw [add_comp,coeff_add,a,b,coeff_add,add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp,C_comp,pow_comp,X_comp,mul_pow,
      ← mul_assoc,← map_pow,← map_mul,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,
      coeff_monomial,coeff_monomial]
    split <;> simp_all

theorem cauchy (mp : 0 ≤ M) (small : ∀ z : ℂ, ‖P.eval z‖ ≤ (1+‖z‖^2)^(k+1)*M)
    (j : ℕ) (hj : j ≤ 2) : ‖P.coeff j‖ ≤ 3*((k:ℝ)+1)*M := by
  let a := (k:ℝ)+1
  let r := Real.sqrt a⁻¹
  let Q := P.comp (C (r:ℂ) * X)
  have ap : 1 ≤ a := by unfold a; simp
  have p : 0 < a := by linarith
  have rp : 0 ≤ r := Real.sqrt_nonneg _
  have rs : r^2 = a⁻¹ := Real.sq_sqrt (by positivity)
  have one : r ≤ 1 := Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ ap)
  have growth : (1+r^2)^(k+1) ≤ 3 := by
    rw [rs,add_comm]
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp a⁻¹) (k+1)).trans ?_
    rw [← Real.exp_nat_mul,Nat.cast_succ,show ((k:ℝ)+1)*a⁻¹ = 1 from mul_inv_cancel₀ p.ne']
    exact Real.exp_one_lt_three.le
  have bd : ‖Q.coeff j‖ ≤ 3*M := by
    by_cases h : j ∈ Q.support
    · apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 3*M)).mp
      refine (single_le_sum (f := fun i => ‖Q.coeff i‖^2) (fun _ _ => sq_nonneg _) h).trans ?_
      rw [sum_sq_norm_coeff_eq_circleAverage]
      apply Real.circleAverage_mono_on_of_le_circle
        ((Q.continuous.norm.pow 2).continuousOn.circleIntegrable zero_le_one)
      intro ζ hz
      rw [show Q = _ from rfl,eval_comp,eval_mul,eval_C,eval_X]
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (small _).trans ?_
      rw [norm_mul,norm_real,Real.norm_of_nonneg rp,sphere_norm hz,mul_one]
      exact mul_le_mul_of_nonneg_right growth mp
    rw [notMem_support_iff.mp h,norm_zero]
    positivity
  rw [show Q = _ from rfl,scaling,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg rp] at bd
  have hr := pow_le_pow_of_le_one rp one hj
  rw [rs] at hr
  rw [mul_right_comm]
  exact (div_le_iff₀ p).mp (by rw [div_eq_mul_inv]; exact
    (mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans bd)

theorem estimate (mp : 0 ≤ M) (small : ∀ z : ℂ, ‖P.eval z‖ ≤ (1+‖z‖^2)^(k+1)*M)
    (F : Frame) {b : Space} (unit : ‖b‖ = 1) :
    ‖combine F b k P‖ ≤ 2*((k:ℝ)+1)*(4*((k:ℝ)+1)*M) := by
  have hz : ‖P.coeff 0‖ ≤ M := by simpa [coeff_zero_eq_eval_zero] using small 0
  have w : |⟪F.w,b⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans_eq (by rw [F.nw,unit,one_mul])
  let z : NullDirection := ⟨F.u,F.v,F.uv,F.nu.trans F.nv.symm⟩
  have u : ‖base F b‖ ≤ 1 := (z.coord_norm_le F.nu b).trans_eq unit
  have a : ‖(k:ℂ)+1‖ = (k:ℝ)+1 := by
    rw [← ofReal_natCast,← ofReal_one,← ofReal_add,norm_real,Real.norm_of_nonneg (by positivity)]
  have b' : ‖2*(k:ℂ)+1‖ ≤ 2*(k:ℝ)+1 := by
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_natCast,norm_ofNat,norm_one]
  rw [combine]
  refine (norm_sub_le ..).trans ((add_le_add_left (norm_add_le ..) _).trans ?_)
  simp only [norm_mul,norm_conj,a,norm_real,Real.norm_eq_abs]
  have f := cauchy mp small 1 (by decide)
  have g := cauchy mp small 2 (by decide)
  calc
    _ ≤ ((k:ℝ)+1)*(2*k+1)*1*M + (2*k+1)*1*(3*(k+1)*M) +
        1*(3*(k+1)*M) := by gcongr
    _ ≤ _ := by nlinarith only [mp,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) mp]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveCauchy
