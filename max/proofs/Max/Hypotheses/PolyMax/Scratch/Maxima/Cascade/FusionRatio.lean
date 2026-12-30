import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionData

/-! # Desingularizing the ratio of the two distances

For a pole displacement εm and observation y from the fixed pole,
the distance ratio s satisfies s⁴(1+εH)=1. Cancel ε before taking
the limit. The coefficient of y in the demanded moment then tends
to −q/2. The argument uses the positive real distance ratio.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionRatio

open Electrostatics FusionData
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {s e r q H : ℝ}

def ratio (e H : ℝ) := Real.sqrt (Real.sqrt (1/(1+e*H)))

def factor (s H q : ℝ) := s^3*q + H*s^4*(1+s+s^2)/(1+s+s^2+s^3)

theorem unique (sp : 0 < s) (id : s^4*(1+e*H) = 1) : ratio e H = s := by
  have pos : 0 < 1+e*H := by
    apply pos_of_mul_pos_right _ (pow_nonneg sp.le 4)
    rw [id]
    norm_num
  rw [ratio,show 1/(1+e*H) = s^4 from (div_eq_iff pos.ne').mpr id.symm,
    show s^4 = (s^2)^2 by ring,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq sp.le]

theorem coefficient (sp : 0 < s) (id : s^4*(1+e*H) = 1) (q : ℝ) :
    e * factor s H q = 1 - s^3*(1-e*q) := by
  have den : 0 < 1+s+s^2+s^3 := by positivity
  rw [factor,mul_add,← mul_div_assoc]
  have eq : e*(H*s^4*(1+s+s^2))/(1+s+s^2+s^3) = 1-s^3 := by
    rw [div_eq_iff den.ne']
    linear_combination (1+s+s^2) * id
  rw [eq]
  ring

def drift (e q r : ℝ) (y G : Space) :=
  -2*q + e*q^2 - 2*(1-e*q)*r*⟪y,G⟫ + e*r^4*⟪G,G⟫

def target (e q r : ℝ) (y G : Space) := (1-e*q) • y - (e*r^3) • G

def demand (e q r : ℝ) (y G : Space) :=
  let H := drift e q r y G
  let s := ratio e H
  factor s H q • y + (s^3*r^3) • G

theorem sq (e q : ℝ) (y G : Space) :
    ‖target e q ‖y‖ y G‖^2 = ‖y‖^2 * (1+e*drift e q ‖y‖ y G) := by
  rw [target,norm_sub_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,real_inner_smul_left,
    real_inner_smul_right,drift,real_inner_self_eq_norm_sq]
  ring

theorem recover {y G m : Space} (he : e ≠ 0) (hy : y ≠ 0) (sp : 0 < s)
    (len : ‖y-e • m‖ = s*‖y‖)
    (eq : y-e • m = s^3 • target e q ‖y‖ y G) : demand e q ‖y‖ y G = m := by
  let H := drift e q ‖y‖ y G
  have id : s^4*(1+e*H) = 1 := by
    have v := congrArg (fun z : Space => ‖z‖^2) eq
    rw [len,norm_smul,Real.norm_of_nonneg (pow_nonneg sp.le _),mul_pow,mul_pow,sq] at v
    have yp := norm_pos_iff.mpr hy
    apply mul_left_cancel₀ (show s^2*‖y‖^2 ≠ 0 by positivity)
    unfold H
    linear_combination -v
  have f := coefficient sp id q
  apply smul_right_injective Space he
  simp only [demand,show drift e q ‖y‖ y G = H from rfl,unique sp id,smul_add,smul_smul,f]
  unfold target at eq
  linear_combination (norm := module) eq

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionRatio
