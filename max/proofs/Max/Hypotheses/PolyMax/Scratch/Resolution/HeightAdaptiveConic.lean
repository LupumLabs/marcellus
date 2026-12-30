import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDecay

/-! # A quadratic disc of complex null directions

For any orthonormal frame, write Z = u + i v. The vector
Z + 2ζw − ζ² conjugate(Z) remains null, with real and imaginary parts
of norm 1 + |ζ|². Cauchy estimates on this disc will transfer the single
scalar moment bound to all three component moments.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveConic

open Complex Angular
open scoped RealInnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

variable (F : Frame) (ζ : ℂ)

def base (y : Space) : ℂ := (⟪F.u,y⟫:ℂ) + I*⟪F.v,y⟫

def combination (x y z : ℝ) := x • F.u + y • F.v + z • F.w

theorem dot (a b c d e f : ℝ) :
    ⟪combination F a b c,combination F d e f⟫ = a*d+b*e+c*f := by
  have vu := (real_inner_comm F.u F.v).trans F.uv
  have wu := (real_inner_comm F.u F.w).trans F.uw
  have wv := (real_inner_comm F.v F.w).trans F.vw
  simp only [combination,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,F.nu,F.nv,F.nw,F.uv,F.uw,F.vw,vu,wu,wv]
  ring

theorem resolve (y : Space) :
    combination F ⟪F.u,y⟫ ⟪F.v,y⟫ ⟪F.w,y⟫ = y := by
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,dot,real_inner_self_eq_norm_sq,
    real_inner_comm _ y]
  simp only [combination,inner_add_left,real_inner_smul_left]
  linear_combination -F.parseval y

def first := combination F (1-ζ.re^2+ζ.im^2) (-2*ζ.re*ζ.im) (2*ζ.re)

def second := combination F (-2*ζ.re*ζ.im) (1+ζ.re^2-ζ.im^2) (2*ζ.im)

theorem first_norm : ‖first F ζ‖ = 1+‖ζ‖^2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq,first,dot,← normSq_eq_norm_sq,normSq_apply]
  ring

theorem second_norm : ‖second F ζ‖ = 1+‖ζ‖^2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq,second,dot,← normSq_eq_norm_sq,normSq_apply]
  ring

def direction : NullDirection where
  u := (1+‖ζ‖^2)⁻¹ • first F ζ
  v := (1+‖ζ‖^2)⁻¹ • second F ζ
  orthogonal := by
    rw [real_inner_smul_left,real_inner_smul_right,first,second,dot]
    ring
  equal_norm := by rw [norm_smul,norm_smul,first_norm,second_norm]

theorem unit : ‖(direction F ζ).u‖ = 1 := by
  simp only [direction,norm_smul,first_norm,Real.norm_eq_abs]
  rw [abs_of_pos (by positivity),inv_mul_cancel₀ (by positivity)]

theorem project (y : Space) :
    base F y + 2*ζ*⟪F.w,y⟫ - ζ^2*conj (base F y) =
      ((1+‖ζ‖^2:ℝ):ℂ)*(direction F ζ).coord y := by
  rw [NullDirection.coord_apply]
  simp only [direction,real_inner_smul_left,ofReal_mul]
  have cancel (d : ℂ) : ((1+‖ζ‖^2:ℝ):ℂ) * (((1+‖ζ‖^2:ℝ)⁻¹:ℝ) * d) = d := by
    rw [← mul_assoc,← ofReal_mul,mul_inv_cancel₀ (by positivity),ofReal_one,one_mul]
  rw [show ∀ c a b : ℂ, c * (a + I*b) = c*a + I*(c*b) from fun _ _ _ => by ring,
    cancel,cancel]
  simp only [base,first,second,combination,inner_add_left,real_inner_smul_left]
  apply Complex.ext <;> simp [sq] <;> ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveConic
