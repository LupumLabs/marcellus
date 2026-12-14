import Max.Hypotheses.Electrostatics.KernelJetsOctic
import Max.Hypotheses.Electrostatics.KernelJetsReproduce

/-! # Evaluation on the quadratic and octic layers

Both zonal polynomials take the squared height. Integrate their squares
in the height variable to obtain the factors 1/5 and 1/17.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open Module JetControl Cubic
open scoped RealInnerProductSpace

def P₂ (t : ℝ) : ℝ := (3*t - 1)/2

theorem P₂_layer (a : UnitNode Ambient) :
    Band.Layer 1 (fun u => P₂ (⟪a.val,u⟫ ^ 2)) := by
  have dim : finrank ℝ Ambient = 3 := by simp [Ambient]
  have eq : (fun u => P₂ (⟪a.val,u⟫ ^ 2)) =
      (2 : ℝ)⁻¹ • (fun u => 3 * ⟪a.val,u⟫ ^ 2 - 1) := by
    funext u
    rw [P₂, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [eq]
  exact (Latitude.two dim a).smul _

section
open Polynomial

private theorem two_norm (a : UnitNode Ambient) :
    Band.pair (fun z => P₂ (⟪a.val,z⟫ ^ 2)) (fun z => P₂ (⟪a.val,z⟫ ^ 2)) = 1 / 5 := by
  let p : ℝ[X] := (2 : ℝ)⁻¹ • ((3 : ℝ) • X^2 - X^0)
  rw [height_norm a (fun t => P₂ (t^2)) p]
  · simp only [p, sub_mul, smul_mul_assoc, mul_sub, mul_smul_comm,
      ← pow_add, map_smul, map_sub, smul_eq_mul, moment_pow]
    norm_num
  · intro t
    simp only [p, eval_smul, eval_sub, eval_X_pow, smul_eq_mul, P₂]
    ring

private theorem eight_norm (a : UnitNode Ambient) :
    Band.pair (fun z => P₈ (⟪a.val,z⟫ ^ 2)) (fun z => P₈ (⟪a.val,z⟫ ^ 2)) = 1 / 17 := by
  let p : ℝ[X] := (128 : ℝ)⁻¹ • ((6435 : ℝ) • X^8 - (12012 : ℝ) • X^6 +
    (6930 : ℝ) • X^4 - (1260 : ℝ) • X^2 + (35 : ℝ) • X^0)
  rw [height_norm a (fun t => P₈ (t^2)) p]
  · simp only [p, add_mul, sub_mul, smul_mul_assoc, mul_add, mul_sub, mul_smul_comm,
      ← pow_add, map_smul, map_add, map_sub, smul_eq_mul, moment_pow]
    norm_num
  · intro t
    simp only [p, eval_smul, eval_add, eval_sub, eval_X_pow, smul_eq_mul, P₈]
    ring

end

theorem reproduce_two (a : UnitNode Ambient) {f : Ambient → ℝ} (hf : Band.Layer 1 f) :
    Band.pair (fun z => P₂ (⟪a.val,z⟫ ^ 2)) f = f a.val / 5 := by
  refine reproduce_layer a (P₂_layer a) ?_ (by norm_num) (two_norm a) hf
  norm_num [P₂, real_inner_self_eq_norm_sq, a.property]

theorem reproduce_eight (a : UnitNode Ambient) {f : Ambient → ℝ} (hf : Band.Layer 7 f) :
    Band.pair (fun z => P₈ (⟪a.val,z⟫ ^ 2)) f = f a.val / 17 := by
  refine reproduce_layer a (P₈_layer a) ?_ (by norm_num) (eight_norm a) hf
  norm_num [P₈, real_inner_self_eq_norm_sq, a.property]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
