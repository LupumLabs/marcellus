import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEquatorCubic
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceMap

/-! # The first three physical derivatives on the same unit direction

The third derivative of the field contributes with the sign of
the field. The potential has the opposite sign convention.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeKernel

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}

def ray (p : Fin n → Space) (x : Space) (i : Fin n) := NormedSpace.normalize (x-p i)

def line (u : ℝ) := -105*u^4+90*u^2-9

def tilt (u v w : Space) : ℝ := ⟪w,v⟫ - 3*⟪u,v⟫*⟪u,w⟫

theorem unit (off : ∀ i, x ≠ p i) (i : Fin n) : ‖ray p x i‖ = 1 :=
  NormedSpace.norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr (off i))

theorem first (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (v w : Space) :
    ⟪w,J p q x v⟫ = ∑ i, weight p q x i * tilt (ray p x i) v w := by
  rw [J,← first_eq off,BranchMoment.first]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := dist_pos.mpr (off i)
  rw [tilt,ray,NormedSpace.normalize,real_inner_smul_left,real_inner_smul_left,
    ← dist_eq_norm,real_inner_comm w (x-p i),weight]
  field_simp

theorem second (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (e w : Space) :
    ⟪w,H p q x e e⟫ = ∑ i, q i / dist x (p i)^4 * angular (ray p x i) e w :=
  RayExposeFive.projection off q e w

open scoped Resolution.BranchCuspTensor in
theorem single (nz : y ≠ 0) (he : ‖e‖ = 1) :
    ⟪e,RayEquatorMixed.D y e e e⟫ =
      (‖y‖^5)⁻¹ * line ⟪NormedSpace.normalize y,e⟫ := by
  have unit : ‖NormedSpace.normalize y‖ = 1 := NormedSpace.norm_normalize_eq_one_iff.mpr nz
  have radial' : Radial RayEquatorMixed.D 5 :=
    radial_deriv (radial_deriv (radial_deriv radial))
  have eq := radial'.law ‖y‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr nz)) y nz
  change (‖y‖⁻¹ ^ 5) • RayEquatorMixed.D (NormedSpace.normalize y) = _ at eq
  rw [← eq,smul_apply,smul_apply,
    smul_apply,real_inner_smul_right,inv_pow,
    RayEquatorCubic.derivative unit he,real_inner_self_eq_norm_sq,he,line]
  ring

open scoped Resolution.BranchCuspTensor in
theorem third (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (he : ‖e‖ = 1) :
    ⟪e,T p q x e e e⟫ = ∑ i, q i / dist x (p i)^5 * line ⟪ray p x i,e⟫ := by
  have s1 := sources_deriv radial (sources p q)
  have s2 := sources_deriv (radial_deriv radial) s1
  have s3 : Sources p q RayEquatorMixed.D (T p q) :=
    sources_deriv (radial_deriv (radial_deriv radial)) s2
  rw [s3 x off]
  simp only [sum_apply,smul_apply,
    inner_sum,real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [single (sub_ne_zero.mpr (off i)) he,← dist_eq_norm,ray,div_eq_mul_inv,mul_assoc]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeKernel
