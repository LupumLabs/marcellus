import Max.Hypotheses.PolyMax.Height.Hessian.Matrix
import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.PolyMax.SignedBranch
import Max.Hypotheses.Electrostatics.CoulombDerivative

/-! # Evaluating the cleared determinant at a physical configuration

Each component of the displacement is multiplied by the inverse-cube
weight. The identity is polynomial after clearing, so no division by
a strength is needed, including when a strength vanishes.
-/

namespace Max.Hypotheses.PolyMax.Height.Hessian

open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

open Electrostatics
open scoped RealInnerProductSpace

variable {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

private theorem scale (w : ℝ) (x y : Space) :
    ∑ a, (w * (x-y) a)^2 = w^2 * dist x y ^ 2 := by
  simp only [mul_pow,← Finset.mul_sum]
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp only [Real.inner_apply,sq]

theorem physical (off : ∀ i, x ≠ p i) (q : Fin n → ℝ)
    {V : Fin n → Fin 3 → ℝ} (hV : ∀ i a, V i a = Electrostatics.weight p q x i * (x-p i) a) :
    (cleared (Electrostatics.weight p q x) V (fun i => ∑ a, V i a ^ 2)).det =
      (∏ i, ∑ a, V i a ^ 2) ^ 3 * (fderiv ℝ (field p q) x).det := by
  let Z := fun i => ∑ a, V i a ^ 2
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L := fderiv ℝ (field p q) x
  have eq : cleared (Electrostatics.weight p q x) V Z =
      (∏ i, Z i) • LinearMap.toMatrix e e L.toLinearMap := by
    ext a b
    have coeff : LinearMap.toMatrix e e L.toLinearMap a b =
        ⟪L (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫ := by
      simp [e,LinearMap.toMatrix_apply,EuclideanSpace.inner_single_right]
    rw [cleared,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,coeff,show L = _ from
      (fderiv_field (q := q) off),jacobian_apply,sum_inner,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_prod_erase _ Z (mem_univ i),inner_sub_left,real_inner_smul_left,
      real_inner_smul_left]
    have zi : Z i = Electrostatics.weight p q x i ^ 2 * dist x (p i) ^ 2 := by
      simp only [Z,hV,scale]
    have nz := dist_ne_zero.mpr (off i)
    simp only [zi,hV,Electrostatics.weight,EuclideanSpace.inner_single_right,PiLp.single_apply,
      conj_trivial,one_mul]
    split <;> field_simp
    ring
  change (cleared (Electrostatics.weight p q x) V Z).det = (∏ i, Z i)^3 * L.det
  rw [eq,Matrix.det_smul,Fintype.card_fin,LinearMap.det_toMatrix]

theorem physical_zero (hx : Equilibrium p q x) (deg : ¬ Nondegenerate p q x)
    {V : Fin n → Fin 3 → ℝ} (hV : ∀ i a, V i a = Electrostatics.weight p q x i * (x-p i) a) :
    (cleared (Electrostatics.weight p q x) V (fun i => ∑ a, V i a ^ 2)).det = 0 := by
  have zero : (fderiv ℝ (field p q) x).det = 0 :=
    by_contra fun ne => deg ⟨hx,(det_ne_iff_bijective _).mp ne⟩
  rw [physical hx.1 q hV,zero,mul_zero]

end
end Max.Hypotheses.PolyMax.Height.Hessian
