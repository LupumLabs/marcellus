import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentKernel
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightQuantile

/-! # A nonsymmetric divided difference of the physical field

The determinant at zero displacement is the actual spatial determinant.
For any nonzero displacement joining two equilibria it vanishes. The
formula uses no division by the distance between those equilibria.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentSecant

open Electrostatics Conditioned NormedSpace HeightMomentKernel BranchFlatKernel Finset
open scoped RealInnerProductSpace Matrix

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x a w : Space} {R : ℝ}

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def matrix (p : Fin n → Space) (q : Fin n → ℝ) (x w : Space) (R : ℝ) : Mat :=
  Matrix.of fun j k => ∑ i, q i / dist x (p i)^3 *
    entry (normalize (x-p i)) w (R / dist x (p i)) j k

theorem single (off : x ≠ a) (b R : ℝ) (w : Space) (j : Fin 3) :
    let d := dist x a
    let u := normalize (x-a)
    R * (b/d^3 * ∑ k, entry u w (R/d) j k * w k) =
    b / dist (x + R • w) a ^ 3 * (x + R • w - a) j - b/d^3 * (x-a) j := by
  intro d u
  have pos : 0 < d := dist_pos.mpr off
  have unit : ‖u‖ = 1 := norm_normalize (sub_ne_zero.mpr off)
  have eq : d • u = x-a := by unfold d u; rw [dist_eq_norm,norm_smul_normalize]
  have move : x + R • w - a = d • (u + (R/d) • w) := by
    rw [smul_add,eq,smul_smul,show d*(R/d) = R by field_simp]
    abel
  rw [show R * (b/d^3 * ∑ k, entry u w (R/d) j k * w k) =
      b/d^2 * ((R/d) * ∑ k, entry u w (R/d) j k * w k) by field_simp,
    secant,value_eq unit,dist_eq_norm (x + R • w),move,norm_smul,Real.norm_eq_abs,
    abs_of_pos pos, ← eq]
  simp only [PiLp.smul_apply,PiLp.add_apply,smul_eq_mul,mul_pow,div_mul_eq_div_div]
  field_simp

theorem increment (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (w : Space) (R : ℝ) (j : Fin 3) :
    R * (∑ k, matrix p q x w R j k * w k) = field p q (x + R • w) j - field p q x j := by
  simp only [matrix, Matrix.of_apply, sum_mul, field, weight, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul]
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [mul_assoc, ← mul_sum]
  exact single (off i) (q i) R w j

theorem diagonal (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (R : ℝ) :
    (matrix p q x 0 R).det = (fderiv ℝ (field p q) x).det := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L := fderiv ℝ (field p q) x
  have coeff (j k) : LinearMap.toMatrix e e L.toLinearMap j k =
      ⟪L (EuclideanSpace.single k 1), EuclideanSpace.single j 1⟫ := by
    simp [e, LinearMap.toMatrix_apply, EuclideanSpace.inner_single_right]
  have eq : matrix p q x 0 R = LinearMap.toMatrix e e L.toLinearMap := by
    ext j k
    rw [matrix, Matrix.of_apply, coeff, show L = _ from fderiv_field (q := q) off,
      jacobian_apply, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    have h := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (off i))
    rw [anchor, inner_sub_left, real_inner_smul_left, real_inner_smul_left, dist_eq_norm]
    by_cases e : j = k <;>
      simp only [e, if_true, if_false, NormedSpace.normalize, EuclideanSpace.inner_single_right,
        PiLp.single_apply, PiLp.smul_apply, smul_eq_mul, conj_trivial, one_mul] <;> field_simp
  rw [eq, LinearMap.det_toMatrix]

theorem vanish (root : Equilibrium p q x) (other : Equilibrium p q (x+R • w))
    (ne : x+R • w ≠ x) : (matrix p q x w R).det = 0 := by
  have pos : R ≠ 0 := by intro e; apply ne; simp [e]
  obtain ⟨k,hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! zero
    have eq : w = 0 := by ext k; exact zero k
    exact ne (by simp [eq])
  have ker : matrix p q x w R *ᵥ w.ofLp = 0 := by
    ext j
    have h := increment root.1 q w R j
    rw [root.2, other.2, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left pos
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors ker
    (mem_nonZeroDivisors_iff_ne_zero.mpr hk)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentSecant
