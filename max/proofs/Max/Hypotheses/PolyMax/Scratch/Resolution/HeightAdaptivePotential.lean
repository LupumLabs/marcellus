import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveField
import Max.Hypotheses.PolyMax.Energy.Curvature.Laplacian
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-! # Harmonic potential and exact derivative of the example

At every point of three-space the field is the gradient of a harmonic
function. At each chosen root its spatial derivative is diagonal with
entries a, −1−a and 1. In particular the two transverse entries have
absolute value at least 3/4, independently of the number of rows.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptivePotential

open HeightAdaptiveNodes HeightAdaptiveProfile HeightAdaptiveField Energy
open Polynomial Complex InnerProductSpace Laplacian Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {d : ℕ}

def phi (Q : ℂ[X]) (x : Space) :=
  (eval (axisMap x) Q).re + (1/2:ℝ)*(x 2^2-x 1^2)

def coord (j : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj j

theorem smooth (Q : ℂ[X]) : ContDiff ℝ 2 (phi Q) :=
  (reCLM.contDiff.comp (HeightAdaptiveField.smooth Q)).add
    (contDiff_const.mul (((coord 2).contDiff.pow 2).sub ((coord 1).contDiff.pow 2)))

theorem gradient (Q : ℂ[X]) (x : Space) :
    HasGradientAt (phi Q) (force (Polynomial.derivative Q) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (reCLM.hasFDerivAt.comp x (diff Q x)).add
    ((((coord 2).hasFDerivAt.pow 2).sub ((coord 1).hasFDerivAt.pow 2)).const_mul (1/2:ℝ))
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [force,PiLp.inner_apply,Fin.sum_univ_three,HeightAdaptiveField.expand,
    point,coord,Complex.mul_re]
  ring

def frame := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

theorem entry (A : Space →L[ℝ] Space) (i j : Fin 3) :
    LinearMap.toMatrix frame frame A.toLinearMap i j = A (EuclideanSpace.single j 1) i := by
  simp [frame,LinearMap.toMatrix_apply]

theorem trace (P : ℂ[X]) (x : Space) :
    Curvature.tr (fderiv ℝ (force P) x).toLinearMap = 0 := by
  rw [Curvature.tr,LinearMap.trace_eq_matrix_trace _ frame,Matrix.trace,Fin.sum_univ_three]
  simp [Matrix.diag,entry,action,HeightAdaptiveField.expand,point,Complex.mul_re,Complex.mul_im]
  ring

theorem harmonic (Q : ℂ[X]) (x : Space) : HarmonicAt (phi Q) x := by
  refine ⟨(smooth Q).contDiffAt,Eventually.of_forall fun y => ?_⟩
  exact (laplacian_gradient (Eventually.of_forall (gradient Q))
    (regular (Polynomial.derivative Q) y)).trans (trace _ y)

theorem realize (d : ℕ) : ∃ Φ : Space → ℝ, (∀ x, HarmonicAt Φ x) ∧
    ∀ x, HasGradientAt Φ (force (sample d) x) x := by
  obtain ⟨Q,h⟩ := primitive (sample d)
  exact ⟨phi Q,harmonic Q,fun x => h ▸ gradient Q x⟩

def coefficient (d i : ℕ) : Fin 3 → ℝ :=
  ![HeightAdaptiveNodes.slope d i,-1-HeightAdaptiveNodes.slope d i,1]

theorem diagonal (i : Fin (d+1)) (v : Space) (j : Fin 3) :
    fderiv ℝ (force (sample d)) (rows d i) v j = coefficient d i j * v j := by
  rw [action,HeightAdaptiveField.expand,HeightAdaptiveField.derivative,point]
  fin_cases j <;> simp [coefficient,Complex.mul_re,Complex.mul_im] <;> ring

theorem determinant (i : Fin (d+1)) :
    (fderiv ℝ (force (sample d)) (rows d i)).det = HeightAdaptiveProfile.determinant d i := by
  change LinearMap.det (fderiv ℝ (force (sample d)) (rows d i)).toLinearMap = _
  rw [← LinearMap.det_toMatrix frame
    (fderiv ℝ (force (sample d)) (rows d i)).toLinearMap,Matrix.det_fin_three]
  simp [entry,diagonal,coefficient,HeightAdaptiveProfile.determinant]

theorem gain (hd : 0 < d) (i : Fin (d+1)) (v : Space) {j : Fin 3} (nj : j ≠ 0) :
    3 * |v j| ≤ 4 * |fderiv ℝ (force (sample d)) (rows d i) v j| := by
  rw [diagonal,abs_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h := abs_le.mp (upper hd (Nat.le_of_lt_succ i.isLt))
  fin_cases j
  · contradiction
  · change 3 ≤ 4*|-1-HeightAdaptiveNodes.slope d i|
    linarith [neg_le_abs (-1-HeightAdaptiveNodes.slope d i)]
  norm_num [coefficient]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptivePotential
