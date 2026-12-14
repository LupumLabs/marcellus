import Navier.Semantics.TractionCapBoundary
import Mathlib.Topology.Algebra.Module.Determinant

/-! Two-dimensional radial derivative algebra for a convex sweep of graph hits.
The determinant and its lower bound follow from the endpoint radial factors
and non-grazing inner-product bounds. -/

namespace Navier.Semantics.FreeSurfacePerspectiveRadialSweepAlgebra

open TractionCapBoundary
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def radialDerivative (t : ℝ) (a v : Horizontal) : Horizontal →L[ℝ] Horizontal :=
  t • ContinuousLinearMap.id ℝ Horizontal - (innerSL ℝ v).smulRight a

theorem radialDerivative_det (t : ℝ) (a v : Horizontal) :
    (radialDerivative t a v).det = t * (t - inner ℝ v a) := by
  change LinearMap.det (t • ContinuousLinearMap.id ℝ Horizontal -
    (innerSL ℝ v).smulRight a).toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
    PiLp.inner_apply, Fin.sum_univ_succ]
  ring

def endpointDerivative (t : ℝ) (a g : Horizontal) : Horizontal →L[ℝ] Horizontal :=
  t • ContinuousLinearMap.id ℝ Horizontal -
    (t / (1 + inner ℝ g a)) • (innerSL ℝ g).smulRight a

def weightedRadialDerivative (τ t₀ t₁ : ℝ) (a g₀ g₁ : Horizontal) :
    Horizontal →L[ℝ] Horizontal :=
  (1 - τ) • endpointDerivative t₀ a g₀ + τ • endpointDerivative t₁ a g₁

theorem weightedRadialDerivative_eq (τ t₀ t₁ : ℝ) (a g₀ g₁ : Horizontal) :
    weightedRadialDerivative τ t₀ t₁ a g₀ g₁ =
      radialDerivative ((1 - τ) * t₀ + τ * t₁) a
        (((1 - τ) * (t₀ / (1 + inner ℝ g₀ a))) • g₀ +
          (τ * (t₁ / (1 + inner ℝ g₁ a))) • g₁) := by
  ext x i
  simp [weightedRadialDerivative, endpointDerivative, radialDerivative,
    ContinuousLinearMap.smulRight_apply]
  ring

theorem weightedRadialDerivative_det (τ t₀ t₁ : ℝ) (a g₀ g₁ : Horizontal)
    (h₀ : 1 + inner ℝ g₀ a ≠ 0) (h₁ : 1 + inner ℝ g₁ a ≠ 0) :
    (weightedRadialDerivative τ t₀ t₁ a g₀ g₁).det =
      ((1 - τ) * t₀ + τ * t₁) *
        ((1 - τ) * t₀ / (1 + inner ℝ g₀ a) +
          τ * t₁ / (1 + inner ℝ g₁ a)) := by
  rw [weightedRadialDerivative_eq, radialDerivative_det]
  simp only [inner_add_left, inner_smul_left, conj_trivial]
  field_simp [h₀, h₁]
  ring

theorem weightedRadialDerivative_det_bounds
    (τ t₀ t₁ tmin r : ℝ) (a g₀ g₁ : Horizontal)
    (htmin : 0 < tmin) (ht₀ : tmin ≤ t₀) (ht₁ : tmin ≤ t₁)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hg₀ : |inner ℝ g₀ a| ≤ r) (hg₁ : |inner ℝ g₁ a| ≤ r) :
    0 < (weightedRadialDerivative τ t₀ t₁ a g₀ g₁).det ∧
      tmin ^ 2 ≤ (1 + r) * (weightedRadialDerivative τ t₀ t₁ a g₀ g₁).det := by
  have hd₀ : 0 < 1 + inner ℝ g₀ a := by
    linarith [(abs_le.mp hg₀).1]
  have hd₁ : 0 < 1 + inner ℝ g₁ a := by
    linarith [(abs_le.mp hg₁).1]
  have hR : 0 < 1 + r := by linarith
  have hw₀ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ₁
  have he₀ : tmin ≤ (1 + r) * (t₀ / (1 + inner ℝ g₀ a)) := by
    calc
      tmin ≤ t₀ := ht₀
      _ = (1 + inner ℝ g₀ a) * (t₀ / (1 + inner ℝ g₀ a)) := by
        field_simp
      _ ≤ (1 + r) * (t₀ / (1 + inner ℝ g₀ a)) :=
        mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hg₀).2])
          (div_nonneg (htmin.le.trans ht₀) hd₀.le)
  have he₁ : tmin ≤ (1 + r) * (t₁ / (1 + inner ℝ g₁ a)) := by
    calc
      tmin ≤ t₁ := ht₁
      _ = (1 + inner ℝ g₁ a) * (t₁ / (1 + inner ℝ g₁ a)) := by
        field_simp
      _ ≤ (1 + r) * (t₁ / (1 + inner ℝ g₁ a)) :=
        mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hg₁).2])
          (div_nonneg (htmin.le.trans ht₁) hd₁.le)
  have hA : tmin ≤ (1 - τ) * t₀ + τ * t₁ := by
    nlinarith [mul_le_mul_of_nonneg_left ht₀ hw₀,
      mul_le_mul_of_nonneg_left ht₁ hτ₀]
  have hB : tmin ≤ (1 + r) *
      ((1 - τ) * t₀ / (1 + inner ℝ g₀ a) + τ * t₁ / (1 + inner ℝ g₁ a)) := by
    calc
      tmin = (1 - τ) * tmin + τ * tmin := by ring
      _ ≤ (1 - τ) * ((1 + r) * (t₀ / (1 + inner ℝ g₀ a))) +
          τ * ((1 + r) * (t₁ / (1 + inner ℝ g₁ a))) :=
        add_le_add (mul_le_mul_of_nonneg_left he₀ hw₀)
          (mul_le_mul_of_nonneg_left he₁ hτ₀)
      _ = _ := by ring
  have hApos : 0 < (1 - τ) * t₀ + τ * t₁ := htmin.trans_le hA
  have hBpos : 0 <
      (1 - τ) * t₀ / (1 + inner ℝ g₀ a) + τ * t₁ / (1 + inner ℝ g₁ a) := by
    nlinarith
  rw [weightedRadialDerivative_det τ t₀ t₁ a g₀ g₁ hd₀.ne' hd₁.ne']
  constructor
  · exact mul_pos hApos hBpos
  · have product := mul_le_mul hA hB htmin.le hApos.le
    nlinarith

end

end Navier.Semantics.FreeSurfacePerspectiveRadialSweepAlgebra
