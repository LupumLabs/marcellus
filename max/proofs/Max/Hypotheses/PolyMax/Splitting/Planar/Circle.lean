import Max.Hypotheses.PolyMax.Splitting.Planar.Layer
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination

/-! # The angular equation on an equator

For a degree `m` layer, the second angular derivative plus `m²` times
its restriction is the negative second normal derivative. This is the
trace-free identity expressed in a rotating orthonormal frame.
-/

namespace Max.Hypotheses.PolyMax.PlaneTarget

open Electrostatics Filter Topology MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x n : Space} {k : ℕ} {E : Submodule ℝ Space}

open Energy.RootTest

abbrev Frame := OrthonormalBasis (Fin 3) ℝ Space

def circle (e : Frame) (t : ℝ) := Real.cos t • e 0 + Real.sin t • e 1

def tangent (e : Frame) (t : ℝ) := -Real.sin t • e 0 + Real.cos t • e 1

theorem circle_mem (e : Frame) (t : ℝ) : circle e t ∈ (ℝ ∙ e 2)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [circle,inner_add_left,real_inner_smul_left,e.orthonormal.inner_eq_zero
    (show (0 : Fin 3) ≠ 2 by decide),e.orthonormal.inner_eq_zero (show (1 : Fin 3) ≠ 2 by decide)]

theorem circle_ne (e : Frame) (t : ℝ) : circle e t ≠ 0 := by
  have eq : ⟪circle e t,circle e t⟫ = 1 := by
    simp only [circle,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,e.orthonormal.inner_eq_zero (show (0 : Fin 3) ≠ 1 by decide),
      e.orthonormal.inner_eq_zero (show (1 : Fin 3) ≠ 0 by decide)]
    simp only [real_inner_self_eq_norm_sq,e.norm_eq_one]
    linarith [Real.sin_sq_add_cos_sq t]
  exact fun hz => by simp [hz] at eq

theorem circle_deriv (e : Frame) (t : ℝ) : HasDerivAt (circle e) (tangent e t) t :=
  ((Real.hasDerivAt_cos t).smul_const (e 0)).add ((Real.hasDerivAt_sin t).smul_const (e 1))

theorem tangent_deriv (e : Frame) (t : ℝ) : HasDerivAt (tangent e) (-circle e t) t := by
  simpa only [circle,neg_add,neg_smul] using! (((Real.hasDerivAt_sin t).neg.smul_const (e 0)).add
    ((Real.hasDerivAt_cos t).smul_const (e 1)))

private theorem rotated_trace (e : Frame) (t : ℝ) (A : Space →L[ℝ] Space)
    (tr : LinearMap.trace ℝ Space A.toLinearMap = 0) :
    ⟪circle e t,A (circle e t)⟫ + ⟪tangent e t,A (tangent e t)⟫ + ⟪e 2,A (e 2)⟫ = 0 := by
  rw [LinearMap.trace_eq_sum_inner _ e,Fin.sum_univ_three] at tr
  simp only [ContinuousLinearMap.coe_coe] at tr
  simp only [circle,tangent,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,map_smul,map_add]
  linear_combination tr + (⟪e 0,A (e 0)⟫ + ⟪e 1,A (e 1)⟫) * Real.sin_sq_add_cos_sq t

def angular (e : Frame) (H : Space → Space) (b : Space) (t : ℝ) :=
  ⟪tangent e t,direction H b (circle e t)⟫

theorem angular_deriv (h : Layer H (k+1)) (e : Frame) (b : Space) (t : ℝ) :
    HasDerivAt (angular e H b)
      (-(⟪b,direction (direction H (e 2)) (e 2) (circle e t)⟫ +
        ((k:ℝ)+1)^2 * ⟪b,H (circle e t)⟫)) t := by
  have d := (tangent_deriv e t).inner ℝ
    (((h.lower b).analytic _).differentiableAt.hasFDerivAt.comp_hasDerivAt t (circle_deriv e t))
  convert! d using 1
  let c := circle e t
  have tr := rotated_trace e t _ ((h.lower b).constraints c).tr
  have radius : ⟪c,direction H b c⟫ = ((k:ℝ)+1) * ⟪b,H c⟫ := by
    change ⟪c,fderiv ℝ H c b⟫ = _
    rw [← (h.constraints c).symm,show fderiv ℝ H c c = _ from h.euler c,
      real_inner_smul_left, Nat.cast_add,Nat.cast_one,real_inner_comm]
  have radial : ⟪c,fderiv ℝ (direction H b) c c⟫ = (k:ℝ) * ⟪c,direction H b c⟫ := by
    rw [show fderiv ℝ (direction H b) c c = _ from (h.lower b).euler c,real_inner_smul_right]
  have vertical : ⟪e 2,fderiv ℝ (direction H b) c (e 2)⟫ =
      ⟪b,direction (direction H (e 2)) (e 2) c⟫ := by
    rw [h.swap,← ((h.lower (e 2)).constraints c).symm,real_inner_comm]
    rfl
  simp only [Function.comp_apply,inner_neg_left]
  dsimp [c] at radial vertical radius
  rw [radial,vertical,radius] at tr
  rw [radius]
  linarith only [tr]


end
end Max.Hypotheses.PolyMax.PlaneTarget
