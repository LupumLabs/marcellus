import Max.Hypotheses.PolyMax.Projective.Real

/-! # Orientation factors for real and complex slots -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

def axisScale (a : ℂ) : ℂ →L[ℝ] ℂ :=
  (complexScale a).comp realPart + (ContinuousLinearMap.id ℝ ℂ - realPart)

theorem axisScale_apply (a z : ℂ) :
    axisScale a z = a * realPart z + (z - realPart z) := by
  simp [axisScale,complexScale_apply]

theorem axisScale_det (a : ℂ) : (axisScale a).det = a.re := by
  change LinearMap.det (axisScale a).toLinearMap = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI_repr,Complex.coe_basisOneI,
    axisScale_apply,realPart_apply]

variable {b : ℕ}

def mixedScale (s : Finset (Fin b)) (a : Fin b → ℂ) :
    (Fin b → ℂ) →L[ℝ] (Fin b → ℂ) :=
  ContinuousLinearMap.pi fun i => (if i ∈ s then axisScale (a i) else complexScale (a i)).comp
    (ContinuousLinearMap.proj i)

theorem mixedScale_apply (s : Finset (Fin b)) (a v : Fin b → ℂ) (i : Fin b) :
    mixedScale s a v i = a i * project s v i + (v i - project s v i) := by
  by_cases hi : i ∈ s <;>
    simp [mixedScale,project_apply,hi,axisScale_apply,complexScale_apply]

theorem mixedScale_det (s : Finset (Fin b)) (a : Fin b → ℂ) :
    (mixedScale s a).det = ∏ i, if i ∈ s then (a i).re else ‖a i‖^2 := by
  rw [mixedScale,ContinuousLinearMap.det_pi
    (fun i => if i ∈ s then axisScale (a i) else complexScale (a i))]
  refine prod_congr rfl fun i _ => ?_
  split <;> simp [axisScale_det,complexScale_det]

end
end Max.Hypotheses.PolyMax.Projective
