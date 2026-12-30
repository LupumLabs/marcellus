import Max.Hypotheses.PolyMax.Projective.Block
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

/-! # Orientation of the diagonal complex scaling -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {b : ℕ}

def complexScale (s : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ s).restrictScalars ℝ

theorem complexScale_apply (s z : ℂ) : complexScale s z = s * z := mul_comm z s

theorem complexScale_det (s : ℂ) : (complexScale s).det = ‖s‖^2 := by
  change LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℂ s).toLinearMap.restrictScalars ℝ) = _
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
  change Complex.normSq (ContinuousLinearMap.toSpanSingleton ℂ s).det = _
  rw [ContinuousLinearMap.det_toSpanSingleton,Complex.normSq_eq_norm_sq]

def diagonal (s : Fin b → ℂ) : (Fin b → ℂ) →L[ℝ] (Fin b → ℂ) :=
  ContinuousLinearMap.pi fun i => (complexScale (s i)).comp (ContinuousLinearMap.proj i)

theorem diagonal_apply (s v : Fin b → ℂ) (i : Fin b) : diagonal s v i = s i * v i :=
  complexScale_apply _ _

theorem diagonal_det (s : Fin b → ℂ) : (diagonal s).det = ∏ i, ‖s i‖^2 := by
  rw [diagonal,ContinuousLinearMap.det_pi (fun i => complexScale (s i))]
  simp_rw [complexScale_det]

theorem det_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A B : E →L[ℝ] E) :
    (A.comp B).det = A.det * B.det :=
  LinearMap.det_comp A.toLinearMap B.toLinearMap

end
end Max.Hypotheses.PolyMax.Projective
